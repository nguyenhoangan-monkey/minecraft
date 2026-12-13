module

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Is39Bits.Model
public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry

meta import Minecraft.Xoroshiro.Circuit.IR
meta import Minecraft.Xoroshiro.Circuit.Synth

@[expose] public section

/-! ## 1. Local Full-Adder Tetrahedron Law (`Conjecture3a`) -/

public theorem localAdderLaw : Conjecture3a_LocalAdderLaw := by
  intro a b cin
  cases a <;> cases b <;> cases cin <;> decide

theorem inTriangle_of_inTetrahedron_01 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u0 u1 := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

theorem inTriangle_of_inTetrahedron_02 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u0 u2 := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

theorem inTriangle_of_inTetrahedron_12 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u1 u2 := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

theorem inTriangle_of_inTetrahedron_0_12 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u0 (u1 ^^ u2) := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

theorem inTriangle_of_inTetrahedron_1_02 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u1 (u0 ^^ u2) := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

theorem inTriangle_of_inTetrahedron_2_01 {u0 u1 u2 : Bool} (h : InTetrahedron u0 u1 u2) :
    InTriangle u2 (u0 ^^ u1) := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [InTetrahedron, InTriangle]

/-! ## 2. 384-Bit Row Certificates for `AffineBit` Constraints -/

/-- Row-index layout matching `packOut2 (o1, o2) = o1 ++ o2`: LSB bits `0..63` come from
    `S2_out` (`704..767`) and MSB bits `64..127` come from `S1_out` (`448..511`). -/
def packOut2Rows : List Nat :=
  List.range' 704 64 ++ List.range' 448 64

def linCombRows {n : Nat} (mask : BitVec n) (rs : List Nat) :
    BitVec xoroshiroSystem.nCols :=
  (List.range n).foldl
    (fun acc i => if mask.getLsbD i then acc ^^^ xoroshiroSystem.row (rs.getD i 0) else acc)
    (0#xoroshiroSystem.nCols)

def affineToRowVec {k : Nat} (guesses : List Nat) (f : AffineBit k) :
    BitVec xoroshiroSystem.nCols :=
  linCombRows f.obsMask packOut2Rows ^^^ linCombRows f.guessMask guesses

def carryShiftedRows : CarryRel →
    BitVec xoroshiroSystem.nCols × BitVec xoroshiroSystem.nCols × BitVec xoroshiroSystem.nCols
  | .carry2 dst x y =>
      (xoroshiroSystem.row x ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row y ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row dst)
  | .carry3 dst x y cin =>
      (xoroshiroSystem.row x ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row y ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row cin ^^^ xoroshiroSystem.row dst)

def certMatchesProj {k : Nat} (guesses : List Nat)
    (f0 f1 : AffineBit k) (rel : CarryRel) : Bool :=
  let v0 := affineToRowVec guesses f0
  let v1 := affineToRowVec guesses f1
  let (r0, r1, r2) := carryShiftedRows rel
  f0.const == false && f1.const == false &&
    ((v0 == r0 && v1 == r1) ||
     (v0 == r0 && v1 == r2) ||
     (v0 == r1 && v1 == r2) ||
     (v0 == r0 && v1 == (r1 ^^^ r2)) ||
     (v0 == r1 && v1 == (r0 ^^^ r2)) ||
     (v0 == r2 && v1 == (r0 ^^^ r1)))

def certMatchesConstraint {k : Nat} (guesses : List Nat)
    (c : TetrahedronConstraint k) (rel : CarryRel) : Bool :=
  match c with
  | .full f0 f1 f2 =>
      let (r0, r1, r2) := carryShiftedRows rel
      f0.const == false && f1.const == false && f2.const == false &&
        affineToRowVec guesses f0 == r0 &&
        affineToRowVec guesses f1 == r1 &&
        affineToRowVec guesses f2 == r2
  | .proj f0 f1 => certMatchesProj guesses f0 f1 rel

def checkPolytopeCert {k : Nat} (guesses : List Nat)
    (certs : List (TetrahedronConstraint k × CarryRel)) : Bool :=
  certs.all fun (c, rel) =>
    hasCarry xoroshiroSystem.carries rel && certMatchesConstraint guesses c rel

theorem bvDot_foldl_eq_gf2Dot {n : Nat} (mask v : BitVec n) (rs : List Nat)
    (basis rowAcc : BitVec xoroshiroSystem.nCols) (l : List Nat)
    (hl : ∀ i ∈ l, v.getLsbD i = xoroshiroSystem.evalRow basis (rs.getD i 0)) :
    l.foldl (fun acc i => acc ^^ (mask.getLsbD i && v.getLsbD i)) (gf2Dot rowAcc basis) =
      gf2Dot (l.foldl (fun r i =>
        if mask.getLsbD i then r ^^^ xoroshiroSystem.row (rs.getD i 0) else r) rowAcc) basis := by
  induction l generalizing rowAcc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have hi : v.getLsbD i = xoroshiroSystem.evalRow basis (rs.getD i 0) := hl i (by simp)
    have hrest : ∀ j ∈ rest, v.getLsbD j = xoroshiroSystem.evalRow basis (rs.getD j 0) :=
      fun j hj => hl j (by simp [hj])
    cases hm : mask.getLsbD i
    · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      exact ih rowAcc hrest
    · simp only [Bool.true_and, ↓reduceIte]
      rw [hi, LinearCarrySystem.evalRow, ← gf2Dot_xor]
      exact ih (rowAcc ^^^ xoroshiroSystem.row (rs.getD i 0)) hrest

theorem bvDot_eq_gf2Dot_linCombRows {n : Nat} (mask v : BitVec n) (rs : List Nat)
    (basis : BitVec xoroshiroSystem.nCols)
    (hv : ∀ i, i < n → v.getLsbD i = xoroshiroSystem.evalRow basis (rs.getD i 0)) :
    bvDot mask v = gf2Dot (linCombRows mask rs) basis := by
  unfold bvDot linCombRows
  rw [← gf2Dot_zero basis]
  exact bvDot_foldl_eq_gf2Dot mask v rs basis (0#xoroshiroSystem.nCols) (List.range n)
    (fun i hi => hv i (List.mem_range.mp hi))

theorem getLsbD_packOut2 (s : In2) (i : Nat) (hi : i < 128) :
    (packOut2 (Xoroshiro s)).getLsbD i =
      xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) (packOut2Rows.getD i 0) := by
  have hobs := xoroshiroModel.obs_ok s
  have htrace : ∀ (j : Nat) (hj : j < 128),
      ((Xoroshiro s).2 ++ (Xoroshiro s).1).getLsbD j =
        xoroshiroSystem.evalRow (xoroshiroModel.basisOf s)
          (xoroshiroSystem.obs[j]'(by simp [xoroshiroSystem, regIndices]; omega)) := by
    intro j hj
    have h1 := congrArg (fun x : BitVec xoroshiroSystem.obs.length => x.getLsbD j) hobs
    have hj' : j < xoroshiroSystem.obs.length := by simp [xoroshiroSystem, regIndices]; omega
    rw [getLsbD_packTrace _ _ j hj'] at h1
    have hex : xoroshiroModel.extractObs (Xoroshiro s) =
        BitVec.cast (by simp [xoroshiroSystem, regIndices]) ((Xoroshiro s).2 ++ (Xoroshiro s).1) := rfl
    rw [hex, BitVec.getLsbD_cast] at h1
    exact h1
  simp only [packOut2, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp only [hlt, ↓reduceIte]
    have h64 := htrace (64 + i) (by omega)
    simp only [BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte,
      show (64 + i) - 64 = i by omega] at h64
    rw [h64]
    have h1 : xoroshiroSystem.obs[64 + i]'(by simp [xoroshiroSystem, regIndices]; omega) = 704 + i := by
      simp [xoroshiroSystem, regIndices, List.getElem_append_right, show 64 ≤ 64 + i by omega]
    have hlen_p : i < packOut2Rows.length := by simp [packOut2Rows]; omega
    have h2 : packOut2Rows.getD i 0 = 704 + i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p]
      simp [packOut2Rows, List.getElem_append_left, hlt]
    rw [h1, h2]
  · simp only [hlt, ↓reduceIte]
    have hi' : i - 64 < 64 := by omega
    have hlo := htrace (i - 64) (by omega)
    simp only [BitVec.getLsbD_append, hi', ↓reduceIte] at hlo
    rw [hlo]
    have h1 : xoroshiroSystem.obs[i - 64]'(by simp [xoroshiroSystem, regIndices]; omega) = 448 + (i - 64) := by
      simp [xoroshiroSystem, regIndices, List.getElem_append_left, hi']
    have hlen_p : i < packOut2Rows.length := by simp [packOut2Rows]; omega
    have h2 : packOut2Rows.getD i 0 = 448 + (i - 64) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p]
      simp [packOut2Rows, List.getElem_append_right, show 64 ≤ i by omega]
    rw [h1, h2]

theorem getLsbD_witness_eq_evalRow {k : Nat} (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (s : In2) (i : Nat) (hi : i < k) :
    ((hk ▸ mkXoroshiroSolution circ h).witness s).getLsbD i =
      xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) (circ.guesses.getD i 0) := by
  subst hk
  have hw : (mkXoroshiroSolution circ h).witness s =
      packTrace (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s)) circ.guesses := rfl
  rw [hw, getLsbD_packTrace _ _ i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem affineBit_eval_witness_eq_gf2Dot {k : Nat} (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (s : In2) (f : AffineBit k) (hf : f.const = false) :
    f.eval (Xoroshiro s) ((hk ▸ mkXoroshiroSolution circ h).witness s) =
      gf2Dot (affineToRowVec circ.guesses f) (xoroshiroModel.basisOf s) := by
  unfold AffineBit.eval affineToRowVec
  rw [hf, Bool.xor_false, gf2Dot_xor,
    bvDot_eq_gf2Dot_linCombRows (n := 128) f.obsMask _ packOut2Rows
      (xoroshiroModel.basisOf s) (getLsbD_packOut2 s),
    bvDot_eq_gf2Dot_linCombRows (n := k) f.guessMask _ circ.guesses
      (xoroshiroModel.basisOf s) (getLsbD_witness_eq_evalRow circ h hk s)]

theorem carryShiftedRows_inTetrahedron (s : In2) (rel : CarryRel)
    (hrel : rel ∈ xoroshiroSystem.carries) :
    let (r0, r1, r2) := carryShiftedRows rel
    InTetrahedron
      (gf2Dot r0 (xoroshiroModel.basisOf s))
      (gf2Dot r1 (xoroshiroModel.basisOf s))
      (gf2Dot r2 (xoroshiroModel.basisOf s)) := by
  have hholds := xoroshiroModel.carries_ok s rel hrel
  cases rel with
  | carry2 dst x y =>
    simp only [CarryRel.holds, carry2Val] at hholds
    have hl := localAdderLaw
      (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x)
      (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y)
      false
    have hcout : ((xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x &&
        xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y) ||
        (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x && false) ||
        (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y && false)) =
        xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) dst := by
      rw [hholds]
      cases xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x <;>
        cases xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y <;> rfl
    rw [hcout] at hl
    dsimp only [carryShiftedRows]
    rw [gf2Dot_xor, gf2Dot_xor]
    simpa only [LinearCarrySystem.evalRow, Bool.false_xor] using hl
  | carry3 dst x y cin =>
    simp only [CarryRel.holds, carry3Val] at hholds
    have hl := localAdderLaw
      (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x)
      (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y)
      (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) cin)
    have hcout : ((xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x &&
        xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y) ||
        (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x &&
          xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) cin) ||
        (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y &&
          xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) cin)) =
        xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) dst := by
      rw [hholds]
      cases xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) x <;>
        cases xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) y <;>
        cases xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) cin <;> rfl
    rw [hcout] at hl
    dsimp only [carryShiftedRows]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact hl

theorem mem_of_hasCarry_local {cs : List CarryRel} {rel : CarryRel}
    (h : hasCarry cs rel = true) : rel ∈ cs := by
  induction cs with
  | nil => simp [hasCarry] at h
  | cons c rest ih =>
    simp only [hasCarry] at h
    split at h
    · subst_vars; simp
    · simp [ih h]

theorem holds_of_cert {k : Nat} (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (c : TetrahedronConstraint k) (rel : CarryRel)
    (hhas : hasCarry xoroshiroSystem.carries rel = true)
    (hmatch : certMatchesConstraint circ.guesses c rel = true) (s : In2) :
    c.holds (Xoroshiro s) ((hk ▸ mkXoroshiroSolution circ h).witness s) := by
  have htet := carryShiftedRows_inTetrahedron s rel (mem_of_hasCarry_local hhas)
  cases c with
  | full f0 f1 f2 =>
    simp only [certMatchesConstraint, Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨⟨⟨⟨hf0, hf1⟩, hf2⟩, hv0⟩, hv1⟩, hv2⟩ := hmatch
    simp only [TetrahedronConstraint.holds,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f0 hf0,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f1 hf1,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f2 hf2,
      hv0, hv1, hv2]
    exact htet
  | proj f0 f1 =>
    simp only [certMatchesConstraint, certMatchesProj, Bool.and_eq_true, Bool.or_eq_true] at hmatch
    rcases hmatch with ⟨⟨hf0, hf1⟩, hcases⟩
    have hf0' : f0.const = false := eq_of_beq hf0
    have hf1' : f1.const = false := eq_of_beq hf1
    simp only [TetrahedronConstraint.holds,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f0 hf0',
      affineBit_eval_witness_eq_gf2Dot circ h hk s f1 hf1']
    rcases hcases with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rw [eq_of_beq h1.1, eq_of_beq h1.2]
      exact inTriangle_of_inTetrahedron_01 htet
    · rw [eq_of_beq h2.1, eq_of_beq h2.2]
      exact inTriangle_of_inTetrahedron_02 htet
    · rw [eq_of_beq h3.1, eq_of_beq h3.2]
      exact inTriangle_of_inTetrahedron_12 htet
    · rw [eq_of_beq h4.1, eq_of_beq h4.2, gf2Dot_xor]
      exact inTriangle_of_inTetrahedron_0_12 htet
    · rw [eq_of_beq h5.1, eq_of_beq h5.2, gf2Dot_xor]
      exact inTriangle_of_inTetrahedron_1_02 htet
    · rw [eq_of_beq h6.1, eq_of_beq h6.2, gf2Dot_xor]
      exact inTriangle_of_inTetrahedron_2_01 htet

theorem satisfiesPolytope_of_cert {k : Nat} (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (certs : List (TetrahedronConstraint k × CarryRel))
    (hcerts : checkPolytopeCert circ.guesses certs = true) :
    Conjecture3b_RelaxationSoundness circ h hk (certs.map Prod.fst) := by
  intro s c hcMem
  obtain ⟨⟨c', rel⟩, hpairMem, rfl⟩ := List.mem_map.mp hcMem
  simp only [checkPolytopeCert, List.all_eq_true, Bool.and_eq_true] at hcerts
  obtain ⟨hhas, hmatch⟩ := hcerts (c', rel) hpairMem
  exact holds_of_cert circ h hk c' rel hhas hmatch s

/-! ## 3. Concrete 40-Bit 3-Triangle Relaxation (`Conjecture3b`) -/

def tetraMask : Mask :=
  0x00080000000a8002#64 ++  -- S1_lo
  0x0000801000000002#64 ++  -- S1_hi
  0x0006008300008000#64 ++  -- S2_lo
  0x14000b0000054001#64 ++  -- S2_hi
  0x0000400020007000#64 ++  -- S1_ca
  0x0002800080004001#64 ++  -- S1_is
  0x0000000000000000#64 ++  -- S1_cb
  0xffffffffffffffff#64 ++  -- S1_out
  0x0000000100004000#64 ++  -- S2_ca
  0x0001000000040000#64 ++  -- S2_is
  0x0002000080004000#64 ++  -- S2_cb
  0xffffffffffffffff#64    -- S2_out

def tetraCircOpt : Option Circuit :=
  (synthCircuitFromMask tetraMask).toOption

/-- The three linearly independent projected-triangle certificates (`S1_ca[13]`, `S1_ca[14]`,
    `S2_cb[49]`) exposed by `tetraMask`, paired with their carry gates in `xoroshiroSystem`. -/
def tetraCertList : List (TetrahedronConstraint 40 × CarryRel) :=
  [ (.proj
      { obsMask := 0x00000000000000000000000000000000#128
        guessMask := 0x0001800000#40
        const := false }
      { obsMask := 0x00000000000000000000000000000000#128
        guessMask := 0x0000080000#40
        const := false },
     .carry3 269 13 77 268)
  , (.proj
      { obsMask := 0x00000000000000000000000000000000#128
        guessMask := 0x0003000000#40
        const := false }
      { obsMask := 0x00000000000000000000000000000000#128
        guessMask := 0x0021000000#40
        const := false },
     .carry3 270 14 78 269)
  , (.proj
      { obsMask := 0x00000000000000000000000000000000#128
        guessMask := 0x8000001000#40
        const := false }
      { obsMask := 0x00000000000000000002000000000000#128
        guessMask := 0x0000001000#40
        const := false },
     .carry3 689 608 177 688)
  ]

def tetraConstraints : List (TetrahedronConstraint 40) :=
  tetraCertList.map Prod.fst

theorem tetraCircOpt_valid :
    (tetraCircOpt.any fun c =>
      c.check xoroshiroSystem && c.guesses.length == 40 &&
        checkPolytopeCert c.guesses tetraCertList) = true := by
  native_decide

theorem exists_tetraCirc :
    ∃ c, tetraCircOpt = some c ∧ c.check xoroshiroSystem = true ∧ c.guesses.length = 40 ∧
      checkPolytopeCert c.guesses tetraCertList = true := by
  have h := tetraCircOpt_valid
  cases hopt : tetraCircOpt with
  | none => simp [hopt] at h
  | some c =>
    simp only [hopt, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨c, rfl, h.1.1, h.1.2, h.2⟩

theorem tetraCircOpt_isSome : tetraCircOpt.isSome = true := by
  obtain ⟨c, hopt, _⟩ := exists_tetraCirc
  simp [hopt]

def tetraCirc : Circuit :=
  tetraCircOpt.get tetraCircOpt_isSome

theorem tetraCirc_eq :
    ∃ c, tetraCirc = c ∧ c.check xoroshiroSystem = true ∧ c.guesses.length = 40 ∧
      checkPolytopeCert c.guesses tetraCertList = true := by
  obtain ⟨c, hopt, hcheck, hlen, hcert⟩ := exists_tetraCirc
  have hsome : some tetraCirc = some c :=
    (Option.some_get tetraCircOpt_isSome).trans hopt
  exact ⟨c, Option.some.inj hsome, hcheck, hlen, hcert⟩

theorem tetraCirc_check : tetraCirc.check xoroshiroSystem = true := by
  obtain ⟨_, rfl, hcheck, _⟩ := tetraCirc_eq
  exact hcheck

theorem tetraCirc_guesses_len : tetraCirc.guesses.length = 40 := by
  obtain ⟨_, rfl, _, hlen, _⟩ := tetraCirc_eq
  exact hlen

theorem tetraCert_valid : checkPolytopeCert tetraCirc.guesses tetraCertList = true := by
  obtain ⟨_, rfl, _, _, hcert⟩ := tetraCirc_eq
  exact hcert

public theorem tetraRelaxationSoundness :
    Conjecture3b_RelaxationSoundness tetraCirc tetraCirc_check tetraCirc_guesses_len
      tetraConstraints :=
  satisfiesPolytope_of_cert tetraCirc tetraCirc_check tetraCirc_guesses_len
    tetraCertList tetraCert_valid

public theorem exists_relaxationSoundness :
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      Conjecture3b_RelaxationSoundness circ h hk cs :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints,
    tetraRelaxationSoundness⟩

end
