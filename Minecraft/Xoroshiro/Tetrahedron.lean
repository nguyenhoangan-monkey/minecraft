module

public import Minecraft.Xoroshiro.Definition

import Mathlib.Tactic.Lemma
meta import Minecraft.Xoroshiro.CircuitSynth  -- shake: keep
meta import Minecraft.Xoroshiro.Definition  -- shake: keep
/--
A single GF(2)-affine linear bit over `(out : TwoOutputs, w : BitVec k)`:
`eval out w = ⟨obsMask, out⟩ ⊕ ⟨guessMask, w⟩ ⊕ const`.
-/
public structure AffineBit (k : Nat) where
  obsMask   : BitVec 128
  guessMask : BitVec k
  const     : Bool

/-- Pack two 64-bit outputs into 128 bits as `out.1 ++ out.2`, so bit indices `0..63` read the
    *second* output `out.2` and `64..127` read the *first* output `out.1`. -/
@[expose] public def packOut2 (out : TwoOutputs) : BitVec 128 := out.1 ++ out.2

@[expose] public def AffineBit.eval {k : Nat} (f : AffineBit k) (out : TwoOutputs) (w : BitVec k) : Bool :=
  gf2InnerProduct f.obsMask (packOut2 out) ^^ gf2InnerProduct f.guessMask w ^^ f.const

@[expose] public def mkBit (guessMask : BitVec 40) (obsMask : BitVec 128 := 0#128) : AffineBit 40 :=
  { obsMask, guessMask, const := false }

@[expose] public def AffineBit.xor {k : Nat} (a b : AffineBit k) : AffineBit k where
  obsMask := a.obsMask ^^^ b.obsMask
  guessMask := a.guessMask ^^^ b.guessMask
  const := a.const ^^ b.const

public instance {k : Nat} : XorOp (AffineBit k) := ⟨AffineBit.xor⟩

public lemma AffineBit.eq_of_fields {k : Nat} {a b : AffineBit k}
    (hobs : a.obsMask = b.obsMask := by decide)
    (hguess : a.guessMask = b.guessMask := by decide)
    (hconst : a.const = b.const := by decide) : a = b := by
  cases a
  cases b
  simp_all

public lemma AffineBit.eval_xor {k : Nat} (a b : AffineBit k) (out : TwoOutputs) (w : BitVec k) :
    (a ^^^ b).eval out w = (a.eval out w ^^ b.eval out w) := by
  change (a.xor b).eval out w = _
  simp only [AffineBit.eval, AffineBit.xor, gf2Dot_xor, Bool.xor_assoc, Bool.xor_left_comm]

public lemma AffineBit.eval_zeroGuess {k : Nat} (a : AffineBit k) (out : TwoOutputs) :
    a.eval out (0#k) = (gf2InnerProduct a.obsMask (packOut2 out) ^^ a.const) := by
  simp [AffineBit.eval]

@[expose] public def AffineBit.not {k : Nat} (a : AffineBit k) : AffineBit k :=
  { a with const := !a.const }

public lemma AffineBit.eval_not {k : Nat} (a : AffineBit k) (out : TwoOutputs) (w : BitVec k) :
    (a.not).eval out w = !(a.eval out w) := by
  cases h : a.const <;> simp [AffineBit.not, AffineBit.eval, h]

@[expose] public def AffineBit.clearPivot {k : Nat} (a : AffineBit k) (p : Fin k) : AffineBit k :=
  { a with guessMask := a.guessMask &&& (BitVec.allOnes k ^^^ BitVec.twoPow k p.val) }

public lemma AffineBit.getLsbD_clearPivot {k : Nat} (a : AffineBit k) (p : Fin k) :
    (a.clearPivot p).guessMask.getLsbD p.val = false := by
  simp [AffineBit.clearPivot, p.isLt]

@[expose] public def obsBit (i : Fin 128) : AffineBit 40 := mkBit 0#40 (BitVec.twoPow 128 i.1)

@[expose] public def guessBit (i : Fin 40) : AffineBit 40 := mkBit (BitVec.twoPow 40 i.1)

public lemma eval_obsBit (i : Fin 128) (out : TwoOutputs) (w : BitVec 40) :
    (obsBit i).eval out w = (packOut2 out).getLsbD i.1 := by
  simp [obsBit, mkBit, AffineBit.eval, gf2Dot_unit _ i]

public lemma eval_guessBit (i : Fin 40) (out : TwoOutputs) (w : BitVec 40) :
    (guessBit i).eval out w = w.getLsbD i.1 := by
  simp [guessBit, mkBit, AffineBit.eval, gf2Dot_unit _ i]

@[expose] public def tetraGuesses : List (Fin 768) :=
  [1, 15, 17, 19, 51, 65, 100, 111, 143, 160, 161, 167, 177, 178, 192, 206, 208, 210, 232, 233,
   235, 250, 252, 268, 269, 270, 285, 302, 320, 334, 351, 367, 369, 526, 544, 594, 624, 654, 671, 689]


/--
Boolean tetrahedron `K = {000, 001, 010, 100}` (Hamming weight ≤ 1):
exact reparameterization of `cout = MAJ(a, b, cin)` via
`(a ⊕ cout, b ⊕ cout, cin ⊕ cout) ∈ K`.
-/
@[expose] public def inTetrahedron (u0 u1 u2 : Bool) : Bool :=
  !(u0 && u1) && !(u0 && u2) && !(u1 && u2)

/--
Projected triangle `{00, 01, 10}` (forbidding `11`):
2-coordinate projection of `K` when one adder input is unknown.
-/
@[expose] public def inTriangle (u0 u1 : Bool) : Bool :=
  !(u0 && u1)

public inductive TetrahedronConstraint (k : Nat) where
  | full (u0 u1 u2 : AffineBit k)
  | proj (u0 u1 : AffineBit k)

@[expose] public def TetrahedronConstraint.holds {k : Nat} (out : TwoOutputs) (w : BitVec k) :
    TetrahedronConstraint k → Bool
  | .full u0 u1 u2 => inTetrahedron (u0.eval out w) (u1.eval out w) (u2.eval out w)
  | .proj u0 u1    => inTriangle (u0.eval out w) (u1.eval out w)

@[expose] public def satisfiesPolytope {k : Nat} (cs : List (TetrahedronConstraint k))
    (out : TwoOutputs) (w : BitVec k) : Bool :=
  cs.all (·.holds out w)

public theorem localAdderLaw (a b cin : Bool) :
    let cout := (a && b) || (a && cin) || (b && cin)
    inTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true := by
  cases a <;> cases b <;> cases cin <;> rfl

lemma inTetrahedron_projections {u0 u1 u2 : Bool} (h : inTetrahedron u0 u1 u2 = true) :
    inTriangle u0 u1 = true ∧ inTriangle u0 u2 = true ∧ inTriangle u1 u2 = true ∧
    inTriangle u0 (u1 ^^ u2) = true ∧ inTriangle u1 (u0 ^^ u2) = true ∧ inTriangle u2 (u0 ^^ u1) = true := by
  cases u0 <;> cases u1 <;> cases u2 <;> simp_all [inTetrahedron, inTriangle]

def rowsOfList {n : Nat} (rs : List (Fin 768)) (h : rs.length = n) : Vector (Fin 768) n :=
  ⟨rs.toArray, by simp [h]⟩

/-- Row-index layout matching `packOut2 (o1, o2) = o1 ++ o2`: LSB bits `0..63` come from
    `S2_out` (`704..767`) and MSB bits `64..127` come from `S1_out` (`448..511`). -/
def packOut2Rows : Vector (Fin 768) 128 :=
  rowsOfList (regIndices .o2 ++ regIndices .o1) (by simp [regIndices])

/-- XOR of the rows whose bits are set in `mask`. -/
def linCombRows {n : Nat} (mask : BitVec n) (rs : Vector (Fin 768) n) :
    BitVec 384 :=
  Fin.foldl n (fun acc i =>
    if mask.getLsbD i.val then acc ^^^ xoroshiroSystem.row rs[i] else acc) (0#384)

public def affineToRowVec {k : Nat} (guesses : List (Fin 768)) (f : AffineBit k) :
    BitVec 384 :=
  linCombRows f.obsMask packOut2Rows ^^^
    if h : guesses.length = k then linCombRows f.guessMask (rowsOfList guesses h) else 0#384

public def carryShiftedRows : CarryRel 768 →
    BitVec 384 × BitVec 384 × BitVec 384
  | .carry2 dst x y =>
      (xoroshiroSystem.row x ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row y ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row dst)
  | .carry3 dst x y cin =>
      (xoroshiroSystem.row x ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row y ^^^ xoroshiroSystem.row dst,
       xoroshiroSystem.row cin ^^^ xoroshiroSystem.row dst)

def certMatchesConstraint {k : Nat} (guesses : List (Fin 768))
    (c : TetrahedronConstraint k) (rel : CarryRel 768) : Bool :=
  let (r0, r1, r2) := carryShiftedRows rel
  match c with
  | .full f0 f1 f2 =>
      f0.const == false && f1.const == false && f2.const == false &&
        affineToRowVec guesses f0 == r0 &&
        affineToRowVec guesses f1 == r1 &&
        affineToRowVec guesses f2 == r2
  | .proj f0 f1 =>
      let v0 := affineToRowVec guesses f0
      let v1 := affineToRowVec guesses f1
      f0.const == false && f1.const == false &&
        ((v0 == r0 && v1 == r1) ||
         (v0 == r0 && v1 == r2) ||
         (v0 == r1 && v1 == r2) ||
         (v0 == r0 && v1 == (r1 ^^^ r2)) ||
         (v0 == r1 && v1 == (r0 ^^^ r2)) ||
         (v0 == r2 && v1 == (r0 ^^^ r1)))

def checkPolytopeCert {k : Nat} (guesses : List (Fin 768))
    (certs : List (TetrahedronConstraint k × CarryRel 768)) : Bool :=
  certs.all fun (c, rel) =>
    hasCarry xoroshiroSystem.carries rel && certMatchesConstraint guesses c rel

lemma gf2DotAux_foldl_xor {n : Nat} (mask v : BitVec n) (rs : Vector (Fin 768) n)
    (basis rowAcc : BitVec 384) (m : Nat) (hm : m ≤ n)
    (hl : ∀ i : Fin n, i.val < m → v.getLsbD i.val = xoroshiroSystem.evalRow basis rs[i]) :
    Bool.xor (gf2DotAux m mask v) (gf2InnerProduct rowAcc basis) =
      gf2InnerProduct (Fin.foldl m (fun acc (i : Fin m) =>
        let j : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
        if mask.getLsbD j.val then acc ^^^ xoroshiroSystem.row rs[j] else acc) rowAcc) basis := by
  induction m generalizing rowAcc with
  | zero => simp [gf2DotAux]
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le hm
    have hm' : k ≤ n := Nat.le_of_succ_le hm
    rw [Fin.foldl_succ_last, gf2DotAux]
    have hfold :
        Fin.foldl k (fun acc (i : Fin k) =>
          let j : Fin n := ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hm⟩
          if mask.getLsbD j.val then acc ^^^ xoroshiroSystem.row rs[j] else acc) rowAcc =
        Fin.foldl k (fun acc (i : Fin k) =>
          let j : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm'⟩
          if mask.getLsbD j.val then acc ^^^ xoroshiroSystem.row rs[j] else acc) rowAcc := by
      rfl
    rw [hfold]
    have hlast : v.getLsbD k = xoroshiroSystem.evalRow basis rs[k] :=
      hl ⟨k, hk⟩ (Nat.lt_succ_self k)
    have hrest : ∀ i : Fin n, i.val < k →
        v.getLsbD i.val = xoroshiroSystem.evalRow basis rs[i] :=
      fun i hi => hl i (Nat.lt_succ_of_lt hi)
    have ih' := ih rowAcc hm' hrest
    by_cases hmk : mask.getLsbD k
    · simp only [Fin.val_last, hmk, ↓reduceIte, gf2Dot_xor, ← ih', hlast, ArxGf2System.evalRow]
      exact Bool.xor_right_comm _ _ _
    · simp only [Fin.val_last, hmk, Bool.false_eq_true, ↓reduceIte, ← ih',
        Bool.false_and, Bool.xor_false]

lemma bvDot_eq_gf2Dot_linCombRows {n : Nat} (mask v : BitVec n) (rs : Vector (Fin 768) n)
    (basis : BitVec 384)
    (hv : ∀ i : Fin n, v.getLsbD i.val = xoroshiroSystem.evalRow basis rs[i]) :
    gf2InnerProduct mask v = gf2InnerProduct (linCombRows mask rs) basis := by
  have h := gf2DotAux_foldl_xor mask v rs basis (0#384) n (Nat.le_refl _)
    (fun i _ => hv i)
  rw [gf2Dot_zero, Bool.xor_false] at h
  simpa [gf2InnerProduct, linCombRows] using h

lemma getElem_rowsOfList {n : Nat} (rs : List (Fin 768)) (h : rs.length = n)
    (i : Nat) (hi : i < n) :
    (rowsOfList rs h)[i] = rs[i]'(h ▸ hi) :=
  rfl

lemma getLsbD_packOut2 (s : SeedPair) (i : Nat) (hi : i < 128) :
    (packOut2 (From2NextLongs s)).getLsbD i =
      xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) packOut2Rows[i] := by
  obtain ⟨s1, s2⟩ := s
  rw [From2NextLongs_eq_reg, packOut2Rows, getElem_rowsOfList _ _ i hi]
  simp only [packOut2, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp only [hlt, ite_true]
    rw [show (regIndices .o2 ++ regIndices .o1)[i] = Reg.o2.wire ⟨i, hlt⟩ by
      simp [regIndices, List.getElem_append_left, hlt]]
    exact (evalRow_reg s1 s2 .o2 ⟨i, hlt⟩).symm
  · simp only [hlt, ite_false]
    rw [show (regIndices .o2 ++ regIndices .o1)[i] = Reg.o1.wire ⟨i - 64, by omega⟩ by
      simp [regIndices, List.getElem_append_right, show 64 ≤ i by omega]]
    exact (evalRow_reg s1 s2 .o1 ⟨i - 64, by omega⟩).symm

lemma getLsbD_witness_eq_evalRow {k : Nat} (circ : Circuit 768)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (s : SeedPair) (i : Nat) (hi : i < k) :
    ((hk ▸ makeXoroSolution circ h).witness s).getLsbD i =
      xoroshiroSystem.evalRow (xoroshiroModel.basisOf s) (rowsOfList circ.guesses hk)[i] := by
  subst hk
  rw [getElem_rowsOfList]
  exact getLsbD_packTrace (xoroshiroSystem.evalRow (xoroshiroModel.basisOf s))
    circ.guesses i hi

public lemma affineBit_eval_witness_eq_gf2Dot {k : Nat} (circ : Circuit 768)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (s : SeedPair) (f : AffineBit k) (hf : f.const = false) :
    f.eval (From2NextLongs s) ((hk ▸ makeXoroSolution circ h).witness s) =
      gf2InnerProduct (affineToRowVec circ.guesses f) (xoroshiroModel.basisOf s) := by
  unfold AffineBit.eval affineToRowVec
  rw [hf, Bool.xor_false, dite_eq_left hk, gf2Dot_xor,
    bvDot_eq_gf2Dot_linCombRows (n := 128) f.obsMask _ packOut2Rows
      (xoroshiroModel.basisOf s) (fun i => getLsbD_packOut2 s i.val i.isLt),
    bvDot_eq_gf2Dot_linCombRows (n := k) f.guessMask _ (rowsOfList circ.guesses hk)
      (xoroshiroModel.basisOf s) (fun i => getLsbD_witness_eq_evalRow circ h hk s i.val i.isLt)]

lemma inTetrahedron_of_carry3Val {a b c d : Bool} (h : d = majCarry a b c) :
    inTetrahedron (a ^^ d) (b ^^ d) (c ^^ d) = true := by
  have hmaj : majCarry a b c = ((a && b) || (a && c) || (b && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  subst h
  rw [hmaj]
  exact localAdderLaw a b c

public lemma carryShiftedRows_inTetrahedron (s : SeedPair) (rel : CarryRel 768)
    (hrel : rel ∈ xoroshiroSystem.carries) :
    let (r0, r1, r2) := carryShiftedRows rel
    inTetrahedron
      (gf2InnerProduct r0 (xoroshiroModel.basisOf s))
      (gf2InnerProduct r1 (xoroshiroModel.basisOf s))
      (gf2InnerProduct r2 (xoroshiroModel.basisOf s)) = true := by
  let t := xoroshiroSystem.evalRow (xoroshiroModel.basisOf s)
  cases rel with
  | carry2 dst x y =>
    have h := inTetrahedron_of_carry3Val
      ((xoroshiroModel.carries_ok s _ hrel).trans
        (by cases t x <;> cases t y <;> rfl : (t x && t y) = majCarry (t x) (t y) false))
    simpa [carryShiftedRows, t, ArxGf2System.evalRow, gf2Dot_xor] using h
  | carry3 dst x y cin =>
    simpa [carryShiftedRows, t, ArxGf2System.evalRow, gf2Dot_xor] using
      inTetrahedron_of_carry3Val (xoroshiroModel.carries_ok s _ hrel)

lemma holds_of_cert {k : Nat} (circ : Circuit 768)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (c : TetrahedronConstraint k) (rel : CarryRel 768)
    (hhas : hasCarry xoroshiroSystem.carries rel = true)
    (hmatch : certMatchesConstraint circ.guesses c rel = true) (s : SeedPair) :
    c.holds (From2NextLongs s) ((hk ▸ makeXoroSolution circ h).witness s) = true := by
  have htet := carryShiftedRows_inTetrahedron s rel (hasCarry_eq_true.mp hhas)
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
    simp only [certMatchesConstraint, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hf0, hf1⟩, hcases⟩
    simp only [TetrahedronConstraint.holds,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f0 hf0,
      affineBit_eval_witness_eq_gf2Dot circ h hk s f1 hf1]
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := inTetrahedron_projections htet
    rcases hcases with (((((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩)
    · rw [h0, h1]; exact p1
    · rw [h0, h1]; exact p2
    · rw [h0, h1]; exact p3
    · rw [h0, h1, gf2Dot_xor]; exact p4
    · rw [h0, h1, gf2Dot_xor]; exact p5
    · rw [h0, h1, gf2Dot_xor]; exact p6

lemma satisfiesPolytope_of_cert {k : Nat} (circ : Circuit 768)
    (h : circ.check xoroshiroSystem = true) (hk : circ.guesses.length = k)
    (certs : List (TetrahedronConstraint k × CarryRel 768))
    (hcerts : checkPolytopeCert circ.guesses certs = true) :
    ∀ s : SeedPair,
      satisfiesPolytope (certs.map Prod.fst) (From2NextLongs s)
        ((hk ▸ makeXoroSolution circ h).witness s) = true := by
  intro s
  simp only [satisfiesPolytope, List.all_eq_true, List.mem_map]
  rintro _ ⟨⟨c', rel⟩, hpairMem, rfl⟩
  simp only [checkPolytopeCert, List.all_eq_true, Bool.and_eq_true] at hcerts
  obtain ⟨hhas, hmatch⟩ := hcerts (c', rel) hpairMem
  exact holds_of_cert circ h hk c' rel hhas hmatch s

def tetraCircOpt : Option (Circuit 768) :=
  let tetraMask : BitVec 768 :=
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
  (synthCircuitFromMask tetraMask).toOption

/-- The six affine forms of the three projected triangles (`tri0a`/`tri0b` is the first pair, etc.). -/
@[expose] public def tri0a : AffineBit 40 := guessBit 23 ^^^ guessBit 24
@[expose] public def tri0b : AffineBit 40 := guessBit 19
@[expose] public def tri1a : AffineBit 40 := guessBit 24 ^^^ guessBit 25
@[expose] public def tri1b : AffineBit 40 := guessBit 24 ^^^ guessBit 29
@[expose] public def tri2a : AffineBit 40 := guessBit 12 ^^^ guessBit 39
@[expose] public def tri2b : AffineBit 40 := guessBit 12 ^^^ obsBit 49

/-- The three linearly independent projected-triangle certificates (`S1_ca[13]`, `S1_ca[14]`,
    `S2_cb[49]`) exposed by `tetraMask`, paired with their carry gates in `xoroshiroSystem`. -/
@[expose] public def tetraCertList : List (TetrahedronConstraint 40 × CarryRel 768) :=
  [ (.proj tri0a tri0b, .carry3 269 13 77 268)
  , (.proj tri1a tri1b, .carry3 270 14 78 269)
  , (.proj tri2a tri2b, .carry3 689 608 177 688)
  ]

@[expose] public def tetraConstraints : List (TetrahedronConstraint 40) :=
  tetraCertList.map Prod.fst

lemma tetraCircOpt_valid :
    (tetraCircOpt.any fun c =>
      c.check xoroshiroSystem && c.guesses.length == 40 &&
        checkPolytopeCert c.guesses tetraCertList) = true := by
  native_decide

lemma tetraCircOpt_isSome : tetraCircOpt.isSome = true :=
  Option.isSome_of_any tetraCircOpt_valid

public def tetraCirc : Circuit 768 :=
  tetraCircOpt.get tetraCircOpt_isSome

public lemma tetraCirc_guesses : tetraCirc.guesses = tetraGuesses := by
  native_decide

public lemma tetraCirc_check : tetraCirc.check xoroshiroSystem = true := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

public lemma tetraCirc_guesses_len : tetraCirc.guesses.length = 40 := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

lemma tetraCert_valid : checkPolytopeCert tetraCirc.guesses tetraCertList = true := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

public lemma tetraRelaxationSoundness :
    ∀ s : SeedPair,
      satisfiesPolytope tetraConstraints (From2NextLongs s)
        ((tetraCirc_guesses_len ▸ makeXoroSolution tetraCirc tetraCirc_check).witness s) = true :=
  satisfiesPolytope_of_cert tetraCirc tetraCirc_check tetraCirc_guesses_len
    tetraCertList tetraCert_valid

lemma tetraConstraints_exclude (out : TwoOutputs) :
    satisfiesPolytope tetraConstraints out 0x0000880000#40 = false := by
  have h : tri0a.eval out 0x0000880000#40 = true ∧ tri0b.eval out 0x0000880000#40 = true := by
    simp only [tri0a, tri0b, AffineBit.eval_xor, eval_guessBit]
    decide
  simp [satisfiesPolytope, tetraConstraints, tetraCertList, TetrahedronConstraint.holds, h.1, h.2,
    inTriangle]

public theorem exists_relaxationSoundness :
    ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      (∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
      ∀ out : TwoOutputs, ∃ w : BitVec k, satisfiesPolytope cs out w = false :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints,
    tetraRelaxationSoundness, fun out => ⟨_, tetraConstraints_exclude out⟩⟩

public abbrev tetraWitness :=
  (tetraCirc_guesses_len ▸ makeXoroSolution tetraCirc tetraCirc_check).witness

section TetrahedronCertificates

public structure TetPoint where
  u0 : Bool
  u1 : Bool
  u2 : Bool

public def carryDots (rel : CarryRel 768) (x : BitVec 384) : TetPoint :=
  let (r0, r1, r2) := carryShiftedRows rel
  ⟨gf2InnerProduct r0 x, gf2InnerProduct r1 x, gf2InnerProduct r2 x⟩

public lemma carryDots_inTet (s : SeedPair) (rel : CarryRel 768)
    (hmem : rel ∈ xoroshiroSystem.carries) :
    let u := carryDots rel (xoroshiroModel.basisOf s)
    inTetrahedron u.u0 u.u1 u.u2 = true :=
  carryShiftedRows_inTetrahedron s rel hmem

public lemma tetraWitness_eval (s : SeedPair) (a : AffineBit 40) (hc : a.const = false := by rfl) :
    a.eval (From2NextLongs s) (tetraWitness s) =
      gf2InnerProduct (affineToRowVec tetraCirc.guesses a) (xoroshiroModel.basisOf s) :=
  affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s a hc

@[expose] public def tetPairDot (m : BitVec 6) (u v : TetPoint) : Bool :=
  (m.getLsbD 0 && u.u0) ^^ (m.getLsbD 1 && u.u1) ^^ (m.getLsbD 2 && u.u2) ^^
  (m.getLsbD 3 && v.u0) ^^ (m.getLsbD 4 && v.u1) ^^ (m.getLsbD 5 && v.u2)

lemma gf2Dot_ite_zero (b : Bool) (r x : BitVec 384) :
    gf2InnerProduct (if b then r else 0) x = (b && gf2InnerProduct r x) := by
  cases b <;> simp

@[expose] public def tetPairCombine (m : BitVec 6) (rel1 rel2 : CarryRel 768) : BitVec 384 :=
  let (r0, r1, r2) := carryShiftedRows rel1
  let (s0, s1, s2) := carryShiftedRows rel2
  (if m.getLsbD 0 then r0 else 0) ^^^ (if m.getLsbD 1 then r1 else 0) ^^^
    (if m.getLsbD 2 then r2 else 0) ^^^ (if m.getLsbD 3 then s0 else 0) ^^^
    (if m.getLsbD 4 then s1 else 0) ^^^ (if m.getLsbD 5 then s2 else 0)

public lemma gf2Dot_tetPairCombine (m : BitVec 6) (rel1 rel2 : CarryRel 768) (x : BitVec 384) :
    gf2InnerProduct (tetPairCombine m rel1 rel2) x =
      tetPairDot m (carryDots rel1 x) (carryDots rel2 x) := by
  simp only [tetPairCombine, tetPairDot, carryDots, gf2Dot_xor, gf2Dot_ite_zero]

public structure TripleCert where
  rel1 : CarryRel 768
  rel2 : CarryRel 768
  a1 : AffineBit 40
  a2 : AffineBit 40
  a3 : AffineBit 40
  neg1 : Bool := false
  neg2 : Bool := false
  neg3 : Bool := false
  mask1 : BitVec 6
  mask2 : BitVec 6
  mask3 : BitVec 6

@[expose] public def TripleCert.allTrue (c : TripleCert) (u v : TetPoint) : Bool :=
  (tetPairDot c.mask1 u v ^^ c.neg1) &&
    (tetPairDot c.mask2 u v ^^ c.neg2) &&
    (tetPairDot c.mask3 u v ^^ c.neg3)

@[expose] public def TripleCert.check (c : TripleCert) (guesses : List (Fin 768)) : Bool :=
  hasCarry xoroshiroSystem.carries c.rel1 &&
  hasCarry xoroshiroSystem.carries c.rel2 &&
  decide (∀ u0 u1 u2 v0 v1 v2 : Bool,
    inTetrahedron u0 u1 u2 = true → inTetrahedron v0 v1 v2 = true →
    c.allTrue ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ = false) &&
  c.a1.const == false && c.a2.const == false && c.a3.const == false &&
  (affineToRowVec guesses c.a1 == tetPairCombine c.mask1 c.rel1 c.rel2) &&
  (affineToRowVec guesses c.a2 == tetPairCombine c.mask2 c.rel1 c.rel2) &&
  (affineToRowVec guesses c.a3 == tetPairCombine c.mask3 c.rel1 c.rel2)

@[expose] public def TripleCert.holds (c : TripleCert) (out : TwoOutputs) (w : BitVec 40) : Prop :=
  ((c.a1.eval out w ^^ c.neg1) && (c.a2.eval out w ^^ c.neg2) &&
    (c.a3.eval out w ^^ c.neg3)) = false

public lemma TripleCert.sound (c : TripleCert) (h : c.check tetraCirc.guesses = true)
    (s : SeedPair) :
    c.holds (From2NextLongs s) (tetraWitness s) := by
  simp only [TripleCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hr1, hr2, hlaw, hc1, hc2, hc3, he1, he2, he3⟩
  simp only [TripleCert.holds, tetraWitness_eval s c.a1 hc1, tetraWitness_eval s c.a2 hc2,
    tetraWitness_eval s c.a3 hc3, he1, he2, he3, gf2Dot_tetPairCombine]
  exact hlaw _ _ _ _ _ _
    (carryDots_inTet s c.rel1 (hasCarry_eq_true.mp hr1))
    (carryDots_inTet s c.rel2 (hasCarry_eq_true.mp hr2))

public lemma satisfiesPolytope_tetraConstraints_iff (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔
      inTriangle (tri0a.eval out w) (tri0b.eval out w) = true ∧
      inTriangle (tri1a.eval out w) (tri1b.eval out w) = true ∧
      inTriangle (tri2a.eval out w) (tri2b.eval out w) = true := by
  simp only [satisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    TetrahedronConstraint.holds]

end TetrahedronCertificates
