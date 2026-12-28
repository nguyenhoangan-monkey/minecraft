module

public import Minecraft.Xoroshiro.Definition

import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
meta import Minecraft.Xoroshiro.CircuitSynth  -- shake: keep
meta import Minecraft.Xoroshiro.Definition  -- shake: keep

section LocalUnrankerHelpers

variable {m : Nat}

def updateWire {g : Nat} (k : Fin m)
    (prog : Cslib.Circuits.Program affineLUTSig m (g + 1)) : LUTCircuit m m :=
  ⟨prog, fun j => if j = k then .gate ⟨g, Nat.lt_succ_self g⟩ else .input j⟩

lemma eval_updateWire {g : Nat} (k : Fin m)
    (prog : Cslib.Circuits.Program affineLUTSig m (g + 1)) (x : Fin m → Bool) :
    (updateWire k prog).eval affineLUTInterp x =
      Function.update x k (prog.eval affineLUTInterp x ⟨g, Nat.lt_succ_self g⟩) := by
  funext j
  by_cases hj : j = k <;> simp [updateWire, Cslib.Circuits.Circuit.eval,
    Cslib.Circuits.Program.trace, hj]

def xorInto (i k : Fin m) : LUTCircuit m m :=
  updateWire k (.gate .empty ⟨.gate .xor, fun idx => if idx.val = 0 then .input i else .input k⟩)

def xorConstIntoLUT (b : Bool) (k : Fin m) : LUTCircuit m m :=
  updateWire k
    (.gate (.gate .empty ⟨.gate (.const b), Fin.elim0⟩)
      ⟨.gate .xor, fun idx => if idx.val = 0 then .gate 0 else .input k⟩)

def andXorInto (i j k : Fin m) : LUTCircuit m m :=
  updateWire k
    (.gate (.gate .empty ⟨.gate .and, fun idx => if idx.val = 0 then .input i else .input j⟩)
      ⟨.gate .xor, fun idx => if idx.val = 0 then .gate 0 else .input k⟩)

lemma eval_xorInto (i k : Fin m) (x : Fin m → Bool) :
    (xorInto i k).eval affineLUTInterp x = Function.update x k (x i ^^ x k) := by
  rw [xorInto, eval_updateWire]; rfl

lemma eval_xorConstIntoLUT (b : Bool) (k : Fin m) (x : Fin m → Bool) :
    (xorConstIntoLUT b k).eval affineLUTInterp x = Function.update x k (b ^^ x k) := by
  rw [xorConstIntoLUT, eval_updateWire]; rfl

lemma eval_andXorInto (i j k : Fin m) (x : Fin m → Bool) :
    (andXorInto i j k).eval affineLUTInterp x = Function.update x k ((x i && x j) ^^ x k) := by
  rw [andXorInto, eval_updateWire]; rfl

def parity (x : Fin m → Bool) (ts : List (Fin m)) : Bool :=
  ts.foldr (fun i acc => x i ^^ acc) false

lemma parity.append (x : Fin m → Bool) (l₁ l₂ : List (Fin m)) :
    parity x (l₁ ++ l₂) = (parity x l₁ ^^ parity x l₂) := by
  induction l₁ with
  | nil => simp [parity]
  | cons i l ih =>
    simp only [parity, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

lemma parity.map {n : Nat} (x : Fin m → Bool) (f : Fin n → Fin m) (l : List (Fin n)) :
    parity x (l.map f) = parity (x ∘ f) l := by
  simp [parity, List.foldr_map]

lemma parity.congr {x y : Fin m → Bool} {l : List (Fin m)}
    (h : ∀ a ∈ l, x a = y a) : parity x l = parity y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

def xorList (ts : List (Fin m)) (k : Fin m) : LUTCircuit m m :=
  ts.foldr (fun i c => (xorInto i k).comp c) (Cslib.Circuits.Circuit.wiring _ id)

lemma eval_xorList (ts : List (Fin m)) (k : Fin m) (hk : k ∉ ts) (x : Fin m → Bool) :
    (xorList ts k).eval affineLUTInterp x = Function.update x k (x k ^^ parity x ts) := by
  induction ts with
  | nil => simp [xorList, parity]
  | cons i ts ih =>
    have hik : i ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    simp only [List.mem_cons, not_or] at hk
    simp only [xorList, List.foldr_cons, Cslib.Circuits.Circuit.eval_comp] at ih ⊢
    rw [ih hk.2, eval_xorInto]
    simp [Function.update_of_ne hik, parity, Bool.xor_left_comm]

def andParityXorInto (ctrl : Fin m) (terms : List (Fin m)) (dst : Fin m) :
    LUTCircuit m m :=
  match terms with
  | [] => Cslib.Circuits.Circuit.wiring _ id
  | c :: cs =>
    (Cslib.Circuits.Circuit.wiring _ Fin.castSucc).comp
      (((andXorInto ctrl.castSucc (Fin.last m) dst.castSucc).comp
        (xorList (cs.map Fin.castSucc) (Fin.last m))).comp
        (Cslib.Circuits.Circuit.wiring _ (Fin.lastCases c id)))

lemma eval_andParityXorInto (ctrl : Fin m) (terms : List (Fin m)) (dst : Fin m)
    (x : Fin m → Bool) :
    (andParityXorInto ctrl terms dst).eval affineLUTInterp x =
      Function.update x dst (x dst ^^ (x ctrl && parity x terms)) := by
  cases terms with
  | nil =>
    funext j
    by_cases hj : j = dst <;> simp [andParityXorInto, parity, hj]
  | cons c cs =>
    have hlast : Fin.last m ∉ cs.map Fin.castSucc := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ h
      exact Fin.castSucc_ne_last j h
    simp only [andParityXorInto, Cslib.Circuits.Circuit.eval_comp,
      Cslib.Circuits.Circuit.eval_wiring, eval_xorList _ _ hlast, eval_andXorInto]
    have hpar : parity (x ∘ Fin.lastCases c id) (cs.map Fin.castSucc) = parity x cs := by
      simp [parity, List.foldr_map]
    rw [hpar]
    funext j
    by_cases hj : j = dst
    · subst hj
      simp only [Function.comp_apply, Function.update_self,
        Function.update_of_ne (Fin.castSucc_ne_last _),
        Fin.lastCases_castSucc, Fin.lastCases_last, id, parity, List.foldr_cons]
      rw [Bool.xor_comm]
    · simp only [Function.comp_apply, Function.update_of_ne hj,
        Function.update_of_ne (Fin.castSucc_inj.ne.mpr hj),
        Function.update_of_ne (Fin.castSucc_ne_last _),
        Fin.lastCases_castSucc, id]

def DigitsFit : (rs : List Nat) → (Fin (digitWidth rs) → Bool) → Prop
  | [], _ => True
  | r :: rs, t => (BitVec.ofFnLE fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat < r ∧
      DigitsFit rs fun j => t (Fin.natAdd _ j)

lemma exists_digitBits_eq :
    ∀ (rs : List Nat) (t : Fin (digitWidth rs) → Bool), DigitsFit rs t → ∃ g, digitBits rs g = t
  | [], t, _ => ⟨⟨0, Nat.one_pos⟩, funext fun l => l.elim0⟩
  | r :: rs, t, ⟨hx, hrest⟩ => by
    obtain ⟨g', hg'⟩ := exists_digitBits_eq rs _ hrest
    set x := (BitVec.ofFnLE fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat with hxdef
    let g : Fin (r * rs.prod) := finProdFinEquiv (⟨x, hx⟩, g')
    have h1 : g.val / rs.prod = x :=
      congrArg (fun p : Fin r × Fin rs.prod => p.1.val) (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    have h2 : Fin.modNat (m := r) g = g' :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    refine ⟨g, funext fun l => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · refine (digitBits_cons_castAdd r rs g i).trans ?_
      rw [h1, hxdef, BitVec.testBit_toNat, BitVec.getLsbD_ofFnLE]
      simp
    · refine (digitBits_cons_natAdd r rs g j).trans ?_
      rw [h2, hg']

lemma digitFit_three (f : Fin (Nat.clog 2 3) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩)) = true) : (BitVec.ofFnLE f).toNat < 3 := by
  revert f; decide

lemma digitFit_seven (f : Fin (Nat.clog 2 7) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩)) = true) :
    (BitVec.ofFnLE f).toNat < 7 := by
  revert f; decide

def filterList {n : Nat} (p : BitVec n → Bool) : List (BitVec n) :=
  ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter p

def filterUnrank {n : Nat} (p : BitVec n → Bool) (i : Nat) : BitVec n :=
  (filterList p).getD i 0

lemma mem_filterList {n : Nat} (p : BitVec n → Bool) (u : BitVec n) :
    u ∈ filterList p ↔ p u = true := by
  simp only [filterList, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨a, _, hau⟩, hpa⟩
    exact hau ▸ hpa
  · exact fun hu => ⟨⟨u.toNat, u.isLt, by simp⟩, hu⟩

lemma filterUnrank_surj {n M : Nat} (p : BitVec n → Bool)
    (hlen : (filterList p).length ≤ M) (u : BitVec n) (hu : p u = true) :
    ∃ i < M, filterUnrank p i = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_filterList p u).mpr hu)
  refine ⟨k, hk.trans_le hlen, ?_⟩
  rw [filterUnrank, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact hget

end LocalUnrankerHelpers

public structure AffineBit (k : Nat) where
  obsMask   : BitVec 128
  guessMask : BitVec k
  const     : Bool

@[expose] public def packOut2 (out : TwoOutputs) : BitVec 128 := out.1 ++ out.2

@[expose] public def AffineBit.eval {k : Nat} (f : AffineBit k) (out : TwoOutputs) (w : BitVec k) : Bool :=
  gf2InnerProduct f.obsMask (packOut2 out) ^^ gf2InnerProduct f.guessMask w ^^ f.const

def mkBit (guessMask : BitVec 40) (obsMask : BitVec 128 := 0#128) : AffineBit 40 :=
  { obsMask, guessMask, const := false }

def AffineBit.xor {k : Nat} (a b : AffineBit k) : AffineBit k where
  obsMask := a.obsMask ^^^ b.obsMask
  guessMask := a.guessMask ^^^ b.guessMask
  const := a.const ^^ b.const

instance {k : Nat} : XorOp (AffineBit k) := ⟨AffineBit.xor⟩

lemma AffineBit.eq_of_fields {k : Nat} {a b : AffineBit k}
    (hobs : a.obsMask = b.obsMask := by decide)
    (hguess : a.guessMask = b.guessMask := by decide)
    (hconst : a.const = b.const := by decide) : a = b := by
  cases a
  cases b
  simp_all

lemma AffineBit.eval_xor {k : Nat} (a b : AffineBit k) (out : TwoOutputs) (w : BitVec k) :
    (a ^^^ b).eval out w = (a.eval out w ^^ b.eval out w) := by
  change (a.xor b).eval out w = _
  simp only [AffineBit.eval, AffineBit.xor, gf2Dot_xor, Bool.xor_assoc, Bool.xor_left_comm]

lemma AffineBit.eval_zeroGuess {k : Nat} (a : AffineBit k) (out : TwoOutputs) :
    a.eval out (0#k) = (gf2InnerProduct a.obsMask (packOut2 out) ^^ a.const) := by
  simp [AffineBit.eval]

def AffineBit.not {k : Nat} (a : AffineBit k) : AffineBit k :=
  { a with const := !a.const }

lemma AffineBit.eval_not {k : Nat} (a : AffineBit k) (out : TwoOutputs) (w : BitVec k) :
    (a.not).eval out w = !(a.eval out w) := by
  cases h : a.const <;> simp [AffineBit.not, AffineBit.eval, h]

def AffineBit.clearPivot {k : Nat} (a : AffineBit k) (p : Fin k) : AffineBit k :=
  { a with guessMask := a.guessMask &&& (BitVec.allOnes k ^^^ BitVec.twoPow k p.val) }

lemma AffineBit.getLsbD_clearPivot {k : Nat} (a : AffineBit k) (p : Fin k) :
    (a.clearPivot p).guessMask.getLsbD p.val = false := by
  simp [AffineBit.clearPivot, p.isLt]

def obsBit (i : Fin 128) : AffineBit 40 := mkBit 0#40 (BitVec.twoPow 128 i.1)

def guessBit (i : Fin 40) : AffineBit 40 := mkBit (BitVec.twoPow 40 i.1)

lemma eval_obsBit (i : Fin 128) (out : TwoOutputs) (w : BitVec 40) :
    (obsBit i).eval out w = (packOut2 out).getLsbD i.1 := by
  simp [obsBit, mkBit, AffineBit.eval, gf2Dot_unit _ i]

lemma eval_guessBit (i : Fin 40) (out : TwoOutputs) (w : BitVec 40) :
    (guessBit i).eval out w = w.getLsbD i.1 := by
  simp [guessBit, mkBit, AffineBit.eval, gf2Dot_unit _ i]

def tetraGuesses : List (Fin 768) :=
  [1, 15, 17, 19, 51, 65, 100, 111, 143, 160, 161, 167, 177, 178, 192, 206, 208, 210, 232, 233,
   235, 250, 252, 268, 269, 270, 285, 302, 320, 334, 351, 367, 369, 526, 544, 594, 624, 654, 671, 689]


@[expose] public def inTetrahedron (u0 u1 u2 : Bool) : Bool :=
  !(u0 && u1) && !(u0 && u2) && !(u1 && u2)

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

def packOut2Rows : Vector (Fin 768) 128 :=
  rowsOfList (regIndices .o2 ++ regIndices .o1) (by simp [regIndices])

def linCombRows {n : Nat} (mask : BitVec n) (rs : Vector (Fin 768) n) :
    BitVec 384 :=
  Fin.foldl n (fun acc i =>
    if mask.getLsbD i.val then acc ^^^ xoroshiroSystem.row rs[i] else acc) (0#384)

def affineToRowVec {k : Nat} (guesses : List (Fin 768)) (f : AffineBit k) :
    BitVec 384 :=
  linCombRows f.obsMask packOut2Rows ^^^
    if h : guesses.length = k then linCombRows f.guessMask (rowsOfList guesses h) else 0#384

def carryShiftedRows : CarryRel 768 →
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

lemma affineBit_eval_witness_eq_gf2Dot {k : Nat} (circ : Circuit 768)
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

lemma carryShiftedRows_inTetrahedron (s : SeedPair) (rel : CarryRel 768)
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

def tri0a : AffineBit 40 := guessBit 23 ^^^ guessBit 24
def tri0b : AffineBit 40 := guessBit 19
def tri1a : AffineBit 40 := guessBit 24 ^^^ guessBit 25
def tri1b : AffineBit 40 := guessBit 24 ^^^ guessBit 29
def tri2a : AffineBit 40 := guessBit 12 ^^^ guessBit 39
def tri2b : AffineBit 40 := guessBit 12 ^^^ obsBit 49

def tetraCertList : List (TetrahedronConstraint 40 × CarryRel 768) :=
  [ (.proj tri0a tri0b, .carry3 269 13 77 268)
  , (.proj tri1a tri1b, .carry3 270 14 78 269)
  , (.proj tri2a tri2b, .carry3 689 608 177 688)
  ]

def tetraConstraints : List (TetrahedronConstraint 40) :=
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

lemma tetraCirc_guesses : tetraCirc.guesses = tetraGuesses := by
  native_decide

public lemma tetraCirc_check : tetraCirc.check xoroshiroSystem = true := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

public lemma tetraCirc_guesses_len : tetraCirc.guesses.length = 40 := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

public lemma tetraCirc_gateCost : tetraCirc.gateCost = 2246 := by
  native_decide

lemma tetraCert_valid : checkPolytopeCert tetraCirc.guesses tetraCertList = true := by
  have h := Option.get_of_any_eq_true _ _ tetraCircOpt_valid
  simp_all [tetraCirc]

lemma tetraRelaxationSoundness :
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

structure TetPoint where
  u0 : Bool
  u1 : Bool
  u2 : Bool

def carryDots (rel : CarryRel 768) (x : BitVec 384) : TetPoint :=
  let (r0, r1, r2) := carryShiftedRows rel
  ⟨gf2InnerProduct r0 x, gf2InnerProduct r1 x, gf2InnerProduct r2 x⟩

lemma carryDots_inTet (s : SeedPair) (rel : CarryRel 768)
    (hmem : rel ∈ xoroshiroSystem.carries) :
    let u := carryDots rel (xoroshiroModel.basisOf s)
    inTetrahedron u.u0 u.u1 u.u2 = true :=
  carryShiftedRows_inTetrahedron s rel hmem

lemma tetraWitness_eval (s : SeedPair) (a : AffineBit 40) (hc : a.const = false := by rfl) :
    a.eval (From2NextLongs s) (tetraWitness s) =
      gf2InnerProduct (affineToRowVec tetraCirc.guesses a) (xoroshiroModel.basisOf s) :=
  affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s a hc

def tetPairDot (m : BitVec 6) (u v : TetPoint) : Bool :=
  (m.getLsbD 0 && u.u0) ^^ (m.getLsbD 1 && u.u1) ^^ (m.getLsbD 2 && u.u2) ^^
  (m.getLsbD 3 && v.u0) ^^ (m.getLsbD 4 && v.u1) ^^ (m.getLsbD 5 && v.u2)

lemma gf2Dot_ite_zero (b : Bool) (r x : BitVec 384) :
    gf2InnerProduct (if b then r else 0) x = (b && gf2InnerProduct r x) := by
  cases b <;> simp

def tetPairCombine (m : BitVec 6) (rel1 rel2 : CarryRel 768) : BitVec 384 :=
  let (r0, r1, r2) := carryShiftedRows rel1
  let (s0, s1, s2) := carryShiftedRows rel2
  (if m.getLsbD 0 then r0 else 0) ^^^ (if m.getLsbD 1 then r1 else 0) ^^^
    (if m.getLsbD 2 then r2 else 0) ^^^ (if m.getLsbD 3 then s0 else 0) ^^^
    (if m.getLsbD 4 then s1 else 0) ^^^ (if m.getLsbD 5 then s2 else 0)

lemma gf2Dot_tetPairCombine (m : BitVec 6) (rel1 rel2 : CarryRel 768) (x : BitVec 384) :
    gf2InnerProduct (tetPairCombine m rel1 rel2) x =
      tetPairDot m (carryDots rel1 x) (carryDots rel2 x) := by
  simp only [tetPairCombine, tetPairDot, carryDots, gf2Dot_xor, gf2Dot_ite_zero]

structure TripleCert where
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

def TripleCert.allTrue (c : TripleCert) (u v : TetPoint) : Bool :=
  (tetPairDot c.mask1 u v ^^ c.neg1) &&
    (tetPairDot c.mask2 u v ^^ c.neg2) &&
    (tetPairDot c.mask3 u v ^^ c.neg3)

def TripleCert.check (c : TripleCert) (guesses : List (Fin 768)) : Bool :=
  hasCarry xoroshiroSystem.carries c.rel1 &&
  hasCarry xoroshiroSystem.carries c.rel2 &&
  decide (∀ u0 u1 u2 v0 v1 v2 : Bool,
    inTetrahedron u0 u1 u2 = true → inTetrahedron v0 v1 v2 = true →
    c.allTrue ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ = false) &&
  c.a1.const == false && c.a2.const == false && c.a3.const == false &&
  (affineToRowVec guesses c.a1 == tetPairCombine c.mask1 c.rel1 c.rel2) &&
  (affineToRowVec guesses c.a2 == tetPairCombine c.mask2 c.rel1 c.rel2) &&
  (affineToRowVec guesses c.a3 == tetPairCombine c.mask3 c.rel1 c.rel2)

def TripleCert.holds (c : TripleCert) (out : TwoOutputs) (w : BitVec 40) : Prop :=
  ((c.a1.eval out w ^^ c.neg1) && (c.a2.eval out w ^^ c.neg2) &&
    (c.a3.eval out w ^^ c.neg3)) = false

lemma TripleCert.sound (c : TripleCert) (h : c.check tetraCirc.guesses = true)
    (s : SeedPair) :
    c.holds (From2NextLongs s) (tetraWitness s) := by
  simp only [TripleCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hr1, hr2, hlaw, hc1, hc2, hc3, he1, he2, he3⟩
  simp only [TripleCert.holds, tetraWitness_eval s c.a1 hc1, tetraWitness_eval s c.a2 hc2,
    tetraWitness_eval s c.a3 hc3, he1, he2, he3, gf2Dot_tetPairCombine]
  exact hlaw _ _ _ _ _ _
    (carryDots_inTet s c.rel1 (hasCarry_eq_true.mp hr1))
    (carryDots_inTet s c.rel2 (hasCarry_eq_true.mp hr2))

lemma satisfiesPolytope_tetraConstraints_iff (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔
      inTriangle (tri0a.eval out w) (tri0b.eval out w) = true ∧
      inTriangle (tri1a.eval out w) (tri1b.eval out w) = true ∧
      inTriangle (tri2a.eval out w) (tri2b.eval out w) = true := by
  simp only [satisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    TetrahedronConstraint.holds]

end TetrahedronCertificates

abbrev GuessBits := BitVec 40

section Shears

def shearGuess (pivot : Fin 40) (mask : GuessBits) (offset : Bool) (w : GuessBits) : GuessBits :=
  if gf2InnerProduct mask w ^^ offset then w ^^^ BitVec.twoPow 40 pivot.val else w

lemma gf2Dot_shearGuess (pivot : Fin 40) (mask query : GuessBits) (offset : Bool)
    (w : GuessBits) :
    gf2InnerProduct query (shearGuess pivot mask offset w) =
      if query.getLsbD pivot.val then
        (gf2InnerProduct (query ^^^ mask) w ^^ offset)
      else gf2InnerProduct query w := by
  unfold shearGuess
  cases hb : (gf2InnerProduct mask w ^^ offset) <;> cases hm : query.getLsbD pivot.val <;>
    simp only [gf2Dot_xor, gf2Dot_xor_right, gf2Dot_unit_right,
      Bool.xor_assoc, hb, hm, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

lemma shearGuess_involutive (pivot : Fin 40) (mask : GuessBits) (offset : Bool)
    (hzero : mask.getLsbD pivot.val = false) (w : GuessBits) :
    shearGuess pivot mask offset (shearGuess pivot mask offset w) = w := by
  have hdot : gf2InnerProduct mask (shearGuess pivot mask offset w) =
      gf2InnerProduct mask w := by
    rw [gf2Dot_shearGuess, hzero]
    simp
  rw [shearGuess, hdot, shearGuess]
  split_ifs <;> simp [BitVec.xor_assoc]

section StateWires

abbrev obsWire (i : Fin 128) : Fin 168 := Fin.castAdd 40 i
abbrev guessWire (j : Fin 40) : Fin 168 := Fin.natAdd 128 j

def stateWires (out : TwoOutputs) (v : GuessBits) : Fin 168 → Bool :=
  Fin.append (fun i : Fin 128 => (packOut2 out).getLsbD i.val)
    (fun j : Fin 40 => v.getLsbD j.val)

lemma stateWires_obs (out : TwoOutputs) (v : GuessBits) (i : Fin 128) :
    stateWires out v (obsWire i) = (packOut2 out).getLsbD i.val :=
  Fin.append_left _ _ i

lemma stateWires_guess (out : TwoOutputs) (v : GuessBits) (j : Fin 40) :
    stateWires out v (guessWire j) = v.getLsbD j.val :=
  Fin.append_right _ _ j

lemma obsWire_ne_guessWire (i : Fin 128) (j : Fin 40) : obsWire i ≠ guessWire j := by
  simp [Fin.ext_iff]
  omega

lemma stateWires_shearGuess (out : TwoOutputs) (pivot : Fin 40) (mask : GuessBits)
    (offset : Bool) (v : GuessBits) :
    stateWires out (shearGuess pivot mask offset v) =
      Function.update (stateWires out v) (guessWire pivot)
        (v.getLsbD pivot.val ^^ (gf2InnerProduct mask v ^^ offset)) := by
  funext x
  refine Fin.addCases (m := 128) (n := 40) (fun i => ?_) (fun j => ?_) x
  · change stateWires out _ (obsWire i) = _
    rw [Function.update_of_ne (obsWire_ne_guessWire i pivot), stateWires_obs, stateWires_obs]
  · change stateWires out _ (guessWire j) = _
    by_cases hj : j = pivot
    · subst hj
      simp only [stateWires_guess, Function.update_self, shearGuess]
      cases gf2InnerProduct mask v ^^ offset <;> simp
    · rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hj)]
      simp only [stateWires_guess, shearGuess]
      have hval : j.val ≠ pivot.val := fun h => hj (Fin.ext h)
      split_ifs <;> simp [hval]

end StateWires

section MaskTerms

def maskTermsBelow {n : Nat} (m : BitVec n) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => (if m.getLsbD k then [⟨k, hk⟩] else []) ++ maskTermsBelow m k (by omega)

def maskTerms {n : Nat} (m : BitVec n) : List (Fin n) :=
  maskTermsBelow m n le_rfl

lemma parity_maskTerms {n : Nat} (m w : BitVec n) :
    parity (fun j => w.getLsbD j.1) (maskTerms m) = gf2InnerProduct m w := by
  suffices h : ∀ k (hk : k ≤ n), parity (fun j => w.getLsbD j.1) (maskTermsBelow m k hk) =
      gf2DotAux k m w from h n le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [maskTermsBelow, parity.append, ih (by omega), gf2DotAux]
    have hkn : k < n := by omega
    cases m.getLsbD k <;> simp [parity, Bool.xor_comm, BitVec.getLsbD_eq_getElem hkn]

lemma getLsbD_eq_true_of_mem_maskTerms {n : Nat} {m : BitVec n} {i : Fin n}
    (hi : i ∈ maskTerms m) : m.getLsbD i.1 = true := by
  suffices h : ∀ k (hk : k ≤ n), i ∈ maskTermsBelow m k hk → m.getLsbD i.1 = true from h n le_rfl hi
  intro k
  induction k with
  | zero => intro _ hmem; simp [maskTermsBelow] at hmem
  | succ k ih =>
    intro hk hmem
    rw [maskTermsBelow, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · split_ifs at hmem with hbit
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hbit
      · simp at hmem
    · exact ih (by omega) hmem

lemma ne_of_mem_maskTerms {n : Nat} {m : BitVec n} {i j : Fin n} (hi : i ∈ maskTerms m)
    (hj : m.getLsbD j.1 = false) : i ≠ j := by
  rintro rfl
  rw [getLsbD_eq_true_of_mem_maskTerms hi] at hj
  exact Bool.noConfusion hj

end MaskTerms

structure ShearStep where
  p : Fin 40
  form : AffineBit 40
  hzero : form.guessMask.getLsbD p.1 = false := by decide
  condObs : Option (Fin 128) := none
  condMask : GuessBits := 0#40
  hcond : condMask.getLsbD p.1 = false := by decide

def shearPivot (p : Fin 40) (a : AffineBit 40) : ShearStep where
  p := p
  form := a.clearPivot p
  hzero := a.getLsbD_clearPivot p
  hcond := by simp

def ShearStep.condBit (st : ShearStep) (out : TwoOutputs) : Bool :=
  match st.condObs with
  | none => false
  | some i => (packOut2 out).getLsbD i.1

def ShearStep.effectiveMask (st : ShearStep) (out : TwoOutputs) : GuessBits :=
  st.form.guessMask ^^^ (if st.condBit out then st.condMask else 0#40)

def ShearStep.offset (st : ShearStep) (out : TwoOutputs) : Bool :=
  st.form.eval out 0#40

lemma ShearStep.getLsbD_xor_condMask (st : ShearStep) (b : Bool) :
    (st.form.guessMask ^^^ (if b then st.condMask else 0#40)).getLsbD st.p.1 = false := by
  rw [BitVec.getLsbD_xor, st.hzero]
  cases b
  · simp
  · simpa using st.hcond

lemma ShearStep.gf2Dot_effectiveMask (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    gf2InnerProduct (st.effectiveMask out) v =
      (gf2InnerProduct st.form.guessMask v ^^
        (st.condBit out && gf2InnerProduct st.condMask v)) := by
  unfold ShearStep.effectiveMask
  cases st.condBit out <;> simp [gf2Dot_xor]

def ShearStep.formWires (st : ShearStep) : List (Fin 168) :=
  (maskTerms st.form.obsMask).map obsWire ++ (maskTerms st.form.guessMask).map guessWire

lemma ShearStep.guessWire_p_not_mem_formWires (st : ShearStep) : guessWire st.p ∉ st.formWires := by
  rw [ShearStep.formWires, List.mem_append, not_or]
  constructor
  · intro hmem
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
    have hval := congrArg Fin.val hi
    simp only [obsWire, guessWire, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · intro hmem
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp hmem
    exact ne_of_mem_maskTerms hj st.hzero ((Fin.natAdd_inj 128).mp hji)

def ShearStep.affineCircuit (st : ShearStep) : LUTCircuit 168 168 :=
  if st.form.const then
    (xorConstIntoLUT true (guessWire st.p)).comp (xorList st.formWires (guessWire st.p))
  else
    xorList st.formWires (guessWire st.p)

def ShearStep.circuit (st : ShearStep) : LUTCircuit 168 168 :=
  match st.condObs with
  | some i =>
    (andParityXorInto (obsWire i) ((maskTerms st.condMask).map guessWire) (guessWire st.p)).comp
      st.affineCircuit
  | none => st.affineCircuit

lemma ShearStep.eval_affineCircuit (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.affineCircuit.eval affineLUTInterp (stateWires out v) =
      Function.update (stateWires out v) (guessWire st.p)
        (v.getLsbD st.p.1 ^^ (gf2InnerProduct st.form.guessMask v ^^ st.offset out)) := by
  have hObsComp : stateWires out v ∘ obsWire = fun i => (packOut2 out).getLsbD i.1 :=
    funext (stateWires_obs out v)
  have hGuessComp : stateWires out v ∘ guessWire = fun j => v.getLsbD j.1 :=
    funext (stateWires_guess out v)
  have hTermsParity : parity (stateWires out v) st.formWires =
      (gf2InnerProduct st.form.obsMask (packOut2 out) ^^ gf2InnerProduct st.form.guessMask v) := by
    rw [ShearStep.formWires, parity.append, parity.map, parity.map, hObsComp, hGuessComp,
      parity_maskTerms, parity_maskTerms]
  have hEvalTerms := eval_xorList st.formWires (guessWire st.p)
    st.guessWire_p_not_mem_formWires (stateWires out v)
  have hOffset : st.offset out =
      (gf2InnerProduct st.form.obsMask (packOut2 out) ^^ st.form.const) :=
    st.form.eval_zeroGuess out
  unfold ShearStep.affineCircuit
  split_ifs with hConst
  · rw [Cslib.Circuits.Circuit.eval_comp, hEvalTerms, eval_xorConstIntoLUT, hTermsParity]
    simp only [Function.update_self, Function.update_idem, stateWires_guess]
    congr 1
    rw [hOffset, hConst]
    grind
  · rw [hEvalTerms, hTermsParity]
    simp only [stateWires_guess]
    congr 1
    have hConst' : st.form.const = false := by simpa using hConst
    rw [hOffset, hConst', Bool.xor_false]
    grind

lemma ShearStep.eval_circuit (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.circuit.eval affineLUTInterp (stateWires out v) =
      stateWires out (shearGuess st.p (st.effectiveMask out) (st.offset out) v) := by
  rw [stateWires_shearGuess, ShearStep.gf2Dot_effectiveMask]
  unfold ShearStep.circuit
  cases hi : st.condObs with
  | none =>
    rw [ShearStep.eval_affineCircuit]
    simp [ShearStep.condBit, hi]
  | some i =>
    rw [Cslib.Circuits.Circuit.eval_comp, ShearStep.eval_affineCircuit, eval_andParityXorInto]
    have hObsNe : obsWire i ≠ guessWire st.p := obsWire_ne_guessWire i st.p
    have hObsValue (val : Bool) :
        Function.update (stateWires out v) (guessWire st.p) val (obsWire i) =
          (packOut2 out).getLsbD i.1 := by
      rw [Function.update_of_ne hObsNe, stateWires_obs]
    have hCondParity (val : Bool) :
        parity (Function.update (stateWires out v) (guessWire st.p) val)
            ((maskTerms st.condMask).map guessWire) = gf2InnerProduct st.condMask v := by
      rw [parity.map, ← parity_maskTerms]
      refine parity.congr fun j hj => ?_
      have hjNe : j ≠ st.p := ne_of_mem_maskTerms hj st.hcond
      rw [Function.comp_apply, Function.update_of_ne (by simpa [Fin.ext_iff] using hjNe),
        stateWires_guess]
    rw [hObsValue, hCondParity]
    simp only [Function.update_self, Function.update_idem, ShearStep.condBit, hi]
    congr 1
    grind

def ShearStep.shear (st : ShearStep) (out : TwoOutputs) (v : GuessBits) : GuessBits :=
  shearGuess st.p (st.effectiveMask out) (st.offset out) v

lemma ShearStep.shear_involutive (st : ShearStep) (out : TwoOutputs) :
    Function.Involutive (st.shear out) :=
  fun w => shearGuess_involutive _ _ _ (st.getLsbD_xor_condMask _) w

def ShearStep.equiv (st : ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits where
  toFun := st.shear out
  invFun := st.shear out
  left_inv := st.shear_involutive out
  right_inv := st.shear_involutive out

def ShearStep.specialize (st : ShearStep) (b : Bool) : ShearStep where
  p := st.p
  form := { st.form with
    guessMask := st.form.guessMask ^^^ (if b then st.condMask else 0#40) }
  hzero := st.getLsbD_xor_condMask b
  condObs := none
  condMask := 0#40
  hcond := by simp

lemma ShearStep.equiv_eq_specialize (st : ShearStep) (out : TwoOutputs) {b : Bool}
    (hb : st.condBit out = b ∨ st.condMask = 0#40) :
    st.equiv out = (st.specialize b).equiv out := by
  have hEffMask : st.effectiveMask out = (st.specialize b).effectiveMask out := by
    rcases hb with hGate | hCondMask
    · simp only [ShearStep.effectiveMask, hGate]
      simp [ShearStep.specialize, ShearStep.condBit]
    · simp [ShearStep.effectiveMask, ShearStep.specialize, hCondMask, ShearStep.condBit]
  have hOffset : st.offset out = (st.specialize b).offset out := by
    simp only [ShearStep.offset, ShearStep.specialize, AffineBit.eval_zeroGuess]
  have hP : (st.specialize b).p = st.p := rfl
  ext w : 1
  change st.shear out w = (st.specialize b).shear out w
  simp only [ShearStep.shear, hEffMask, hOffset, hP]

def ShearStep.pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  if a.guessMask.getLsbD st.p.1 then a ^^^ st.form else a

lemma ShearStep.eval_equiv (st : ShearStep) (hc : st.condMask = 0#40) (a : AffineBit 40)
    (out : TwoOutputs) (w : GuessBits) :
    a.eval out (st.equiv out w) = (st.pullback a).eval out w := by
  have hEffMask : st.effectiveMask out = st.form.guessMask := by
    simp [ShearStep.effectiveMask, hc]
  have hOffset : st.offset out =
      (gf2InnerProduct st.form.obsMask (packOut2 out) ^^ st.form.const) :=
    st.form.eval_zeroGuess out
  change a.eval out (st.shear out w) = _
  simp only [ShearStep.shear, hEffMask]
  unfold ShearStep.pullback
  split_ifs with hPivot
  · rw [AffineBit.eval_xor]
    simp only [AffineBit.eval, gf2Dot_shearGuess, hPivot, ↓reduceIte, gf2Dot_xor, hOffset]
    grind
  · simp only [AffineBit.eval, gf2Dot_shearGuess, hPivot, Bool.false_eq_true, ↓reduceIte]

def applyShears (steps : List ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

lemma eval_applyShears (steps : List ShearStep) (hc : ∀ s ∈ steps, s.condMask = 0#40)
    (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears, List.foldr_cons, Equiv.trans_apply] at ih ⊢
    rw [ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)), s.eval_equiv (hc s List.mem_cons_self)]

lemma target_eval_eq_eval_applyShears (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (hc : ∀ s ∈ steps, s.condMask = 0#40 := by decide)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears steps hc, h]

lemma applyShears_specialize (steps : List ShearStep) (out : TwoOutputs) (b : Bool)
    (hb : ∀ s ∈ steps, s.condBit out = b ∨ s.condMask = 0#40) :
    applyShears steps out = applyShears (steps.map (·.specialize b)) out := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, List.map_cons, List.foldr_cons] at ih ⊢
    rw [s.equiv_eq_specialize out (hb s List.mem_cons_self),
      ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))]

lemma condMask_eq_zero_of_map_specialize (steps : List ShearStep) (b : Bool) :
    ∀ s ∈ steps.map (·.specialize b), s.condMask = 0#40 :=
  List.forall_mem_map.mpr fun _ _ => rfl

def applyShearsInvCircuit : List ShearStep → LUTCircuit 168 168
  | [] => Cslib.Circuits.Circuit.wiring _ id
  | s :: ss => s.circuit.comp (applyShearsInvCircuit ss)

lemma eval_applyShearsInvCircuit (steps : List ShearStep) (out : TwoOutputs) (v : GuessBits) :
    (applyShearsInvCircuit steps).eval affineLUTInterp (stateWires out v) =
      stateWires out ((applyShears steps out).symm v) := by
  induction steps generalizing v with
  | nil =>
    simp only [applyShearsInvCircuit, Cslib.Circuits.Circuit.eval_wiring, Function.comp_id]
    rfl
  | cons s ss ih =>
    rw [applyShearsInvCircuit, Cslib.Circuits.Circuit.eval_comp, ih, ShearStep.eval_circuit]
    rfl

end Shears

section BitVecEquivs

def completePerm (n : Nat) (front : List Nat) : List Nat :=
  front ++ (List.range n).filter (· ∉ front)

def permOfList {n : Nat} (xs : List Nat)
    (h : ∀ i : Fin n,
      xs.getD i.1 0 < n ∧ xs.idxOf i.1 < n ∧
      xs.idxOf (xs.getD i.1 0) = i.1 ∧ xs.getD (xs.idxOf i.1) 0 = i.1 := by decide) :
    Fin n ≃ Fin n where
  toFun i := ⟨xs.getD i.1 0, (h i).1⟩
  invFun j := ⟨xs.idxOf j.1, (h j).2.1⟩
  left_inv i := Fin.ext (h i).2.2.1
  right_inv j := Fin.ext (h j).2.2.2

def bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) : BitVec n ≃ BitVec n where
  toFun v := BitVec.ofFnLE fun i => v.getLsbD (σ i).val
  invFun v := BitVec.ofFnLE fun i => v.getLsbD (σ.symm i).val
  left_inv v := BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getElem_ofFnLE, hi]
  right_inv v := BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getElem_ofFnLE, hi]

lemma getLsbD_bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat) (hi : i < n) :
    (bvPermEquiv σ v).getLsbD i = v.getLsbD (σ ⟨i, hi⟩).val := by
  simp [bvPermEquiv, hi, BitVec.getElem_ofFnLE]

lemma getLsbD_bvPermEquiv_symm {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat)
    (hi : i < n) : ((bvPermEquiv σ).symm v).getLsbD i = v.getLsbD (σ.symm ⟨i, hi⟩).val := by
  simp [bvPermEquiv, hi, BitVec.getElem_ofFnLE]

def guessSplit (a b : Nat) (hab : a + b = 40) : GuessBits ≃ BitVec a × BitVec b where
  toFun v := (v.extractLsb' 0 a, v.extractLsb' a b)
  invFun p := (p.2 ++ p.1).cast (by omega)
  left_inv v := BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs with hia
    · simp [hia]
    · simp [show i - a < b by omega, Nat.add_sub_cancel' (Nat.le_of_not_lt hia)]
  right_inv := fun ⟨x, y⟩ => by
    refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
      (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    · simp [BitVec.getLsbD_append, hi]
    · simp [BitVec.getLsbD_append, hi, show ¬a + i < a by omega]

lemma getLsbD_guessSplit_fst (a b : Nat) (hab : a + b = 40) (v : GuessBits) (i : Nat)
    (hi : i < a) : (guessSplit a b hab v).1.getLsbD i = v.getLsbD i := by
  simp [guessSplit, hi]

lemma getLsbD_guessSplit_symm (a b : Nat) (hab : a + b = 40) (x : BitVec a) (y : BitVec b)
    (k : Nat) :
    ((guessSplit a b hab).symm (x, y)).getLsbD k =
      if k < a then x.getLsbD k else y.getLsbD (k - a) := by
  simp [guessSplit, BitVec.getLsbD_append]

end BitVecEquivs

section SplitPlanSpec

structure SplitPlan where
  decodedWidth : Nat
  rawWidth : Nat
  width_sum : decodedWidth + rawWidth = 40
  tailRadices : List Nat
  steps : List ShearStep
  perm : Fin 40 ≃ Fin 40
  decode : LUTCircuit (128 + digitWidth tailRadices) decodedWidth

variable (P : SplitPlan)

section Unranking

abbrev SplitPlan.radices : List Nat := 2 ^ P.rawWidth :: P.tailRadices

abbrev SplitPlan.N : Nat := P.radices.prod

def SplitPlan.equiv (out : TwoOutputs) :
    GuessBits ≃ BitVec P.decodedWidth × BitVec P.rawWidth :=
  (applyShears P.steps out).trans ((bvPermEquiv P.perm).trans
    (guessSplit P.decodedWidth P.rawWidth P.width_sum))

lemma SplitPlan.getLsbD_equiv_fst (out : TwoOutputs) (w : GuessBits) (j : Nat)
    (hj : j < P.decodedWidth) :
    (P.equiv out w).1.getLsbD j =
      (applyShears P.steps out w).getLsbD
        (P.perm ⟨j, by have := P.width_sum; omega⟩).val := by
  simp only [SplitPlan.equiv, Equiv.trans_apply]
  rw [getLsbD_guessSplit_fst _ _ _ _ j hj, getLsbD_bvPermEquiv]

def SplitPlan.decodeFn (out : TwoOutputs) (q : Fin P.tailRadices.prod) :
    BitVec P.decodedWidth :=
  BitVec.ofFnLE (P.decode.eval affineLUTInterp (inputWires P.tailRadices out q))

lemma SplitPlan.getLsbD_decodeFn (out : TwoOutputs) (q : Fin P.tailRadices.prod) (i : Nat)
    (hi : i < P.decodedWidth) :
    (P.decodeFn out q).getLsbD i =
      P.decode.eval affineLUTInterp (inputWires P.tailRadices out q) ⟨i, hi⟩ := by
  simp [SplitPlan.decodeFn, hi, BitVec.getElem_ofFnLE]

def SplitPlan.unrank (out : TwoOutputs) (g : Fin P.N) : GuessBits :=
  (P.equiv out).symm (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))

def SplitPlan.cost : Nat :=
  P.decode.program.cost affineLUTCost + (applyShearsInvCircuit P.steps).program.cost affineLUTCost

lemma SplitPlan.unrank_surj (out : TwoOutputs) (w : GuessBits) (q : Fin P.tailRadices.prod)
    (hq : P.decodeFn out q = (P.equiv out w).1) : ∃ g : Fin P.N, P.unrank out g = w := by
  let g : Fin (2 ^ P.rawWidth * P.tailRadices.prod) :=
    finProdFinEquiv ((P.equiv out w).2.toFin, q)
  have hdiv : Fin.divNat g = (P.equiv out w).2.toFin :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((P.equiv out w).2.toFin, q))
  have hmod : Fin.modNat g = q :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((P.equiv out w).2.toFin, q))
  refine ⟨g, ?_⟩
  change (P.equiv out).symm (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g)) = w
  rw [hmod, hdiv, hq, BitVec.ofFin_toFin, Prod.mk.eta, Equiv.symm_apply_apply]

def SplitPlan.toVerified (valid : TwoOutputs → GuessBits → Prop)
    (witness_valid : ∀ s, valid (From2NextLongs s) (tetraWitness s))
    (decode_surj : ∀ out w, valid out w → ∃ q, P.decodeFn out q = (P.equiv out w).1) :
    VerifiedUnrankerXoro tetraWitness P.N where
  valid := valid
  unrank := P.unrank
  witness_valid := witness_valid
  unrank_surj out w hw :=
    let ⟨q, hq⟩ := decode_surj out w hw
    P.unrank_surj out w q hq

end Unranking

section Wiring

def SplitPlan.wiredDecode (tailRadices : List Nat) {a : Nat}
    (h : a = digitWidth tailRadices) :
    LUTCircuit (128 + digitWidth tailRadices) a :=
  Cslib.Circuits.Circuit.wiring _ fun j => Fin.natAdd 128 (j.cast h)

lemma SplitPlan.exists_decodeFn_wired (h : P.decodedWidth = digitWidth P.tailRadices)
    (hdec : P.decode = SplitPlan.wiredDecode P.tailRadices h)
    (out : TwoOutputs) (u : BitVec P.decodedWidth)
    (hu : DigitsFit P.tailRadices fun l => u.getLsbD l) :
    ∃ q, P.decodeFn out q = u := by
  obtain ⟨q, hdigits⟩ := exists_digitBits_eq P.tailRadices (fun l => u.getLsbD l) hu
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  simp only [SplitPlan.decodeFn, hdec, SplitPlan.wiredDecode, BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte,
    Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_natAdd, hdigits]
  rfl

def SplitPlan.decodeInputMap :
    Fin (128 + digitWidth P.tailRadices) → Fin (128 + digitWidth P.radices) :=
  Fin.addCases (Fin.castAdd _)
    fun l => Fin.natAdd 128 (Fin.natAdd (Nat.clog 2 (2 ^ P.rawWidth)) l)

lemma SplitPlan.inputWires_comp_decodeInputMap (out : TwoOutputs) (g : Fin P.N) :
    inputWires P.radices out g ∘ P.decodeInputMap =
      inputWires P.tailRadices out (Fin.modNat g) := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · simp [SplitPlan.decodeInputMap, inputWires]
  · simp only [Function.comp_apply, SplitPlan.decodeInputMap, Fin.addCases_right, inputWires_natAdd]
    exact (inputWires_natAdd P.radices out g _).trans (digitBits_cons_natAdd _ _ g j)

lemma SplitPlan.clog_two_pow : Nat.clog 2 (2 ^ P.rawWidth) = P.rawWidth :=
  Nat.clog_pow 2 P.rawWidth (by decide)

lemma SplitPlan.digitWidth_radices :
    digitWidth P.radices = P.rawWidth + digitWidth P.tailRadices := by
  simp only [digitWidth, SplitPlan.clog_two_pow]

def SplitPlan.splitBitSource (k : Fin 40) : Fin ((128 + digitWidth P.radices) + P.decodedWidth) :=
  if hk : k.val < P.decodedWidth then ⟨128 + digitWidth P.radices + k, by omega⟩
  else ⟨128 + (k - P.decodedWidth), by
    have hwidth := P.digitWidth_radices
    have hab := P.width_sum
    omega⟩

def SplitPlan.stateWireSource (x : Fin 168) : Fin ((128 + digitWidth P.radices) + P.decodedWidth) :=
  if hx : x.val < 128 then ⟨x.val, by omega⟩
  else P.splitBitSource (P.perm.symm ⟨x.val - 128, by omega⟩)

def SplitPlan.stateWiresCircuit : LUTCircuit (128 + digitWidth P.radices) 168 :=
  (Cslib.Circuits.Circuit.wiring _ P.stateWireSource).comp
    ((Cslib.Circuits.Circuit.wiring _ id).append (P.decode.mapInputs P.decodeInputMap))

lemma SplitPlan.splitBitSource_getLsbD (out : TwoOutputs) (g : Fin P.N) (k : Fin 40) :
    Fin.append (inputWires P.radices out g)
        (P.decode.eval affineLUTInterp (inputWires P.tailRadices out (Fin.modNat g)))
        (P.splitBitSource k) =
      ((guessSplit P.decodedWidth P.rawWidth P.width_sum).symm
        (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))).getLsbD k := by
  have hwidth := P.digitWidth_radices
  have hab := P.width_sum
  rw [getLsbD_guessSplit_symm, SplitPlan.splitBitSource]
  by_cases hka : k.val < P.decodedWidth
  · simp only [hka, ↓reduceDIte, ↓reduceIte]
    rw [append_val_ge _ _ _ _ (by omega)]
    simp only [SplitPlan.decodeFn, BitVec.getLsbD_ofFnLE, hka, ↓reduceDIte, Nat.add_sub_cancel_left]
  · have hhead : k.val - P.decodedWidth < Nat.clog 2 (2 ^ P.rawWidth) := by
      rw [P.clog_two_pow]
      omega
    simp only [hka, ↓reduceDIte, ↓reduceIte]
    rw [append_val_lt _ _ _ _ (by omega)]
    unfold inputWires
    rw [append_val_ge _ _ _ _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    refine (digitBits_cons_castAdd (2 ^ P.rawWidth) P.tailRadices g
      ⟨k.val - P.decodedWidth, hhead⟩).trans ?_
    simp only [BitVec.getLsbD_ofFin]
    rfl

lemma SplitPlan.eval_stateWiresCircuit (out : TwoOutputs) (g : Fin P.N) :
    P.stateWiresCircuit.eval affineLUTInterp (inputWires P.radices out g) =
      stateWires out ((bvPermEquiv P.perm).symm
        ((guessSplit P.decodedWidth P.rawWidth P.width_sum).symm
          (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g)))) := by
  simp only [SplitPlan.stateWiresCircuit, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_wiring,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs, Function.comp_id,
    SplitPlan.inputWires_comp_decodeInputMap]
  funext x
  simp only [Function.comp_apply, SplitPlan.stateWireSource]
  by_cases hx : x.val < 128
  · simp only [hx, ↓reduceDIte]
    rw [append_val_lt _ _ _ _ (by omega)]
    have hx' : x = obsWire ⟨x.val, hx⟩ := Fin.ext rfl
    conv_rhs => rw [hx', stateWires_obs]
    exact append_val_lt _ _ _ _ hx
  · simp only [hx, ↓reduceDIte]
    have hx' : x = guessWire ⟨x.val - 128, by omega⟩ := Fin.ext (by simp; omega)
    conv_rhs => rw [hx', stateWires_guess, getLsbD_bvPermEquiv_symm _ _ _ (by omega)]
    exact P.splitBitSource_getLsbD out g _

lemma SplitPlan.cost_stateWiresCircuit : P.stateWiresCircuit.program.cost affineLUTCost =
    P.decode.program.cost affineLUTCost := by
  simp only [SplitPlan.stateWiresCircuit, Cslib.Circuits.Circuit.cost_comp,
    Cslib.Circuits.Circuit.cost_append,
    Cslib.Circuits.Circuit.mapInputs_program, Cslib.Circuits.Program.cost_mapInputs,
    Cslib.Circuits.Circuit.cost_wiring, Nat.zero_add, Nat.add_zero]

end Wiring

theorem SplitPlan.concreteUFast : ConcreteUFastXoro P.cost P.N 40 P.unrank := by
  let invShears : LUTCircuit (128 + digitWidth P.radices) 168 :=
    (applyShearsInvCircuit P.steps).comp P.stateWiresCircuit
  let extractGuesses : LUTCircuit 168 40 := Cslib.Circuits.Circuit.wiring _ guessWire
  refine concreteUFast_of_lut P.radices rfl (extractGuesses.comp invShears) ?_ fun out g => ?_
  · simp only [extractGuesses, invShears,
      Cslib.Circuits.Circuit.cost_comp, SplitPlan.cost_stateWiresCircuit]
    simp [SplitPlan.cost]
  · simp only [extractGuesses, invShears,
      Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
      SplitPlan.eval_stateWiresCircuit, eval_applyShearsInvCircuit]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte, Function.comp_apply, stateWires_guess]
    rfl

end SplitPlanSpec

section Tri3

def tri3Shears : List ShearStep :=
  [ shearPivot 23 tri0a
  , shearPivot 25 tri1a
  , shearPivot 29 tri1b
  , shearPivot 39 tri2a
  , shearPivot 12 tri2b ]

abbrev tri3Plan : SplitPlan where
  decodedWidth := 6
  rawWidth := 34
  width_sum := rfl
  tailRadices := [3, 3, 3]
  steps := tri3Shears
  perm := permOfList (completePerm 40 [23, 19, 25, 29, 39, 12])
  decode := SplitPlan.wiredDecode [3, 3, 3] (by decide)

def tri3Valid (u : BitVec 6) : Bool :=
  inTriangle (u.getLsbD 0) (u.getLsbD 1) &&
    inTriangle (u.getLsbD 2) (u.getLsbD 3) &&
    inTriangle (u.getLsbD 4) (u.getLsbD 5)

lemma tri3Valid_digitsFit (u : BitVec 6) (hu : tri3Valid u = true) :
    DigitsFit [3, 3, 3] fun l => u.getLsbD l := by
  simp only [tri3Valid, Bool.and_eq_true] at hu
  exact ⟨digitFit_three _ hu.1.1, digitFit_three _ hu.1.2, digitFit_three _ hu.2, trivial⟩

lemma satisfiesPolytope_iff_tri3Valid (out : TwoOutputs) (w : GuessBits) :
    satisfiesPolytope tetraConstraints out w = true ↔
      tri3Valid (tri3Plan.equiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [tri3Valid, inTriangle, Bool.and_eq_true, Bool.not_eq_true',
    and_assoc,
    SplitPlan.getLsbD_equiv_fst (P := tri3Plan) out w]
  rw [target_eval_eq_eval_applyShears tri3Shears (guessBit 23) tri0a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 19) tri0b,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 25) tri1a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 29) tri1b,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 39) tri2a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 12) tri2b]
  simp only [eval_guessBit]
  rfl

lemma tetraVolume_eq (out : TwoOutputs) :
    (Finset.univ.filter fun w : GuessBits => satisfiesPolytope tetraConstraints out w = true).card =
      27 * 2 ^ 34 := by
  calc
    _ = ((Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ 34)))).card :=
      Finset.card_equiv
        ((tri3Plan.equiv out).trans
          ((Equiv.refl _).prodCongr
            ⟨BitVec.toFin, BitVec.ofFin, fun _ => by simp, fun _ => by simp⟩))
        (by simp [satisfiesPolytope_iff_tri3Valid])
    _ = (Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true).card * 2 ^ 34 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = 27 * 2 ^ 34 := by
      rw [show (Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true).card = 27 by decide]

def tri3Unranker : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34) :=
  tri3Plan.toVerified (fun out w => satisfiesPolytope tetraConstraints out w = true)
    tetraRelaxationSoundness fun out w hw =>
      tri3Plan.exists_decodeFn_wired (by decide) rfl out _
        (tri3Valid_digitsFit _ ((satisfiesPolytope_iff_tri3Valid out w).mp hw))

set_option maxRecDepth 100000 in
lemma tri3Plan_cost : tri3Plan.cost = 5 := by decide

lemma tri3Unranker_fast : ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 tri3Unranker.unrank :=
  ConcreteUFast.mono (by rw [tri3Plan_cost]; decide) tri3Plan.concreteUFast

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      (∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, 27 * 2 ^ 34,
    by decide, by decide, tetraRelaxationSoundness, fun out => (tetraVolume_eq out).le⟩

public theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerXoro) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnrankerXoro (hk ▸ makeXoroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  ⟨ConcreteUFastXoro 16, 27 * 2 ^ 34, by decide, by decide,
    40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tri3Unranker,
    tetraRelaxationSoundness, fun out => (tetraVolume_eq out).le, fun _ _ => Iff.rfl,
    tri3Unranker_fast⟩

public theorem exists_unranker_tri3 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34),
      ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 U.unrank :=
  ⟨tri3Unranker, tri3Unranker_fast⟩

end Tri3

section Coupled14

def coupledTriGate : AffineBit 40 := obsBit 0
def coupledTriCond : AffineBit 40 := mkBit 0x0010000002#40
def coupledTriBase : AffineBit 40 := mkBit 0x1000000027#40 0x00000000000200000000000000000002#128
def coupledTriParity : AffineBit 40 := mkBit 0x0010000004#40 0x00000000000300000000000000000000#128

def coupledCertA : TripleCert :=
  { rel1 := .carry3 268 12 76 267, rel2 := .carry3 413 332 29 412
    a1 := mkBit 0x0000040000#40
    a2 := mkBit 0x00001c0100#40 0x00000000400000000000000000000000#128
    a3 := mkBit 0x0000840000#40 0x00000000200000000000000000000000#128
    mask1 := 0b000011#6, mask2 := 0b001100#6, mask3 := 0b110100#6 }

def coupledCertB : TripleCert :=
  { rel1 := .carry3 285 29 93 284, rel2 := .carry3 430 349 46 429
    a1 := mkBit 0x000000a001#40
    a2 := mkBit 0x008820a081#40 0x00008000000000000000000000000000#128
    a3 := mkBit 0x000400a001#40 0x00004000000000000000000000000000#128
    mask1 := 0b000011#6, mask2 := 0b001100#6, mask3 := 0b110100#6 }

def coupledTriRelA : CarryRel 768 := .carry3 400 383 16 399
def coupledTriRelB : CarryRel 768 := .carry2 640 623 128

def SatisfiesCoupled14 (out : TwoOutputs) (w : GuessBits) : Prop :=
  satisfiesPolytope tetraConstraints out w = true ∧
  inTriangle (coupledTriBase.eval out w ^^ (coupledTriGate.eval out w && coupledTriCond.eval out w))
    (!(coupledTriParity.eval out w)) = true ∧
  coupledCertA.holds out w ∧ coupledCertB.holds out w

def checkCoupled14 (gs : List (Fin 768)) : Bool :=
  hasCarry xoroshiroSystem.carries coupledTriRelA &&
  hasCarry xoroshiroSystem.carries coupledTriRelB &&
  (affineToRowVec gs coupledTriGate == tetPairCombine 0b011000#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriCond == tetPairCombine 0b110000#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriBase == tetPairCombine 0b010010#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriParity == tetPairCombine 0b000111#6 coupledTriRelA coupledTriRelB) &&
  coupledCertA.check gs && coupledCertB.check gs

lemma coupledTri_law (u v : TetPoint) (hu : inTetrahedron u.u0 u.u1 u.u2 = true)
    (hv : inTetrahedron v.u0 v.u1 v.u2 = true) :
    ((tetPairDot 0b010010#6 u v ^^ (tetPairDot 0b011000#6 u v && tetPairDot 0b110000#6 u v)) &&
     !(tetPairDot 0b000111#6 u v)) = false := by
  obtain ⟨u0, u1, u2⟩ := u
  obtain ⟨v0, v1, v2⟩ := v
  revert u0 u1 u2 v0 v1 v2
  decide

lemma coupled14_sound : ∀ s : SeedPair, SatisfiesCoupled14 (From2NextLongs s) (tetraWitness s) := by
  have hchk : checkCoupled14 tetraCirc.guesses = true :=
    tetraCirc_guesses.symm ▸ (by native_decide : checkCoupled14 tetraGuesses = true)
  simp only [checkCoupled14, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨hrelA, hrelB, heGate, heCond, heBase, heParity, hcA, hcB⟩
  intro s
  refine ⟨tetraRelaxationSoundness s, ?_, coupledCertA.sound hcA s, coupledCertB.sound hcB s⟩
  simp only [inTriangle, Bool.not_eq_true', tetraWitness_eval s coupledTriGate,
    tetraWitness_eval s coupledTriCond, tetraWitness_eval s coupledTriBase,
    tetraWitness_eval s coupledTriParity, heGate, heCond, heBase, heParity, gf2Dot_tetPairCombine]
  exact coupledTri_law _ _
    (carryDots_inTet s coupledTriRelA (hasCarry_eq_true.mp hrelA))
    (carryDots_inTet s coupledTriRelB (hasCarry_eq_true.mp hrelB))

def coupledShears : List ShearStep :=
  [ shearPivot 31 coupledCertB.a2
  , shearPivot 26 coupledCertB.a3
  , shearPivot 13 coupledCertB.a1
  , { shearPivot 36 coupledTriBase with
      condObs := some 0, condMask := coupledTriCond.guessMask, hcond := by decide }
  , shearPivot 28 (AffineBit.not coupledTriParity)
  , shearPivot 8 coupledCertA.a2
  , shearPivot 29 tri1b
  , shearPivot 25 tri1a
  , shearPivot 24 tri0a
  , shearPivot 23 coupledCertA.a3
  , shearPivot 39 tri2a
  , shearPivot 12 tri2b ]

def coupledShearsAt (b : Bool) : List ShearStep := coupledShears.map (·.specialize b)

lemma applyShears_coupledShears_eq (out : TwoOutputs) :
    applyShears coupledShears out =
      applyShears (coupledShearsAt (coupledTriGate.eval out 0)) out := by
  refine applyShears_specialize _ _ _ fun s hs => ?_
  simp only [coupledShears, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr rfl
    | exact .inl (by simp [ShearStep.condBit, coupledTriGate, eval_obsBit])

lemma applyShears_coupledShears_lin (a target : AffineBit 40)
    (h : ∀ b : Bool, pullbackShears (coupledShearsAt b) a = target := by
      rintro (_ | _) <;> exact AffineBit.eq_of_fields)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears coupledShears out w) := by
  rw [applyShears_coupledShears_eq,
    eval_applyShears (coupledShearsAt _) (condMask_eq_zero_of_map_specialize coupledShears _), h]

lemma applyShears_coupledShears_bit36 (out : TwoOutputs) (w : GuessBits) :
    (applyShears coupledShears out w).getLsbD 36 =
      (coupledTriBase.eval out w ^^ (coupledTriGate.eval out w && coupledTriCond.eval out w)) := by
  calc (applyShears coupledShears out w).getLsbD 36
      = (guessBit 36).eval out (applyShears coupledShears out w) := (eval_guessBit 36 out _).symm
    _ = _ := by
      rw [applyShears_coupledShears_eq,
        eval_applyShears (coupledShearsAt _) (condMask_eq_zero_of_map_specialize coupledShears _)]
      simp only [coupledTriGate, eval_obsBit, Fin.val_zero]
      cases (packOut2 out).getLsbD 0 <;>
        simp [AffineBit.eval_xor,
          show pullbackShears (coupledShearsAt false) (guessBit 36) = coupledTriBase from
            AffineBit.eq_of_fields,
          show pullbackShears (coupledShearsAt true) (guessBit 36) =
            coupledTriBase ^^^ coupledTriCond from AffineBit.eq_of_fields]

lemma pullbackShears_coupledShears_eval (a : AffineBit 40)
    (h : pullbackShears (coupledShearsAt true) a = pullbackShears (coupledShearsAt false) a)
    (out : TwoOutputs) (w : GuessBits) :
    (pullbackShears (coupledShearsAt false) a).eval out w =
      a.eval out (applyShears coupledShears out w) :=
  applyShears_coupledShears_lin a (pullbackShears (coupledShearsAt false) a)
    (fun | false => rfl | true => h) out w

abbrev coupled14Plan : SplitPlan where
  decodedWidth := 14
  rawWidth := 26
  width_sum := rfl
  tailRadices := [3, 3, 3, 3, 7, 7]
  steps := coupledShears
  perm := permOfList (completePerm 40 [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26])
  decode := SplitPlan.wiredDecode [3, 3, 3, 3, 7, 7] (by decide)

def coupled14Valid (u : BitVec 14) : Bool :=
  inTriangle (u.getLsbD 0) (u.getLsbD 1) && inTriangle (u.getLsbD 2) (u.getLsbD 3) &&
  inTriangle (u.getLsbD 4) (u.getLsbD 5) && inTriangle (u.getLsbD 6) (u.getLsbD 7) &&
  !(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10) && !(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13)

lemma coupled14Valid_digitsFit (u : BitVec 14) (hu : coupled14Valid u = true) :
    DigitsFit [3, 3, 3, 3, 7, 7] fun l => u.getLsbD l := by
  simp only [coupled14Valid, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hu
  exact ⟨digitFit_three _ h0, digitFit_three _ h1, digitFit_three _ h2, digitFit_three _ h3,
    digitFit_seven _ h4, digitFit_seven _ h5, trivial⟩

lemma satisfiesCoupled14_iff (out : TwoOutputs) (w : GuessBits) :
    SatisfiesCoupled14 out w ↔ coupled14Valid (coupled14Plan.equiv out w).1 = true := by
  rw [SatisfiesCoupled14, satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [coupled14Valid, TripleCert.holds, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc,
    SplitPlan.getLsbD_equiv_fst (P := coupled14Plan) out w]
  rw [applyShears_coupledShears_lin (guessBit 24) tri0a,
    applyShears_coupledShears_lin (guessBit 19) tri0b,
    applyShears_coupledShears_lin (guessBit 25) tri1a,
    applyShears_coupledShears_lin (guessBit 29) tri1b,
    applyShears_coupledShears_lin (guessBit 39) tri2a,
    applyShears_coupledShears_lin (guessBit 12) tri2b]
  rw [← applyShears_coupledShears_bit36, ← AffineBit.eval_not coupledTriParity,
    applyShears_coupledShears_lin (guessBit 28) (AffineBit.not coupledTriParity)]
  rw [applyShears_coupledShears_lin (guessBit 18) coupledCertA.a1,
    applyShears_coupledShears_lin (guessBit 8) coupledCertA.a2,
    applyShears_coupledShears_lin (guessBit 23) coupledCertA.a3,
    applyShears_coupledShears_lin (guessBit 13) coupledCertB.a1,
    applyShears_coupledShears_lin (guessBit 31) coupledCertB.a2,
    applyShears_coupledShears_lin (guessBit 26) coupledCertB.a3]
  simp only [eval_guessBit, coupledCertA, coupledCertB, Bool.xor_false]
  rfl

set_option maxRecDepth 100000 in
lemma coupled14Plan_cost : coupled14Plan.cost = 38 := by decide

public theorem exists_unranker_coupled14 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (3969 * 2 ^ 26),
      ConcreteUFastXoro 38 (3969 * 2 ^ 26) 40 U.unrank :=
  ⟨coupled14Plan.toVerified SatisfiesCoupled14 coupled14_sound fun out w hw =>
      coupled14Plan.exists_decodeFn_wired (by decide) rfl out _
        (coupled14Valid_digitsFit _ ((satisfiesCoupled14_iff out w).mp hw)),
    coupled14Plan_cost ▸ coupled14Plan.concreteUFast⟩

end Coupled14

section Coupled18

def coupled18Certs : List TripleCert :=
  let rel3b : CarryRel 768 := .carry3 413 332 29 412
  let rel5a : CarryRel 768 := .carry3 285 29 93 284
  let rel142 : CarryRel 768 := .carry3 526 142 206 525
  let rel206 : CarryRel 768 := .carry3 654 637 142 653
  let pb := pullbackShears (coupledShearsAt false)
  let pb13 := pb (guessBit 13)
  let pb15_33 := pb (guessBit 15 ^^^ guessBit 33)
  let tail110 := guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110
  let head29 := guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26
  [ { rel1 := rel5a, rel2 := rel3b
      a1 := pb13
      a2 := pb (guessBit 8 ^^^ guessBit 23 ^^^ tail110)
      a3 := pb tail110
      mask1 := 0b000011#6, mask2 := 0b010001#6, mask3 := 0b101001#6, neg1 := true }
  , { rel1 := rel5a, rel2 := rel142
      a1 := pb15_33
      a2 := pb13
      a3 := pb (head29 ^^^ guessBit 33 ^^^ obsBit 110)
      mask1 := 0b010000#6, mask2 := 0b000011#6, mask3 := 0b001001#6, neg2 := true }
  , { rel1 := rel5a, rel2 := rel206
      a1 := pb13
      a2 := pb (head29 ^^^ guessBit 37 ^^^ obsBit 110)
      a3 := pb (head29 ^^^ obsBit 14 ^^^ obsBit 110)
      mask1 := 0b000011#6, mask2 := 0b010001#6, mask3 := 0b101001#6, neg1 := true }
  , { rel1 := rel3b, rel2 := rel142
      a1 := pb15_33
      a2 := pb (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 33 ^^^ obsBit 93)
      a3 := pb (guessBit 29 ^^^ guessBit 33 ^^^ obsBit 93)
      mask1 := 0b010000#6, mask2 := 0b001010#6, mask3 := 0b001101#6 }
  , { rel1 := rel3b, rel2 := rel206
      a1 := pb (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 37 ^^^ obsBit 93)
      a2 := pb (guessBit 37 ^^^ obsBit 14)
      a3 := pb (guessBit 29 ^^^ guessBit 37 ^^^ obsBit 93)
      mask1 := 0b010010#6, mask2 := 0b111000#6, mask3 := 0b010101#6, neg2 := true }
  , { rel1 := rel142, rel2 := rel206
      a1 := pb15_33
      a2 := pb (guessBit 33 ^^^ guessBit 37)
      a3 := pb (guessBit 33 ^^^ obsBit 14)
      mask1 := 0b000010#6, mask2 := 0b010001#6, mask3 := 0b101001#6 }
  , { rel1 := rel142, rel2 := .carry3 671 590 159 670
      a1 := pb15_33
      a2 := pb (guessBit 38 ^^^ obsBit 31)
      a3 := pb (guessBit 15 ^^^ guessBit 38)
      mask1 := 0b000010#6, mask2 := 0b111000#6, mask3 := 0b001101#6, neg2 := true } ]

def SatisfiesCoupled18 (out : TwoOutputs) (w : GuessBits) : Prop :=
  SatisfiesCoupled14 out w ∧ ∀ c ∈ coupled18Certs, c.holds out w

lemma coupled18_sound :
    ∀ s : SeedPair, SatisfiesCoupled18 (From2NextLongs s) (tetraWitness s) :=
  have hvalid : coupled18Certs.all (·.check tetraCirc.guesses) = true :=
    tetraCirc_guesses.symm ▸ (by native_decide : coupled18Certs.all (·.check tetraGuesses) = true)
  fun s => ⟨coupled14_sound s, fun c hc => c.sound (List.all_eq_true.mp hvalid c hc) s⟩

def obs4Idx : List (Fin 128) := [93, 110, 14, 31]

def obs4Wire (i : Fin 4) : Fin 128 := obs4Idx.getD i.val 0

def obs4 (out : TwoOutputs) : BitVec 4 :=
  BitVec.ofBoolListLE (obs4Idx.map fun i => (packOut2 out).getLsbD i.val)

def lut12Valid (obs : BitVec 4) (u : BitVec 12) : Bool :=
  let v25 := u.getLsbD 0
  let v29 := u.getLsbD 1
  let v18 := u.getLsbD 2
  let v8 := u.getLsbD 3
  let v23 := u.getLsbD 4
  let v13 := u.getLsbD 5
  let v31 := u.getLsbD 6
  let v26 := u.getLsbD 7
  let v15 := u.getLsbD 8
  let v33 := u.getLsbD 9
  let v37 := u.getLsbD 10
  let v38 := u.getLsbD 11
  let o93 := obs.getLsbD 0
  let o110 := obs.getLsbD 1
  let o14 := obs.getLsbD 2
  let o31 := obs.getLsbD 3
  inTriangle v25 v29 &&
    !(v18 && v8 && v23) &&
    !(v13 && v31 && v26) &&
    !(!v13 && (v8 ^^ v23 ^^ v13 ^^ v26 ^^ o93 ^^ o110) && (v13 ^^ v26 ^^ o93 ^^ o110)) &&
    !((v15 ^^ v33) && !v13 && (v29 ^^ v13 ^^ v26 ^^ v33 ^^ o110)) &&
    !(!v13 && (v29 ^^ v13 ^^ v26 ^^ v37 ^^ o110) && (v29 ^^ v13 ^^ v26 ^^ o14 ^^ o110)) &&
    !((v15 ^^ v33) && (v29 ^^ v8 ^^ v23 ^^ v33 ^^ o93) && (v29 ^^ v33 ^^ o93)) &&
    !((v29 ^^ v8 ^^ v23 ^^ v37 ^^ o93) && !(v37 ^^ o14) && (v29 ^^ v37 ^^ o93)) &&
    !((v15 ^^ v33) && (v33 ^^ v37) && (v33 ^^ o14)) &&
    !((v15 ^^ v33) && !(v38 ^^ o31) && (v15 ^^ v38))

def lut12Lists : List (List (BitVec 12)) :=
  (List.range 16).map fun o => filterList (lut12Valid (BitVec.ofNat 4 o))

lemma lut12Lists_getD (o : BitVec 4) (d : Nat) :
    (lut12Lists.getD o.toNat []).getD d 0 = filterUnrank (lut12Valid o) d := by
  simp [lut12Lists, filterUnrank, List.getD_eq_getElem?_getD, o.isLt]

def lut12Table (j : Fin 12) : BitVec (2 ^ 15) :=
  BitVec.ofFnLE fun idx => ((lut12Lists.getD (idx.val % 16) []).getD (idx.val / 16) 0).getLsbD j

abbrev coupled18Qs : List Nat := [3, 3, 3, 1311]

lemma coupled18_digitWidth : digitWidth coupled18Qs = 17 := by decide

def sel18 (i : Fin 15) : Fin (128 + digitWidth coupled18Qs) :=
  if h : i.val < 4 then Fin.castAdd _ (obs4Wire ⟨i, h⟩)
  else Fin.natAdd 128 ⟨6 + (i.val - 4), by rw [coupled18_digitWidth]; omega⟩

def decode18 : LUTCircuit (128 + digitWidth coupled18Qs) (6 + 12) :=
  (Cslib.Circuits.Circuit.wiring _ fun j : Fin 6 =>
      Fin.natAdd 128 ⟨j, by rw [coupled18_digitWidth]; omega⟩).append
    (lutLayer 12 (fun _ => sel18) lut12Table)

abbrev coupled18Plan : SplitPlan where
  decodedWidth := 18
  rawWidth := 22
  width_sum := rfl
  tailRadices := coupled18Qs
  steps := coupledShears
  perm := permOfList (completePerm 40
    [24, 19, 39, 12, 36, 28,
     25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38])
  decode := decode18

lemma satisfiesCoupled18_iff (out : TwoOutputs) (w : GuessBits) :
    SatisfiesCoupled18 out w ↔
      tri3Valid ((coupled18Plan.equiv out w).1.extractLsb' 0 6) = true ∧
      lut12Valid (obs4 out) ((coupled18Plan.equiv out w).1.extractLsb' 6 12) = true := by
  rw [SatisfiesCoupled18, satisfiesCoupled14_iff]
  simp (disch := decide) only [coupled14Valid, coupled18Certs, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, TripleCert.holds, tri3Valid, lut12Valid, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', Bool.xor_false, Bool.xor_true, and_assoc, obs4, obs4Idx,
    BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_extractLsb',
    SplitPlan.getLsbD_equiv_fst (P := coupled14Plan) out w,
    SplitPlan.getLsbD_equiv_fst (P := coupled18Plan) out w]
  simp (disch := exact AffineBit.eq_of_fields) only [pullbackShears_coupledShears_eval]
  simp only [AffineBit.eval_xor, eval_guessBit, eval_obsBit, Bool.xor_assoc]
  exact ⟨fun ⟨h01, h23, h45, h67, rest⟩ => ⟨h01, h45, h67, h23, rest⟩,
         fun ⟨h01, h45, h67, h23, rest⟩ => ⟨h01, h23, h45, h67, rest⟩⟩

lemma ofBits_sel18 (out : TwoOutputs) (q : Fin coupled18Qs.prod) (d : Nat) (hd : d < 2 ^ 11)
    (hq : ∀ l : Fin (digitWidth coupled18Qs), 6 ≤ l.val →
      digitBits coupled18Qs q l = d.testBit (l.val - 6)) :
    Nat.ofBits (inputWires coupled18Qs out q ∘ sel18) = (obs4 out).toNat + 16 * d := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_ofBits, show (obs4 out).toNat + 16 * d = 2 ^ 4 * d + (obs4 out).toNat by omega,
    Nat.testBit_two_pow_mul_add _ (obs4 out).isLt]
  by_cases hk4 : k < 4
  · simp only [show k < 15 by omega, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18]
    rw [inputWires_castAdd, BitVec.testBit_toNat]
    change (packOut2 out).getLsbD (obs4Wire ⟨k, hk4⟩).val = (obs4 out).getLsbD k
    simp only [obs4, obs4Wire, obs4Idx, BitVec.getLsbD_ofBoolListLE]
    interval_cases k <;> rfl
  · by_cases hk : k < 15
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18, inputWires_natAdd]
      rw [hq _ (by simp), Nat.add_sub_cancel_left]
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

lemma lut12Valid_length_le (o : BitVec 4) : (filterList (lut12Valid o)).length ≤ 1311 := by
  revert o; native_decide

lemma lut12Table_getLsbD (o : BitVec 4) (d : Nat) (hd : d < 2 ^ 11) (j : Fin 12) :
    (lut12Table j).getLsbD (o.toNat + 16 * d) = (filterUnrank (lut12Valid o) d).getLsbD j := by
  have := o.isLt
  simp only [lut12Table, BitVec.getLsbD_ofFnLE, show o.toNat + 16 * d < 2 ^ 15 by omega, ↓reduceDIte]
  rw [show (o.toNat + 16 * d) % 16 = o.toNat by omega,
    show (o.toNat + 16 * d) / 16 = d by omega, lut12Lists_getD]

lemma decode18_surj (out : TwoOutputs) (u : BitVec 18)
    (h6 : tri3Valid (u.extractLsb' 0 6) = true)
    (h12 : lut12Valid (obs4 out) (u.extractLsb' 6 12) = true) :
    ∃ q, coupled18Plan.decodeFn out q = u := by
  obtain ⟨d, hd, hdu⟩ := filterUnrank_surj _ (lut12Valid_length_le (obs4 out)) _ h12
  let t : Fin (digitWidth coupled18Qs) → Bool := fun l =>
    if l.val < 6 then (u.extractLsb' 0 6).getLsbD l else d.testBit (l.val - 6)
  simp only [tri3Valid, Bool.and_eq_true] at h6
  have ht : DigitsFit coupled18Qs t :=
    ⟨digitFit_three _ h6.1.1, digitFit_three _ h6.1.2, digitFit_three _ h6.2,
      (toNat_ofFnLE_eq _
        (fun i => by
          simp [t, Fin.natAdd, Fin.castAdd, show Nat.clog 2 3 = 2 by decide, ← Nat.add_assoc])
        (by rw [show Nat.clog 2 1311 = 11 by decide]; omega)).trans_lt hd, trivial⟩
  obtain ⟨q, hq⟩ := exists_digitBits_eq coupled18Qs t ht
  have hidx := ofBits_sel18 out q d (by omega) fun l hl => by
    rw [hq]; simp [t, show ¬l.val < 6 by omega]
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  have hi18 : i < 18 := hi
  refine (SplitPlan.getLsbD_decodeFn _ _ _ _ hi).trans ?_
  simp only [coupled18Plan, decode18, Cslib.Circuits.Circuit.eval_append,
    Cslib.Circuits.Circuit.eval_wiring]
  by_cases hi6 : i < 6
  · refine (append_val_lt _ _ i (by omega) hi6).trans ?_
    simp only [Function.comp_apply, inputWires_natAdd, hq, t, hi6, ↓reduceIte,
      BitVec.getLsbD_extractLsb']
    simp
  · refine (append_val_ge _ _ i (by omega) (by omega)).trans ?_
    rw [eval_lutLayer, hidx, lut12Table_getLsbD _ _ (by omega), hdu, BitVec.getLsbD_extractLsb']
    simp [show i - 6 < 12 by omega, show 6 + (i - 6) = i by omega]

lemma coupled18Plan_cost : coupled18Plan.cost = 142855 := by native_decide

public theorem exists_unranker_coupled18 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 1311 * 2 ^ 22),
      ConcreteUFastXoro 142855 (27 * 1311 * 2 ^ 22) 40 U.unrank :=
  ⟨coupled18Plan.toVerified SatisfiesCoupled18 coupled18_sound fun out w hw =>
      have ⟨hu6, hu12⟩ := (satisfiesCoupled18_iff out w).mp hw
      decode18_surj out _ hu6 hu12,
    coupled18Plan_cost ▸ coupled18Plan.concreteUFast⟩

end Coupled18
