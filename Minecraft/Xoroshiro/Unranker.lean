module

public import Minecraft.Xoroshiro.Tetrahedron
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

public abbrev GuessBits := BitVec 40

public abbrev tetraWitness :=
  (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness

/-! ## `gf2InnerProduct` & `AffineBit` Algebra -/

attribute [simp] gf2Dot_zero

lemma gf2Dot_comm {n : Nat} (a b : BitVec n) : gf2InnerProduct a b = gf2InnerProduct b a := by
  suffices h : ∀ k, gf2DotAux k a b = gf2DotAux k b a from h n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih, Bool.and_comm]

lemma gf2Dot_xor_right {n : Nat} (m a b : BitVec n) :
    gf2InnerProduct m (a ^^^ b) = (gf2InnerProduct m a ^^ gf2InnerProduct m b) := by
  rw [gf2Dot_comm, gf2Dot_xor, gf2Dot_comm a, gf2Dot_comm b]

lemma gf2Dot_unit_right {n : Nat} (m : BitVec n) (i : Nat) (hi : i < n) :
    gf2InnerProduct m (1#n <<< i) = m.getLsbD i := by
  rw [gf2Dot_comm, gf2Dot_unit _ i hi]

@[expose] public def mkBit (guessMask : GuessBits) (obsMask : BitVec 128 := 0#128) : AffineBit 40 :=
  { obsMask, guessMask, const := false }

@[expose] public def AffineBit.xor (a b : AffineBit 40) : AffineBit 40 :=
  { obsMask := a.obsMask ^^^ b.obsMask
    guessMask := a.guessMask ^^^ b.guessMask
    const := a.const ^^ b.const }

public instance : XorOp (AffineBit 40) := ⟨AffineBit.xor⟩

public lemma AffineBit.eq_of_fields {a b : AffineBit 40}
    (ho : a.obsMask = b.obsMask := by decide)
    (hg : a.guessMask = b.guessMask := by decide)
    (hc : a.const = b.const := by decide) : a = b := by
  cases a; cases b; simp_all

@[simp]
public lemma AffineBit.eval_xor (a b : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    (a ^^^ b).eval out w = (a.eval out w ^^ b.eval out w) := by
  change (a.xor b).eval out w = _
  simp only [AffineBit.eval, AffineBit.xor, gf2Dot_xor]; ac_rfl

@[expose] public def obsBit (i : Fin 128) : AffineBit 40 := mkBit 0#40 (1#128 <<< i.1)
@[expose] public def guessBit (i : Fin 40) : AffineBit 40 := mkBit (1#40 <<< i.1)
@[expose] public def negBit (a : AffineBit 40) : AffineBit 40 := { a with const := !a.const }

@[simp]
public lemma eval_obsBit (i : Fin 128) (out : TwoOutputs) (w : GuessBits) :
    (obsBit i).eval out w = (packOut2 out).getLsbD i.1 := by
  simp [obsBit, mkBit, AffineBit.eval, gf2Dot_unit _ i.1 i.2]

@[simp]
public lemma eval_guessBit (i : Fin 40) (out : TwoOutputs) (w : GuessBits) :
    (guessBit i).eval out w = w.getLsbD i.1 := by
  simp [guessBit, mkBit, AffineBit.eval, gf2Dot_unit _ i.1 i.2]

public lemma eval_negBit (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    (negBit a).eval out w = !(a.eval out w) := by
  cases h : a.const <;> simp [negBit, AffineBit.eval, h]

/-! ## Elementary Shears & Pullback Reflection -/

def shearBitFun (p : Fin 40) (mask : GuessBits) (c : Bool) (w : GuessBits) : GuessBits :=
  if gf2InnerProduct mask w ^^ c then w ^^^ (1#40 <<< p.1) else w

lemma gf2Dot_shearBitFun (p : Fin 40) (mask m : GuessBits) (c : Bool) (w : GuessBits) :
    gf2InnerProduct m (shearBitFun p mask c w) =
      if m.getLsbD p.1 then gf2InnerProduct (m ^^^ mask) w ^^ c else gf2InnerProduct m w := by
  unfold shearBitFun
  cases hb : (gf2InnerProduct mask w ^^ c) <;> cases hm : m.getLsbD p.1 <;>
    simp only [gf2Dot_xor, gf2Dot_xor_right, gf2Dot_unit_right, p.2,
      Bool.xor_assoc, hb, hm, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

lemma shearBitFun_invol (p : Fin 40) (mask : GuessBits) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) (w : GuessBits) :
    shearBitFun p mask c (shearBitFun p mask c w) = w := by
  have hdot : gf2InnerProduct mask (shearBitFun p mask c w) = gf2InnerProduct mask w := by
    rw [gf2Dot_shearBitFun, hzero]; rfl
  rw [shearBitFun, hdot, shearBitFun]
  by_cases hb : (gf2InnerProduct mask w ^^ c) = true <;> simp [hb, BitVec.xor_assoc]

public structure ShearStep where
  p : Fin 40
  mask : GuessBits
  obsMask : BitVec 128 := 0#128
  const : Bool := false
  hzero : mask.getLsbD p.1 = false := by decide

def ShearStep.equiv (st : ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  let c := gf2InnerProduct st.obsMask (packOut2 out) ^^ st.const
  ⟨shearBitFun st.p st.mask c, shearBitFun st.p st.mask c,
    shearBitFun_invol st.p st.mask c st.hzero, shearBitFun_invol st.p st.mask c st.hzero⟩

@[expose] public def ShearStep.pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  if a.guessMask.getLsbD st.p.1 then
    a ^^^ { obsMask := st.obsMask, guessMask := st.mask, const := st.const }
  else a

lemma ShearStep.eval_equiv (st : ShearStep) (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (st.equiv out w) = (st.pullback a).eval out w := by
  unfold ShearStep.pullback
  split_ifs with hp
  · rw [AffineBit.eval_xor]
    simp only [AffineBit.eval, ShearStep.equiv, Equiv.coe_fn_mk,
      gf2Dot_shearBitFun, hp, ↓reduceIte, gf2Dot_xor]
    ac_rfl
  · simp only [AffineBit.eval, ShearStep.equiv, Equiv.coe_fn_mk,
      gf2Dot_shearBitFun, hp, Bool.false_eq_true, ↓reduceIte]

public def applyShears (steps : List ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

@[expose] public def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

public lemma eval_applyShears (steps : List ShearStep) (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, Equiv.trans_apply, ih, s.eval_equiv]

public lemma eval_applyShears_eq (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears, h]

/-! ## BitVec Helpers, Permutations & Splitting -/

def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp]
lemma getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  simp only [bvOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

@[simp]
lemma getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]
  simp [hi]

def bvEquivFun {n : Nat} : BitVec n ≃ (Fin n → Bool) where
  toFun v i := v.getLsbD i.1
  invFun := bvOfFn
  left_inv _ := BitVec.eq_of_getLsbD_eq fun _ hi => by simp [hi]
  right_inv _ := funext fun i => by simp

@[simp]
lemma bvEquivFun_apply {n : Nat} (v : BitVec n) (i : Fin n) : bvEquivFun v i = v.getLsbD i.1 := rfl

@[simp]
lemma getLsbD_bvEquivFun_symm {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvEquivFun.symm f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false :=
  getLsbD_bvOfFn f i

@[simp]
lemma getElem_bvEquivFun_symm {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvEquivFun.symm f)[i] = f ⟨i, hi⟩ :=
  getElem_bvOfFn f i hi

public def bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) : BitVec n ≃ BitVec n :=
  bvEquivFun.trans ((σ.symm.arrowCongr (Equiv.refl Bool)).trans bvEquivFun.symm)

@[simp]
public lemma getLsbD_bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat) (hi : i < n) :
    (bvPermEquiv σ v).getLsbD i = v.getLsbD (σ ⟨i, hi⟩).1 := by
  simp [bvPermEquiv, hi]

@[expose] public def completePerm (n : Nat) (front : List Nat) : List Nat :=
  front ++ (List.range n).filter (· ∉ front)

@[expose] public def permOfList {n : Nat} (xs : List Nat)
    (h : ∀ i : Fin n,
      xs.getD i.1 0 < n ∧ xs.idxOf i.1 < n ∧
      xs.idxOf (xs.getD i.1 0) = i.1 ∧ xs.getD (xs.idxOf i.1) 0 = i.1 := by decide) :
    Fin n ≃ Fin n where
  toFun i := ⟨xs.getD i.1 0, (h i).1⟩
  invFun j := ⟨xs.idxOf j.1, (h j).2.1⟩
  left_inv i := Fin.ext (h i).2.2.1
  right_inv j := Fin.ext (h j).2.2.2

public def bvSplitEquiv (a b : Nat) : BitVec (a + b) ≃ BitVec a × BitVec b :=
  bvEquivFun.trans <| (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (bvEquivFun.symm.prodCongr bvEquivFun.symm)

public lemma bvSplitEquiv_apply (a b : Nat) (z : BitVec (a + b)) :
    bvSplitEquiv a b z = (z.extractLsb' 0 a, z.extractLsb' a b) :=
  Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => by simp [bvSplitEquiv, hi])
    (BitVec.eq_of_getLsbD_eq fun i hi => by simp [bvSplitEquiv, hi])

@[simp]
public lemma getLsbD_bvSplitEquiv_fst (a b : Nat) (z : BitVec (a + b)) (i : Nat) (hi : i < a) :
    (bvSplitEquiv a b z).1.getLsbD i = z.getLsbD i := by
  simp [bvSplitEquiv, hi]

/-! ## Mixed-Radix & Padded Unranking -/

public lemma prodUnrank_surj {α β : Type*} {A B : Nat}
    (f : Nat → α) (g : Nat → β) {a : α} {b : β}
    (ha : ∃ x < A, f x = a) (hb : ∃ y < B, g y = b) :
    ∃ z < A * B, f (z / B) = a ∧ g (z % B) = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have h := finProdFinEquiv.symm_apply_apply ((⟨x, hx⟩, ⟨y, hy⟩) : Fin A × Fin B)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq, Fin.ext_iff] at h
  exact ⟨_, (finProdFinEquiv _).2, congrArg f h.1, congrArg g h.2⟩

@[expose] public def mkSplitUnranker {α : Type*} {b N : Nat} (Q : Nat) (hN : N = Q * 2 ^ b := by rfl)
    (valid : TwoOutputs → GuessBits → Prop)
    (e : TwoOutputs → GuessBits ≃ α × BitVec b)
    (decode : TwoOutputs → Nat → α)
    (witness_valid : ∀ s, valid (From2NextLongs s) (tetraWitness s))
    (decode_surj : ∀ out w, valid out w → ∃ q < Q, decode out q = (e out w).1) :
    VerifiedUnrankerXoro tetraWitness N where
  valid := valid
  unrank out g := (e out).symm (decode out (g.1 / 2 ^ b), BitVec.ofNat b (g.1 % 2 ^ b))
  witness_valid := witness_valid
  unrank_surj out w hw := by
    have hb : ∃ y < 2 ^ b, BitVec.ofNat b y = (e out w).2 :=
      ⟨(e out w).2.toNat, BitVec.isLt _, by simp⟩
    obtain ⟨z, hz, h1, h2⟩ := prodUnrank_surj (decode out) (BitVec.ofNat b)
      (decode_surj out w hw) hb
    exact ⟨⟨z, hN ▸ hz⟩, by rw [h1, h2, Prod.mk.eta, (e out).symm_apply_apply]⟩

/-! ## Data-Driven Coupled Tetrahedron Certificates -/

public lemma tetraCirc_of_guesses (p : List Nat → Bool)
    (h : p [1, 15, 17, 19, 51, 65, 100, 111, 143, 160, 161, 167, 177, 178, 192, 206, 208, 210, 232,
      233, 235, 250, 252, 268, 269, 270, 285, 302, 320, 334, 351, 367, 369, 526, 544, 594, 624,
      654, 671, 689] = true) : p tetraCirc.guesses = true :=
  tetraCirc_guesses ▸ h

public structure TetPoint where
  u0 : Bool
  u1 : Bool
  u2 : Bool

public def carryDots (rel : CarryRel) (x : BitVec xoroshiroSystem.nCols) : TetPoint :=
  let (r0, r1, r2) := carryShiftedRows rel
  ⟨gf2InnerProduct r0 x, gf2InnerProduct r1 x, gf2InnerProduct r2 x⟩

public lemma carryDots_inTet (s : SeedPair) (rel : CarryRel) (hmem : rel ∈ xoroshiroSystem.carries) :
    let u := carryDots rel (xoroshiroModel.basisOf s)
    inTetrahedron u.u0 u.u1 u.u2 = true :=
  carryShiftedRows_inTetrahedron s rel hmem

public lemma tetraWitness_eval (s : SeedPair) (a : AffineBit 40) (hc : a.const = false := by rfl) :
    a.eval (From2NextLongs s) (tetraWitness s) =
      gf2InnerProduct (affineToRowVec tetraCirc.guesses a) (xoroshiroModel.basisOf s) :=
  affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s a hc

@[expose] public def dot6 (m : BitVec 6) (u v : TetPoint) : Bool :=
  (m.getLsbD 0 && u.u0) ^^ (m.getLsbD 1 && u.u1) ^^ (m.getLsbD 2 && u.u2) ^^
  (m.getLsbD 3 && v.u0) ^^ (m.getLsbD 4 && v.u1) ^^ (m.getLsbD 5 && v.u2)

@[expose] public def combine6 (m : BitVec 6) (r1 r2 : CarryRel) : BitVec xoroshiroSystem.nCols :=
  let (u0, u1, u2) := carryShiftedRows r1
  let (v0, v1, v2) := carryShiftedRows r2
  (if m.getLsbD 0 then u0 else 0) ^^^ (if m.getLsbD 1 then u1 else 0) ^^^
  (if m.getLsbD 2 then u2 else 0) ^^^ (if m.getLsbD 3 then v0 else 0) ^^^
  (if m.getLsbD 4 then v1 else 0) ^^^ (if m.getLsbD 5 then v2 else 0)

public lemma gf2Dot_combine6 (m : BitVec 6) (r1 r2 : CarryRel) (x : BitVec xoroshiroSystem.nCols) :
    gf2InnerProduct (combine6 m r1 r2) x = dot6 m (carryDots r1 x) (carryDots r2 x) := by
  have hite (b : Bool) (r : BitVec xoroshiroSystem.nCols) :
      gf2InnerProduct (if b then r else 0) x = (b && gf2InnerProduct r x) := by cases b <;> simp
  simp only [combine6, dot6, carryDots, gf2Dot_xor, hite]

public structure TripleCert where
  rel1 : CarryRel
  rel2 : CarryRel
  a1 : AffineBit 40
  a2 : AffineBit 40
  a3 : AffineBit 40
  n1 : Bool := false
  n2 : Bool := false
  n3 : Bool := false
  m1 : BitVec 6
  m2 : BitVec 6
  m3 : BitVec 6

@[expose] public def TripleCert.check (gs : List Nat) (c : TripleCert) : Bool :=
  hasCarry xoroshiroSystem.carries c.rel1 &&
  hasCarry xoroshiroSystem.carries c.rel2 &&
  decide (∀ u0 u1 u2 v0 v1 v2 : Bool,
    (!(u0 && u1) && !(u0 && u2) && !(u1 && u2)) = true →
    (!(v0 && v1) && !(v0 && v2) && !(v1 && v2)) = true →
    ((dot6 c.m1 ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ ^^ c.n1) &&
     (dot6 c.m2 ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ ^^ c.n2) &&
     (dot6 c.m3 ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ ^^ c.n3)) = false) &&
  !c.a1.const && !c.a2.const && !c.a3.const &&
  (affineToRowVec gs c.a1 == combine6 c.m1 c.rel1 c.rel2) &&
  (affineToRowVec gs c.a2 == combine6 c.m2 c.rel1 c.rel2) &&
  (affineToRowVec gs c.a3 == combine6 c.m3 c.rel1 c.rel2)

@[expose] public def TripleCert.holds (c : TripleCert) (out : TwoOutputs) (w : GuessBits) : Prop :=
  ((c.a1.eval out w ^^ c.n1) && (c.a2.eval out w ^^ c.n2) && (c.a3.eval out w ^^ c.n3)) = false

public lemma TripleCert.sound (c : TripleCert) (h : c.check tetraCirc.guesses = true) (s : SeedPair) :
    c.holds (From2NextLongs s) (tetraWitness s) := by
  simp only [TripleCert.check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hr1, hr2, hlaw, hc1, hc2, hc3, he1, he2, he3⟩
  simp only [TripleCert.holds, tetraWitness_eval s c.a1 hc1, tetraWitness_eval s c.a2 hc2,
    tetraWitness_eval s c.a3 hc3, he1, he2, he3, gf2Dot_combine6]
  let u := carryDots c.rel1 (xoroshiroModel.basisOf s)
  let v := carryDots c.rel2 (xoroshiroModel.basisOf s)
  exact hlaw u.u0 u.u1 u.u2 v.u0 v.u1 v.u2
    (by simpa only [inTetrahedron, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using
      carryDots_inTet s c.rel1 (hasCarry_eq_true.mp hr1))
    (by simpa only [inTetrahedron, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using
      carryDots_inTet s c.rel2 (hasCarry_eq_true.mp hr2))
