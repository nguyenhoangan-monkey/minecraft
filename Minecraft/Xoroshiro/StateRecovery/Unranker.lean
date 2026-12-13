module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import all Minecraft.Xoroshiro.StateRecovery.Tetrahedron

local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

abbrev tetraWitness :=
  (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness

/-! ## BitVec Helpers, Permutations & Splitting -/

def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp]
theorem getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  simp only [bvOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

@[simp]
theorem getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]
  simp [hi]

def bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) : BitVec n ≃ BitVec n where
  toFun v := bvOfFn fun i => v.getLsbD (σ i).1
  invFun v := bvOfFn fun j => v.getLsbD (σ.symm j).1
  left_inv _ := BitVec.eq_of_getLsbD_eq fun _ hj => by simp [hj]
  right_inv _ := BitVec.eq_of_getLsbD_eq fun _ hi => by simp [hi]

@[simp]
theorem getLsbD_bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat) (hi : i < n) :
    (bvPermEquiv σ v).getLsbD i = v.getLsbD (σ ⟨i, hi⟩).1 := by
  simp [bvPermEquiv, hi]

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

def bvSplitEquiv (a b : Nat) : BitVec (a + b) ≃ BitVec a × BitVec b where
  toFun z := (z.extractLsb' 0 a, z.extractLsb' a b)
  invFun p := (p.2 ++ p.1).cast (Nat.add_comm b a)
  left_inv _ := BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs with ha
    · simp [ha]
    · simp [show i - a < b by omega, show a + (i - a) = i by omega]
  right_inv _ := Prod.ext
    (BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, BitVec.getLsbD_append])
    (BitVec.eq_of_getLsbD_eq fun i hi => by
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi, show ¬(a + i < a) by omega])

@[simp]
theorem getLsbD_bvSplitEquiv_fst (a b : Nat) (z : BitVec (a + b)) (i : Nat) (hi : i < a) :
    (bvSplitEquiv a b z).1.getLsbD i = z.getLsbD i := by
  simp [bvSplitEquiv, hi]

@[simp]
theorem getLsbD_bvSplitEquiv_snd (a b : Nat) (z : BitVec (a + b)) (i : Nat) (hi : i < b) :
    (bvSplitEquiv a b z).2.getLsbD i = z.getLsbD (a + i) := by
  simp [bvSplitEquiv, hi]

/-! ## `bvDot` & `AffineBit` Algebra -/

theorem foldl_xor_range_ite (n i : Nat) (b init : Bool) :
    (List.range n).foldl (fun acc j => acc ^^ if i = j then b else false) init =
      if i < n then init ^^ b else init := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> first | omega | simp

theorem foldl_xor_xor (xs : List Nat) (f g : Nat → Bool) (i1 i2 : Bool) :
    xs.foldl (fun acc i => acc ^^ (f i ^^ g i)) (i1 ^^ i2) =
      (xs.foldl (fun acc i => acc ^^ f i) i1 ^^ xs.foldl (fun acc i => acc ^^ g i) i2) := by
  induction xs generalizing i1 i2 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show ((i1 ^^ i2) ^^ (f x ^^ g x)) = ((i1 ^^ f x) ^^ (i2 ^^ g x)) by ac_rfl, ih]

theorem bvDot_comm {n : Nat} (a b : BitVec n) : bvDot a b = bvDot b a := by
  simp only [bvDot, Bool.and_comm]

@[simp]
theorem bvDot_zero_left {n : Nat} (v : BitVec n) : bvDot 0#n v = false := by
  simp [bvDot]

theorem bvDot_xor_mask {n : Nat} (a b v : BitVec n) :
    bvDot (a ^^^ b) v = (bvDot a v ^^ bvDot b v) := by
  have h : ∀ i, ((a ^^^ b).getLsbD i && v.getLsbD i) =
      ((a.getLsbD i && v.getLsbD i) ^^ (b.getLsbD i && v.getLsbD i)) := fun i => by
    simp only [BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases v.getLsbD i <;> rfl
  simp only [bvDot, h]
  exact foldl_xor_xor (List.range n)
    (fun i => a.getLsbD i && v.getLsbD i) (fun i => b.getLsbD i && v.getLsbD i) false false

theorem bvDot_xor_right {n : Nat} (m a b : BitVec n) :
    bvDot m (a ^^^ b) = (bvDot m a ^^ bvDot m b) := by
  rw [bvDot_comm, bvDot_xor_mask, bvDot_comm a, bvDot_comm b]

theorem bvDot_one_shiftLeft {n : Nat} (i : Nat) (hi : i < n) (x : BitVec n) :
    bvDot (1#n <<< i) x = x.getLsbD i := by
  have h : ∀ j, ((1#n <<< i).getLsbD j && x.getLsbD j) =
      if i = j then x.getLsbD i else false := fun j => by
    change ((BitVec.twoPow n i).getLsbD j && x.getLsbD j) = _
    split_ifs with hij
    · subst hij; simp [hi]
    · simp [BitVec.getLsbD_twoPow, hij]
  simp only [bvDot, h]; simpa [hi] using foldl_xor_range_ite n i (x.getLsbD i) false

theorem bvDot_one_shiftLeft_right {n : Nat} (m : BitVec n) (i : Nat) (hi : i < n) :
    bvDot m (1#n <<< i) = m.getLsbD i := by
  rw [bvDot_comm, bvDot_one_shiftLeft i hi]

def mkBit (guessMask : BitVec 40) (obsMask : BitVec 128 := 0#128) : AffineBit 40 :=
  { obsMask, guessMask, const := false }

def AffineBit.xor (a b : AffineBit 40) : AffineBit 40 :=
  { obsMask := a.obsMask ^^^ b.obsMask
    guessMask := a.guessMask ^^^ b.guessMask
    const := a.const ^^ b.const }

local instance : XorOp (AffineBit 40) := ⟨AffineBit.xor⟩

theorem AffineBit.eq_of_fields {a b : AffineBit 40}
    (ho : a.obsMask = b.obsMask := by decide)
    (hg : a.guessMask = b.guessMask := by decide)
    (hc : a.const = b.const := by decide) : a = b := by
  cases a; cases b; simp_all

@[simp]
theorem AffineBit.eval_xor (a b : AffineBit 40) (out : Out2) (w : BitVec 40) :
    (a ^^^ b).eval out w = (a.eval out w ^^ b.eval out w) := by
  change (a.xor b).eval out w = _
  simp only [AffineBit.eval, AffineBit.xor, bvDot_xor_mask]; ac_rfl

def obsBit (i : Fin 128) : AffineBit 40 := mkBit 0#40 (1#128 <<< i.1)
def guessBit (i : Fin 40) : AffineBit 40 := mkBit (1#40 <<< i.1)
def negBit (a : AffineBit 40) : AffineBit 40 := { a with const := !a.const }

@[simp]
theorem eval_obsBit (i : Fin 128) (out : Out2) (w : BitVec 40) :
    (obsBit i).eval out w = (packOut2 out).getLsbD i.1 := by
  simp [obsBit, mkBit, AffineBit.eval, bvDot_one_shiftLeft i.1 i.2]

@[simp]
theorem eval_guessBit (i : Fin 40) (out : Out2) (w : BitVec 40) :
    (guessBit i).eval out w = w.getLsbD i.1 := by
  simp [guessBit, mkBit, AffineBit.eval, bvDot_one_shiftLeft i.1 i.2]

theorem eval_negBit (a : AffineBit 40) (out : Out2) (w : BitVec 40) :
    (negBit a).eval out w = !(a.eval out w) := by
  cases h : a.const <;> simp [negBit, AffineBit.eval, h]

/-! ## Elementary Shears & Pullback Reflection -/

def shearBitFun (p : Fin 40) (mask : BitVec 40) (c : Bool) (w : BitVec 40) : BitVec 40 :=
  if bvDot mask w ^^ c then w ^^^ (1#40 <<< p.1) else w

theorem bvDot_shearBitFun (p : Fin 40) (mask m : BitVec 40) (c : Bool) (w : BitVec 40) :
    bvDot m (shearBitFun p mask c w) =
      if m.getLsbD p.1 then bvDot (m ^^^ mask) w ^^ c else bvDot m w := by
  unfold shearBitFun
  cases hb : (bvDot mask w ^^ c) <;> cases hm : m.getLsbD p.1 <;>
    simp only [bvDot_xor_mask, bvDot_xor_right, bvDot_one_shiftLeft_right, p.2,
      Bool.xor_assoc, hb, hm, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

theorem shearBitFun_invol (p : Fin 40) (mask : BitVec 40) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) (w : BitVec 40) :
    shearBitFun p mask c (shearBitFun p mask c w) = w := by
  have hdot : bvDot mask (shearBitFun p mask c w) = bvDot mask w := by
    rw [bvDot_shearBitFun, hzero]; rfl
  rw [shearBitFun, hdot, shearBitFun]
  by_cases hb : (bvDot mask w ^^ c) = true <;> simp [hb, BitVec.xor_assoc]

structure ShearStep where
  p : Fin 40
  mask : BitVec 40
  obsMask : BitVec 128 := 0#128
  const : Bool := false
  hzero : mask.getLsbD p.1 = false := by decide

def ShearStep.equiv (st : ShearStep) (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  let c := bvDot st.obsMask (packOut2 out) ^^ st.const
  ⟨shearBitFun st.p st.mask c, shearBitFun st.p st.mask c,
    shearBitFun_invol st.p st.mask c st.hzero, shearBitFun_invol st.p st.mask c st.hzero⟩

def ShearStep.pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  if a.guessMask.getLsbD st.p.1 then
    a ^^^ { obsMask := st.obsMask, guessMask := st.mask, const := st.const }
  else a

theorem ShearStep.eval_equiv (st : ShearStep) (a : AffineBit 40) (out : Out2) (w : BitVec 40) :
    a.eval out (st.equiv out w) = (st.pullback a).eval out w := by
  unfold ShearStep.pullback
  split_ifs with hp
  · rw [AffineBit.eval_xor]
    simp only [AffineBit.eval, ShearStep.equiv, Equiv.coe_fn_mk,
      bvDot_shearBitFun, hp, ↓reduceIte, bvDot_xor_mask]
    ac_rfl
  · simp only [AffineBit.eval, ShearStep.equiv, Equiv.coe_fn_mk,
      bvDot_shearBitFun, hp, Bool.false_eq_true, ↓reduceIte]

def applyShears (steps : List ShearStep) (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

theorem eval_applyShears (steps : List ShearStep) (a : AffineBit 40) (out : Out2) (w : BitVec 40) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, Equiv.trans_apply, ih, s.eval_equiv]

theorem eval_applyShears_eq (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (out : Out2) (w : BitVec 40) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears, h]

/-! ## Mixed-Radix & Padded Unranking -/

theorem prodUnrank_surj {α β : Type*} {A B : Nat}
    (f : Nat → α) (g : Nat → β) {a : α} {b : β}
    (ha : ∃ x < A, f x = a) (hb : ∃ y < B, g y = b) :
    ∃ z < A * B, f (z / B) = a ∧ g (z % B) = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine ⟨B * x + y, by nlinarith [Nat.mul_le_mul_right B hx], ?_, ?_⟩
  · rw [Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hy, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

def mkSplitUnranker {α : Type*} {b N : Nat} (Q : Nat) (hN : N = Q * 2 ^ b := by rfl)
    (valid : Out2 → BitVec 40 → Prop)
    (e : Out2 → BitVec 40 ≃ α × BitVec b)
    (decode : Out2 → Nat → α)
    (witness_valid : ∀ s, valid (Xoroshiro s) (tetraWitness s))
    (decode_surj : ∀ out w, valid out w → ∃ q < Q, decode out q = (e out w).1) :
    VerifiedUnranker tetraWitness N where
  valid := valid
  unrank out g := (e out).symm (decode out (g.1 / 2 ^ b), BitVec.ofNat b (g.1 % 2 ^ b))
  witness_valid := witness_valid
  unrank_surj out w hw := by
    have hb : ∃ y < 2 ^ b, BitVec.ofNat b y = (e out w).2 :=
      ⟨(e out w).2.toNat, BitVec.isLt _, by simp⟩
    obtain ⟨z, hz, h1, h2⟩ := prodUnrank_surj (decode out) (BitVec.ofNat b)
      (decode_surj out w hw) hb
    exact ⟨⟨z, hN ▸ hz⟩, by rw [h1, h2, Prod.mk.eta, (e out).symm_apply_apply]⟩

def VerifiedUnranker.pad {wit : In2 → BitVec 40} {N : Nat}
    (u : VerifiedUnranker wit N) (M : Nat)
    (hN : 0 < N := by decide) (hNM : N ≤ M := by decide) : VerifiedUnranker wit M where
  valid := u.valid
  unrank out g := if h : g.1 < N then u.unrank out ⟨g.1, h⟩ else u.unrank out ⟨0, hN⟩
  witness_valid := u.witness_valid
  unrank_surj out w hw := by
    obtain ⟨g, hg⟩ := u.unrank_surj out w hw
    exact ⟨⟨g.1, Nat.lt_of_lt_of_le g.2 hNM⟩, by simp [g.2, hg]⟩

/-! ## Data-Driven Coupled Tetrahedron Certificates -/

theorem tetraCirc_of_opt (p : List Nat → Bool)
    (h : (tetraCircOpt.any fun c => p c.guesses) = true) : p tetraCirc.guesses = true := by
  have hopt : tetraCircOpt = some tetraCirc := (Option.some_get tetraCircOpt_isSome).symm
  simpa [hopt] using h

def inTet (u : Bool × Bool × Bool) : Bool :=
  !(u.1 && u.2.1) && !(u.1 && u.2.2) && !(u.2.1 && u.2.2)

def carryDots (rel : CarryRel) (x : BitVec xoroshiroSystem.nCols) : Bool × Bool × Bool :=
  let (r0, r1, r2) := carryShiftedRows rel
  (gf2Dot r0 x, gf2Dot r1 x, gf2Dot r2 x)

theorem carryDots_inTet (s : In2) (rel : CarryRel) (hmem : rel ∈ xoroshiroSystem.carries) :
    inTet (carryDots rel (xoroshiroModel.basisOf s)) = true := by
  have hiff : ∀ u : Bool × Bool × Bool, inTet u = true ↔ InTetrahedron u.1 u.2.1 u.2.2 := by
    rintro ⟨u0, u1, u2⟩; cases u0 <;> cases u1 <;> cases u2 <;> simp [inTet, InTetrahedron]
  have h := carryShiftedRows_inTetrahedron s rel hmem
  rcases hcs : carryShiftedRows rel with ⟨r0, r1, r2⟩
  rw [hiff]; simpa [carryDots, hcs] using h

theorem tetraWitness_eval (s : In2) (a : AffineBit 40) (hc : a.const = false := by rfl) :
    a.eval (Xoroshiro s) (tetraWitness s) =
      gf2Dot (affineToRowVec tetraCirc.guesses a) (xoroshiroModel.basisOf s) :=
  affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s a hc

def dot6 (m : BitVec 6) (u v : Bool × Bool × Bool) : Bool :=
  (m.getLsbD 0 && u.1) ^^ (m.getLsbD 1 && u.2.1) ^^ (m.getLsbD 2 && u.2.2) ^^
  (m.getLsbD 3 && v.1) ^^ (m.getLsbD 4 && v.2.1) ^^ (m.getLsbD 5 && v.2.2)

def combine6 (m : BitVec 6) (r1 r2 : CarryRel) : BitVec xoroshiroSystem.nCols :=
  let (u0, u1, u2) := carryShiftedRows r1
  let (v0, v1, v2) := carryShiftedRows r2
  (if m.getLsbD 0 then u0 else 0) ^^^ (if m.getLsbD 1 then u1 else 0) ^^^
  (if m.getLsbD 2 then u2 else 0) ^^^ (if m.getLsbD 3 then v0 else 0) ^^^
  (if m.getLsbD 4 then v1 else 0) ^^^ (if m.getLsbD 5 then v2 else 0)

theorem gf2Dot_combine6 (m : BitVec 6) (r1 r2 : CarryRel) (x : BitVec xoroshiroSystem.nCols) :
    gf2Dot (combine6 m r1 r2) x = dot6 m (carryDots r1 x) (carryDots r2 x) := by
  have hite (b : Bool) (r : BitVec xoroshiroSystem.nCols) :
      gf2Dot (if b then r else 0) x = (b && gf2Dot r x) := by cases b <;> simp [gf2Dot_zero]
  rcases h1 : carryShiftedRows r1 with ⟨u0, u1, u2⟩
  rcases h2 : carryShiftedRows r2 with ⟨v0, v1, v2⟩
  simp only [combine6, dot6, carryDots, h1, h2, gf2Dot_xor, hite]

structure TripleCert where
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

def TripleCert.lawValid (c : TripleCert) : Bool :=
  decide (∀ u0 u1 u2 v0 v1 v2 : Bool,
    inTet (u0, u1, u2) = true → inTet (v0, v1, v2) = true →
    ((dot6 c.m1 (u0, u1, u2) (v0, v1, v2) ^^ c.n1) &&
     (dot6 c.m2 (u0, u1, u2) (v0, v1, v2) ^^ c.n2) &&
     (dot6 c.m3 (u0, u1, u2) (v0, v1, v2) ^^ c.n3)) = false)

def TripleCert.check (gs : List Nat) (c : TripleCert) : Bool :=
  hasCarry xoroshiroSystem.carries c.rel1 &&
  hasCarry xoroshiroSystem.carries c.rel2 &&
  c.lawValid &&
  !c.a1.const && !c.a2.const && !c.a3.const &&
  (affineToRowVec gs c.a1 == combine6 c.m1 c.rel1 c.rel2) &&
  (affineToRowVec gs c.a2 == combine6 c.m2 c.rel1 c.rel2) &&
  (affineToRowVec gs c.a3 == combine6 c.m3 c.rel1 c.rel2)

def TripleCert.holds (c : TripleCert) (out : Out2) (w : BitVec 40) : Prop :=
  ((c.a1.eval out w ^^ c.n1) && (c.a2.eval out w ^^ c.n2) && (c.a3.eval out w ^^ c.n3)) = false

theorem TripleCert.sound (c : TripleCert) (h : c.check tetraCirc.guesses = true) (s : In2) :
    c.holds (Xoroshiro s) (tetraWitness s) := by
  simp only [TripleCert.check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    TripleCert.lawValid, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hr1, hr2, hlaw, hc1, hc2, hc3, he1, he2, he3⟩
  simp only [TripleCert.holds, tetraWitness_eval s c.a1 hc1, tetraWitness_eval s c.a2 hc2,
    tetraWitness_eval s c.a3 hc3, he1, he2, he3, gf2Dot_combine6]
  exact hlaw _ _ _ _ _ _
    (carryDots_inTet s c.rel1 (mem_of_hasCarry_local hr1))
    (carryDots_inTet s c.rel2 (mem_of_hasCarry_local hr2))
