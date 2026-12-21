module

public import Minecraft.Xoroshiro.Tetrahedron
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
meta import Minecraft.Xoroshiro.Tetrahedron  -- shake: keep

local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

public abbrev GuessBits := BitVec 40

public abbrev tetraWitness :=
  (tetraCirc_guesses_len ▸ makeXoroSolution tetraCirc tetraCirc_check).witness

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

lemma AffineBit.eq_of_fields {a b : AffineBit 40}
    (ho : a.obsMask = b.obsMask := by decide)
    (hg : a.guessMask = b.guessMask := by decide)
    (hc : a.const = b.const := by decide) : a = b := by
  cases a; cases b; simp_all

lemma AffineBit.eval_xor (a b : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    (a ^^^ b).eval out w = (a.eval out w ^^ b.eval out w) := by
  change (a.xor b).eval out w = _
  simp only [AffineBit.eval, AffineBit.xor, gf2Dot_xor]; ac_rfl

@[expose] public def obsBit (i : Fin 128) : AffineBit 40 := mkBit 0#40 (1#128 <<< i.1)
@[expose] public def guessBit (i : Fin 40) : AffineBit 40 := mkBit (1#40 <<< i.1)
def negBit (a : AffineBit 40) : AffineBit 40 := { a with const := !a.const }

lemma eval_obsBit (i : Fin 128) (out : TwoOutputs) (w : GuessBits) :
    (obsBit i).eval out w = (packOut2 out).getLsbD i.1 := by
  simp [obsBit, mkBit, AffineBit.eval, gf2Dot_unit _ i.1 i.2]

lemma eval_guessBit (i : Fin 40) (out : TwoOutputs) (w : GuessBits) :
    (guessBit i).eval out w = w.getLsbD i.1 := by
  simp [guessBit, mkBit, AffineBit.eval, gf2Dot_unit _ i.1 i.2]

lemma eval_negBit (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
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

/-! ### Guess-state wires

Shear circuits act on 168 wires: the 128 observation bits, which pass through unchanged, followed
by the 40 guess bits. -/

public abbrev obsWire (i : Fin 128) : Fin 168 := Fin.castAdd 40 i
public abbrev guessWire (j : Fin 40) : Fin 168 := Fin.natAdd 128 j

def stateWires (out : TwoOutputs) (v : GuessBits) : Fin 168 → Bool :=
  Fin.append (fun i : Fin 128 => (packOut2 out).getLsbD i.1) (fun j : Fin 40 => v.getLsbD j.1)

lemma stateWires_obs (out : TwoOutputs) (v : GuessBits) (i : Fin 128) :
    stateWires out v (obsWire i) = (packOut2 out).getLsbD i.1 :=
  Fin.append_left _ _ i

lemma stateWires_guess (out : TwoOutputs) (v : GuessBits) (j : Fin 40) :
    stateWires out v (guessWire j) = v.getLsbD j.1 :=
  Fin.append_right _ _ j

/-- Flipping guess bit `p` by `b` changes only the wire of bit `p`. -/
lemma stateWires_shearBitFun (out : TwoOutputs) (p : Fin 40) (m : GuessBits) (c : Bool)
    (v : GuessBits) :
    stateWires out (shearBitFun p m c v) =
      Function.update (stateWires out v) (guessWire p)
        (v.getLsbD p.1 ^^ (gf2InnerProduct m v ^^ c)) := by
  funext x
  refine Fin.addCases (m := 128) (n := 40) (fun i => ?_) (fun j => ?_) x
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
    exact (stateWires_obs out _ i).trans (stateWires_obs out v i).symm
  · change stateWires out _ (guessWire j) = _
    by_cases hj : j = p
    · subst hj
      simp only [stateWires_guess, Function.update_self, shearBitFun]
      cases gf2InnerProduct m v ^^ c <;> simp [j.2]
    · rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hj)]
      simp only [stateWires_guess, shearBitFun]
      have : j.1 ≠ p.1 := fun h => hj (Fin.ext h)
      split_ifs
      · change (v ^^^ BitVec.twoPow 40 p.1).getLsbD j.1 = _
        simp [this]
      · rfl

/-- The wires selected by a mask, in decreasing bit order. -/
@[expose] public def maskTermsAux {n : Nat} (m : BitVec n) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, h => (if m.getLsbD k then [⟨k, h⟩] else []) ++ maskTermsAux m k (by omega)

@[expose] public def maskTerms {n : Nat} (m : BitVec n) : List (Fin n) := maskTermsAux m n le_rfl

lemma parity_append {m : Nat} (x : Fin m → Bool) (l₁ l₂ : List (Fin m)) :
    parity x (l₁ ++ l₂) = (parity x l₁ ^^ parity x l₂) := by
  induction l₁ with
  | nil => simp [parity]
  | cons i l ih => simp only [parity, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; ac_rfl

lemma parity_map {m n : Nat} (x : Fin m → Bool) (f : Fin n → Fin m) (l : List (Fin n)) :
    parity x (l.map f) = parity (x ∘ f) l := by
  simp [parity, List.foldr_map]

/-- The parity of the wires a mask selects is the GF(2) inner product with the mask. -/
lemma parity_congr {m : Nat} {x y : Fin m → Bool} {l : List (Fin m)}
    (h : ∀ a ∈ l, x a = y a) : parity x l = parity y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

lemma parity_maskTerms {n : Nat} (m w : BitVec n) :
    parity (fun j => w.getLsbD j.1) (maskTerms m) = gf2InnerProduct m w := by
  suffices h : ∀ k (h : k ≤ n), parity (fun j => w.getLsbD j.1) (maskTermsAux m k h) =
      gf2DotAux k m w from h n le_rfl
  intro k h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [maskTermsAux, parity_append, ih, gf2DotAux]
    cases m.getLsbD k <;> simp [parity, Bool.xor_comm, BitVec.getLsbD_eq_getElem (show k < n by omega)]

lemma getLsbD_of_mem_maskTerms {n : Nat} {m : BitVec n} {i : Fin n} (hi : i ∈ maskTerms m) :
    m.getLsbD i.1 = true := by
  suffices h : ∀ k (h : k ≤ n), i ∈ maskTermsAux m k h → m.getLsbD i.1 = true from h n le_rfl hi
  intro k h hk
  induction k with
  | zero => simp [maskTermsAux] at hk
  | succ k ih =>
    rw [maskTermsAux, List.mem_append] at hk
    rcases hk with hk | hk
    · split_ifs at hk with hm
      · simp only [List.mem_singleton] at hk; subst hk; exact hm
      · simp at hk
    · exact ih _ hk

lemma ne_of_mem_maskTerms {n : Nat} {m : BitVec n} {i j : Fin n} (hi : i ∈ maskTerms m)
    (hj : m.getLsbD j.1 = false) : i ≠ j := by
  rintro rfl
  rw [getLsbD_of_mem_maskTerms hi] at hj
  cases hj

/-! ### Elementary shear steps -/

/--
An elementary shear flips guess bit `p` by an affine parity of the observation and the other
guess bits, plus an optional gated term `obs[i] ∧ (condMask · w)`. The gated term lets a step
depend on an observation bit, which `shears38` needs. Neither term reads bit `p`, so every step
is an involution.
-/
public structure ShearStep where
  p : Fin 40
  mask : GuessBits
  obsMask : BitVec 128 := 0#128
  const : Bool := false
  hzero : mask.getLsbD p.1 = false := by decide
  condObs : Option (Fin 128) := none
  condMask : GuessBits := 0#40
  hcond : condMask.getLsbD p.1 = false := by decide

namespace ShearStep

/-- The observation bit that switches the gated term on; `false` when there is none. -/
@[expose] public def gate (st : ShearStep) (out : TwoOutputs) : Bool :=
  match st.condObs with
  | none => false
  | some i => (packOut2 out).getLsbD i.1

/-- The guess mask in effect for this observation. -/
def effMask (st : ShearStep) (out : TwoOutputs) : GuessBits :=
  st.mask ^^^ (if st.gate out then st.condMask else 0#40)

/-- The observation's contribution to the flip. -/
public def offset (st : ShearStep) (out : TwoOutputs) : Bool :=
  gf2InnerProduct st.obsMask (packOut2 out) ^^ st.const

/-- Neither the mask nor the gated mask touches bit `p`, whichever way the gate reads. -/
lemma getLsbD_mask_xor (st : ShearStep) (b : Bool) :
    (st.mask ^^^ (if b then st.condMask else 0#40)).getLsbD st.p.1 = false := by
  rw [BitVec.getLsbD_xor, st.hzero]
  cases b
  · simp
  · simpa using st.hcond

lemma effMask_hzero (st : ShearStep) (out : TwoOutputs) :
    (st.effMask out).getLsbD st.p.1 = false :=
  st.getLsbD_mask_xor _

lemma gf2Dot_effMask (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    gf2InnerProduct (st.effMask out) v =
      (gf2InnerProduct st.mask v ^^ (st.gate out && gf2InnerProduct st.condMask v)) := by
  unfold effMask
  cases st.gate out <;> simp [gf2Dot_xor]

/-- The parity terms of the affine part: selected observation wires, then guess wires. -/
@[expose] public def terms (st : ShearStep) : List (Fin 168) :=
  (maskTerms st.obsMask).map obsWire ++ (maskTerms st.mask).map guessWire

/-- The affine part: one xor per term into wire `p`, and a negation when `const` is set. -/
@[expose] public def affineCircuit (st : ShearStep) : LUTCircuit 168 168 :=
  if st.const then (notInto (guessWire st.p)).comp (xorList st.terms (guessWire st.p))
  else xorList st.terms (guessWire st.p)

/--
The whole step. The gated term `obs[i] ∧ (c ⊕ c₁ ⊕ …)` is built on a scratch wire that starts
as a free copy of the first selected guess wire `c`; the remaining terms are xored into it and
the result is and-ed with `obs[i]` into wire `p`.
-/
@[expose] public def circuit (st : ShearStep) : LUTCircuit 168 168 :=
  match st.condObs, maskTerms st.condMask with
  | some i, c :: cs =>
    (Cslib.Circuits.Circuit.wiring _ Fin.castSucc).comp
      ((andXorInto (obsWire i).castSucc (Fin.last 168) (guessWire st.p).castSucc).comp
      ((xorList (cs.map fun j => (guessWire j).castSucc) (Fin.last 168)).comp
      ((Cslib.Circuits.Circuit.wiring _ (Fin.lastCases (guessWire c) id)).comp
        st.affineCircuit)))
  | _, _ => st.affineCircuit

lemma guessWire_p_not_mem_terms (st : ShearStep) : guessWire st.p ∉ st.terms := by
  simp only [terms, List.mem_append, List.mem_map, not_or, not_exists, not_and]
  refine ⟨fun i _ h => ?_, fun j hj h =>
    ne_of_mem_maskTerms hj st.hzero (Fin.ext (by simpa [Fin.ext_iff] using h))⟩
  simp [Fin.ext_iff] at h; omega

lemma eval_affineCircuit (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.affineCircuit.eval affineLUTInterp (stateWires out v) =
      Function.update (stateWires out v) (guessWire st.p)
        (v.getLsbD st.p.1 ^^ (gf2InnerProduct st.mask v ^^ st.offset out)) := by
  have hpar : parity (stateWires out v) st.terms =
      (gf2InnerProduct st.obsMask (packOut2 out) ^^ gf2InnerProduct st.mask v) := by
    have ho : stateWires out v ∘ obsWire = fun i => (packOut2 out).getLsbD i.1 :=
      funext (stateWires_obs out v)
    have hg : stateWires out v ∘ guessWire = fun j => v.getLsbD j.1 :=
      funext (stateWires_guess out v)
    rw [terms, parity_append, parity_map, parity_map, ho, hg, parity_maskTerms, parity_maskTerms]
  have hx := eval_xorList st.terms (guessWire st.p) st.guessWire_p_not_mem_terms (stateWires out v)
  unfold affineCircuit offset
  split_ifs with hc
  · rw [Cslib.Circuits.Circuit.eval_comp, hx, eval_notInto]
    simp only [Function.update_self, Function.update_idem, stateWires_guess, hpar, hc,
      ← Bool.xor_true]
    congr 1
    ac_rfl
  · rw [hx, hpar]
    simp only [stateWires_guess, hc, Bool.xor_false]
    congr 1
    ac_rfl

/-- The step's circuit flips bit `p` of the guess exactly as `shearBitFun` describes. -/
lemma eval_circuit (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.circuit.eval affineLUTInterp (stateWires out v) =
      stateWires out (shearBitFun st.p (st.effMask out) (st.offset out) v) := by
  rw [stateWires_shearBitFun, gf2Dot_effMask]
  unfold circuit
  split
  · rename_i i c cs hi hcs
    have hne : ∀ j ∈ c :: cs, j ≠ st.p := fun j hj => ne_of_mem_maskTerms (hcs ▸ hj) st.hcond
    have hgate : st.gate out = (packOut2 out).getLsbD i.1 := by simp [gate, hi]
    have hcond : gf2InnerProduct st.condMask v =
        (v.getLsbD c.1 ^^ parity (fun j => v.getLsbD j.1) cs) := by
      rw [← parity_maskTerms, hcs]; rfl
    have hlast : Fin.last 168 ∉ cs.map fun j => (guessWire j).castSucc := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ h
      have := congrArg Fin.val h
      simp at this; omega
    simp only [Cslib.Circuits.Circuit.eval_comp, eval_affineCircuit,
      Cslib.Circuits.Circuit.eval_wiring]
    rw [eval_xorList _ _ hlast, eval_andXorInto, parity_map]
    set y := Function.update (stateWires out v) (guessWire st.p)
      (v.getLsbD st.p.1 ^^ (gf2InnerProduct st.mask v ^^ st.offset out)) with hy
    have hyg : ∀ j : Fin 40, j ≠ st.p → y (guessWire j) = v.getLsbD j.1 := fun j hj => by
      rw [hy, Function.update_of_ne (by simpa [Fin.ext_iff] using hj), stateWires_guess]
    have hyo : y (obsWire i) = (packOut2 out).getLsbD i.1 := by
      rw [hy, Function.update_of_ne (by simp [Fin.ext_iff]; omega), stateWires_obs]
    have hpar : parity ((y ∘ Fin.lastCases (guessWire c) id) ∘ fun j => (guessWire j).castSucc) cs =
        parity (fun j => v.getLsbD j.1) cs :=
      parity_congr fun j hj => by
        simp only [Function.comp_apply, Fin.lastCases_castSucc, id]
        exact hyg j (hne j (List.mem_cons_of_mem _ hj))
    rw [hpar]
    funext j
    simp only [Function.comp_apply]
    by_cases hj : j = guessWire st.p
    · subst hj
      rw [Function.update_self, Function.update_self,
        Function.update_of_ne (by simp [Fin.ext_iff]; omega),
        Function.update_of_ne (by simp [Fin.ext_iff]; omega), Function.update_self]
      simp only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last, id, hyo,
        hyg c (hne c List.mem_cons_self), hgate, hcond]
      rw [hy, Function.update_self]
      ac_rfl
    · rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hj),
        Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
      simp only [Function.comp_apply, Fin.lastCases_castSucc, id]
      rw [hy, Function.update_of_ne hj, Function.update_of_ne hj]
  · rename_i hno
    rw [eval_affineCircuit]
    congr 2
    cases hi : st.condObs with
    | none => simp [gate, hi]
    | some i =>
      cases hcs : maskTerms st.condMask with
      | nil =>
        have : gf2InnerProduct st.condMask v = false := by rw [← parity_maskTerms, hcs]; rfl
        simp [this]
      | cons c cs => exact absurd hcs (hno i c cs hi)

/-- The step applied to a guess, read off its circuit. -/
public def apply (st : ShearStep) (out : TwoOutputs) (v : GuessBits) : GuessBits :=
  bvOfFn fun j => st.circuit.eval affineLUTInterp (stateWires out v) (guessWire j)

lemma apply_eq (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.apply out v = shearBitFun st.p (st.effMask out) (st.offset out) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [apply, eval_circuit, hj, getElem_bvOfFn, stateWires_guess]

public def equiv (st : ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  ⟨st.apply out, st.apply out,
    fun w => by rw [apply_eq, apply_eq]; exact shearBitFun_invol _ _ _ (st.effMask_hzero out) w,
    fun w => by rw [apply_eq, apply_eq]; exact shearBitFun_invol _ _ _ (st.effMask_hzero out) w⟩

/-- The purely affine step that agrees with `st` when its gate reads `b`. -/
def specialize (st : ShearStep) (b : Bool) : ShearStep where
  p := st.p
  mask := st.mask ^^^ (if b then st.condMask else 0#40)
  obsMask := st.obsMask
  const := st.const
  hzero := st.getLsbD_mask_xor b
  hcond := by simp

lemma gate_specialize (st : ShearStep) (b : Bool) (out : TwoOutputs) :
    (st.specialize b).gate out = false := rfl

/-- Specializing at the gate's actual value changes nothing; neither does specializing a step
whose gated term is empty. -/
lemma equiv_eq_specialize (st : ShearStep) (out : TwoOutputs) {b : Bool}
    (hb : st.gate out = b ∨ st.condMask = 0#40) :
    st.equiv out = (st.specialize b).equiv out := by
  ext w : 1
  change st.apply out w = (st.specialize b).apply out w
  rw [apply_eq, apply_eq]
  congr 1
  simp only [effMask, gate_specialize]
  rcases hb with hb | hb
  · rw [hb]; simp [specialize]
  · simp [specialize, hb]

def pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  if a.guessMask.getLsbD st.p.1 then
    a ^^^ { obsMask := st.obsMask, guessMask := st.mask, const := st.const }
  else a

lemma eval_equiv (st : ShearStep) (hc : st.condMask = 0#40) (a : AffineBit 40)
    (out : TwoOutputs) (w : GuessBits) :
    a.eval out (st.equiv out w) = (st.pullback a).eval out w := by
  have hm : st.effMask out = st.mask := by simp [effMask, hc]
  change a.eval out (st.apply out w) = _
  rw [apply_eq, hm]
  unfold ShearStep.pullback
  split_ifs with hp
  · rw [AffineBit.eval_xor]
    simp only [AffineBit.eval, offset, gf2Dot_shearBitFun, hp, ↓reduceIte, gf2Dot_xor]
    ac_rfl
  · simp only [AffineBit.eval, gf2Dot_shearBitFun, hp, Bool.false_eq_true, ↓reduceIte]

end ShearStep

def applyShears (steps : List ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

/-- Pulling an affine bit back through ungated steps; gated steps are first specialized. -/
lemma eval_applyShears (steps : List ShearStep) (hc : ∀ s ∈ steps, s.condMask = 0#40)
    (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, Equiv.trans_apply,
      ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)), s.eval_equiv (hc s List.mem_cons_self)]

lemma eval_applyShears_eq (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (hc : ∀ s ∈ steps, s.condMask = 0#40 := by decide)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears steps hc, h]

/-- Specializing every step at the gate's value leaves the composite unchanged, as long as
each step either is gated by that value or has no gated term. -/
lemma applyShears_specialize (steps : List ShearStep) (out : TwoOutputs) (b : Bool)
    (hb : ∀ s ∈ steps, s.gate out = b ∨ s.condMask = 0#40) :
    applyShears steps out = applyShears (steps.map (·.specialize b)) out := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, List.map_cons, List.foldr_cons] at ih ⊢
    rw [s.equiv_eq_specialize out (hb s List.mem_cons_self),
      ih fun t ht => hb t (List.mem_cons_of_mem _ ht)]

/-- After specializing, no step has a gated term. -/
lemma condMask_specialize (steps : List ShearStep) (b : Bool) :
    ∀ s ∈ steps.map (·.specialize b), s.condMask = 0#40 := by
  simp only [List.mem_map]
  rintro _ ⟨s, _, rfl⟩
  rfl

/-- Undo a list of shears: since each step is an involution, apply them in reverse order. -/
@[expose] public def shearsInvCircuit : List ShearStep → LUTCircuit 168 168
  | [] => Cslib.Circuits.Circuit.wiring _ id
  | s :: ss => s.circuit.comp (shearsInvCircuit ss)

lemma eval_shearsInvCircuit (steps : List ShearStep) (out : TwoOutputs) (v : GuessBits) :
    (shearsInvCircuit steps).eval affineLUTInterp (stateWires out v) =
      stateWires out ((applyShears steps out).symm v) := by
  induction steps generalizing v with
  | nil =>
    simp only [shearsInvCircuit, Cslib.Circuits.Circuit.eval_wiring, Function.comp_id]
    exact congrArg (stateWires out) rfl
  | cons s ss ih =>
    rw [shearsInvCircuit, Cslib.Circuits.Circuit.eval_comp, ih, ShearStep.eval_circuit,
      ← ShearStep.apply_eq]
    exact congrArg (stateWires out) rfl

lemma cost_shearsInvCircuit (steps : List ShearStep) :
    (shearsInvCircuit steps).program.cost affineLUTCost =
      (steps.map fun s => s.circuit.program.cost affineLUTCost).sum := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    rw [shearsInvCircuit, Cslib.Circuits.Circuit.cost_comp, ih, List.map_cons, List.sum_cons,
      Nat.add_comm]

/-! ## BitVec Helpers, Permutations & Splitting -/

def bvEquivFun {n : Nat} : BitVec n ≃ (Fin n → Bool) where
  toFun v i := v.getLsbD i.1
  invFun := bvOfFn
  left_inv _ := BitVec.eq_of_getLsbD_eq fun _ hi => by simp [hi, getElem_bvOfFn]
  right_inv _ := funext fun i => by simp [getElem_bvOfFn]

def bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) : BitVec n ≃ BitVec n :=
  bvEquivFun.trans ((σ.symm.arrowCongr (Equiv.refl Bool)).trans bvEquivFun.symm)

lemma getLsbD_bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat) (hi : i < n) :
    (bvPermEquiv σ v).getLsbD i = v.getLsbD (σ ⟨i, hi⟩).1 := by
  simp [bvPermEquiv, bvEquivFun, hi, getElem_bvOfFn]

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

def bvSplitEquiv (a b : Nat) : BitVec (a + b) ≃ BitVec a × BitVec b :=
  bvEquivFun.trans <| (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (bvEquivFun.symm.prodCongr bvEquivFun.symm)

lemma bvSplitEquiv_apply (a b : Nat) (z : BitVec (a + b)) :
    bvSplitEquiv a b z = (z.extractLsb' 0 a, z.extractLsb' a b) :=
  Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [bvSplitEquiv, bvEquivFun, hi, getElem_bvOfFn, BitVec.getLsbD_eq_getElem (by omega : i < a + b)])
    (BitVec.eq_of_getLsbD_eq fun i hi => by simp [bvSplitEquiv, bvEquivFun, hi, getElem_bvOfFn])

/-! ## Splitting a guess -/

lemma getLsbD_bvPermEquiv_symm {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat)
    (hi : i < n) : ((bvPermEquiv σ).symm v).getLsbD i = v.getLsbD (σ.symm ⟨i, hi⟩).1 := by
  simp [bvPermEquiv, bvEquivFun, hi, getElem_bvOfFn]

/-- A guess split into its low `a` bits and its high `b` bits. -/
def guessSplit (a b : Nat) (hab : a + b = 40) :
    GuessBits ≃ BitVec a × BitVec b :=
  (⟨fun v => v.cast hab.symm, fun v => v.cast hab, fun _ => by simp, fun _ => by simp⟩ :
    GuessBits ≃ BitVec (a + b)).trans (bvSplitEquiv a b)

lemma getLsbD_guessSplit_fst (a b : Nat) (hab : a + b = 40) (v : GuessBits) (i : Nat)
    (hi : i < a) : (guessSplit a b hab v).1.getLsbD i = v.getLsbD i := by
  simp [guessSplit, bvSplitEquiv_apply, hi]

lemma getLsbD_guessSplit_snd (a b : Nat) (hab : a + b = 40) (v : GuessBits) (i : Nat)
    (hi : i < b) : (guessSplit a b hab v).2.getLsbD i = v.getLsbD (a + i) := by
  simp [guessSplit, bvSplitEquiv_apply, hi, BitVec.getLsbD_eq_getElem (show a + i < 40 by omega)]

lemma getLsbD_guessSplit_symm (a b : Nat) (hab : a + b = 40) (x : BitVec a) (y : BitVec b)
    (k : Nat) (hk : k < 40) :
    ((guessSplit a b hab).symm (x, y)).getLsbD k =
      if k < a then x.getLsbD k else y.getLsbD (k - a) := by
  have h := (guessSplit a b hab).apply_symm_apply (x, y)
  split_ifs with hka
  · rw [← getLsbD_guessSplit_fst a b hab _ k hka, h]
  · rw [← Nat.add_sub_cancel' (Nat.le_of_not_lt hka)]
    rw [← getLsbD_guessSplit_snd a b hab _ (k - a) (by omega), h, Nat.add_sub_cancel_left]

/-! ## Mixed-Radix Unranking Plans

A `SplitPlan` describes an unranker in the shape all three decompositions share. The guess
index has radices `2 ^ b :: qs`: its top digit supplies `b` guess bits directly, and the
remaining digits feed the decoder circuit, which produces the other `a` bits. The bits are
then permuted and the shears undone. The unranker's function and its price are both read off
the one circuit, so the price cannot misdescribe what is computed. -/

public structure SplitPlan where
  a : Nat
  b : Nat
  hab : a + b = 40
  qs : List Nat
  steps : List ShearStep
  perm : Fin 40 ≃ Fin 40
  /-- Reads the observation bits and the digits for `qs`, and produces the low `a` bits. -/
  decode : LUTCircuit (128 + digitWidth qs) a

namespace SplitPlan

variable (P : SplitPlan)

public abbrev radices : List Nat := 2 ^ P.b :: P.qs

/-- The number of guesses: one per index. -/
public abbrev N : Nat := P.radices.prod

/-- The bijection from guesses to (decoded part, raw part). -/
public def equiv (out : TwoOutputs) : GuessBits ≃ BitVec P.a × BitVec P.b :=
  (applyShears P.steps out).trans ((bvPermEquiv P.perm).trans (guessSplit P.a P.b P.hab))

/-- The decoded part is the permuted, sheared guess, cut at `a`. -/
lemma getLsbD_equiv_fst (out : TwoOutputs) (w : GuessBits) (j : Nat) (hj : j < P.a) :
    (P.equiv out w).1.getLsbD j =
      (applyShears P.steps out w).getLsbD (P.perm ⟨j, by have := P.hab; omega⟩).1 := by
  simp only [equiv, Equiv.trans_apply]
  rw [getLsbD_guessSplit_fst _ _ _ _ j hj, getLsbD_bvPermEquiv]

/-- The decoder's output, read off its circuit. -/
public def decodeFn (out : TwoOutputs) (q : Fin P.qs.prod) : BitVec P.a :=
  bvOfFn (P.decode.eval affineLUTInterp (inputWires P.qs out q))

lemma getLsbD_decodeFn (out : TwoOutputs) (q : Fin P.qs.prod) (i : Nat) (hi : i < P.a) :
    (P.decodeFn out q).getLsbD i = P.decode.eval affineLUTInterp (inputWires P.qs out q) ⟨i, hi⟩ := by
  simp [decodeFn, hi, getElem_bvOfFn]

public def unrank (out : TwoOutputs) (g : Fin P.N) : GuessBits :=
  (P.equiv out).symm (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))

/-- The price: the decoder plus the shears. -/
@[expose] public def cost : Nat :=
  P.decode.program.cost affineLUTCost + (shearsInvCircuit P.steps).program.cost affineLUTCost

/-- Every guess whose decoded part the decoder can produce has an index. -/
public lemma unrank_surj (out : TwoOutputs) (w : GuessBits) (q : Fin P.qs.prod)
    (hq : P.decodeFn out q = (P.equiv out w).1) : ∃ g : Fin P.N, P.unrank out g = w := by
  let G : Fin (2 ^ P.b * P.qs.prod) := finProdFinEquiv ((P.equiv out w).2.toFin, q)
  have h1 : Fin.divNat (m := 2 ^ P.b) (n := P.qs.prod) G = (P.equiv out w).2.toFin :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((P.equiv out w).2.toFin, q))
  have h2 : Fin.modNat (m := 2 ^ P.b) (n := P.qs.prod) G = q :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((P.equiv out w).2.toFin, q))
  refine ⟨G, ?_⟩
  show (P.equiv out).symm (P.decodeFn out (Fin.modNat (m := 2 ^ P.b) (n := P.qs.prod) G),
    BitVec.ofFin (Fin.divNat (m := 2 ^ P.b) (n := P.qs.prod) G)) = w
  rw [h1, h2, hq, BitVec.ofFin_toFin, Prod.mk.eta, Equiv.symm_apply_apply]

/-- A verified unranker from the plan, given a validity predicate the decoder covers. -/
def toVerified (valid : TwoOutputs → GuessBits → Prop)
    (witness_valid : ∀ s, valid (From2NextLongs s) (tetraWitness s))
    (decode_surj : ∀ out w, valid out w → ∃ q, P.decodeFn out q = (P.equiv out w).1) :
    VerifiedUnrankerXoro tetraWitness P.N where
  valid := valid
  unrank := P.unrank
  witness_valid := witness_valid
  unrank_surj out w hw :=
    let ⟨q, hq⟩ := decode_surj out w hw
    P.unrank_surj out w q hq

/-- The simplest decoder: the digit wires are the decoded bits. -/
def wiredDecode (qs : List Nat) {a : Nat} (h : a = digitWidth qs) :
    LUTCircuit (128 + digitWidth qs) a :=
  Cslib.Circuits.Circuit.wiring _ fun j => Fin.natAdd 128 (j.cast h)

/-- With wired digits, the decoder reaches exactly the bit patterns that fit the radices. -/
lemma exists_decodeFn_wired (h : P.a = digitWidth P.qs) (hdec : P.decode = wiredDecode P.qs h)
    (out : TwoOutputs) (u : BitVec P.a) (hu : DigitsFit P.qs fun l => u.getLsbD l) :
    ∃ q, P.decodeFn out q = u := by
  obtain ⟨q, hq⟩ := exists_digitBits_eq P.qs _ hu
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  simp only [decodeFn, hdec, wiredDecode, getLsbD_bvOfFn, hi, ↓reduceDIte,
    Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_natAdd, hq]
  rfl

/-! ### The front circuit: decoder plus wiring -/

/-- Where the decoder's inputs sit among the plan's inputs: the `qs` digits follow the top
digit. -/
def decodeInputs : Fin (128 + digitWidth P.qs) → Fin (128 + digitWidth P.radices) :=
  Fin.addCases (Fin.castAdd _) fun l => Fin.natAdd 128 (Fin.natAdd (Nat.clog 2 (2 ^ P.b)) l)

lemma inputWires_comp_decodeInputs (out : TwoOutputs) (g : Fin P.N) :
    inputWires P.radices out g ∘ P.decodeInputs = inputWires P.qs out (Fin.modNat g) := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · simp [decodeInputs, inputWires]
  · simp only [Function.comp_apply, decodeInputs, Fin.addCases_right, inputWires_natAdd]
    exact (inputWires_natAdd P.radices out g _).trans (digitBits_cons_natAdd _ _ g j)

lemma clog_two_pow : Nat.clog 2 (2 ^ P.b) = P.b := Nat.clog_pow 2 P.b (by decide)

/-- The source of guess bit `k` before the permutation: decoder output `k` when `k < a`, and
otherwise bit `k - a` of the top digit. -/
def guessSource (k : Fin 40) : Fin ((128 + digitWidth P.radices) + P.a) :=
  if hk : k.val < P.a then ⟨128 + digitWidth P.radices + k, by omega⟩
  else ⟨128 + (k - P.a), by
    have := P.clog_two_pow; have := P.hab; simp only [digitWidth] at *; omega⟩

/-- Each state wire's source: an observation bit, or the source of its permuted guess bit. -/
def frontSelect (x : Fin 168) : Fin ((128 + digitWidth P.radices) + P.a) :=
  if hx : x.val < 128 then ⟨x.val, by omega⟩
  else P.guessSource (P.perm.symm ⟨x.val - 128, by omega⟩)

def front : LUTCircuit (128 + digitWidth P.radices) 168 :=
  (Cslib.Circuits.Circuit.wiring _ P.frontSelect).comp
    ((Cslib.Circuits.Circuit.wiring _ id).append (P.decode.mapInputs P.decodeInputs))

lemma front_bit (out : TwoOutputs) (g : Fin P.N) (k : Fin 40) :
    Fin.append (inputWires P.radices out g)
        (P.decode.eval affineLUTInterp (inputWires P.qs out (Fin.modNat g))) (P.guessSource k) =
      ((guessSplit P.a P.b P.hab).symm
        (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))).getLsbD k := by
  have hb := P.clog_two_pow
  have hab := P.hab
  rw [getLsbD_guessSplit_symm _ _ _ _ _ _ k.isLt, guessSource]
  by_cases hka : k.val < P.a
  · simp only [hka, ↓reduceDIte, ↓reduceIte]
    rw [append_val_ge _ _ _ _ (by omega)]
    simp only [decodeFn, getLsbD_bvOfFn, hka, ↓reduceDIte, Nat.add_sub_cancel_left]
  · simp only [hka, ↓reduceDIte, ↓reduceIte]
    rw [append_val_lt _ _ _ _ (by simp only [digitWidth] at *; omega)]
    unfold inputWires
    rw [append_val_ge _ _ _ _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    refine (digitBits_cons_castAdd (2 ^ P.b) P.qs g ⟨k - P.a, by omega⟩).trans ?_
    simp only [BitVec.getLsbD_ofFin]
    rfl

lemma eval_front (out : TwoOutputs) (g : Fin P.N) :
    P.front.eval affineLUTInterp (inputWires P.radices out g) =
      stateWires out ((bvPermEquiv P.perm).symm ((guessSplit P.a P.b P.hab).symm
        (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g)))) := by
  simp only [front, Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs, Function.comp_id,
    inputWires_comp_decodeInputs]
  funext x
  simp only [Function.comp_apply, frontSelect]
  by_cases hx : x.val < 128
  · simp only [hx, ↓reduceDIte]
    rw [append_val_lt _ _ _ _ (by omega)]
    have hx' : x = obsWire ⟨x.val, hx⟩ := Fin.ext rfl
    conv_rhs => rw [hx', stateWires_obs]
    exact append_val_lt _ _ _ _ hx
  · simp only [hx, ↓reduceDIte]
    have hx' : x = guessWire ⟨x.val - 128, by omega⟩ := Fin.ext (by simp; omega)
    conv_rhs => rw [hx', stateWires_guess, getLsbD_bvPermEquiv_symm _ _ _ (by omega)]
    exact P.front_bit out g _

lemma cost_front : P.front.program.cost affineLUTCost = P.decode.program.cost affineLUTCost := by
  simp only [front, Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
    Cslib.Circuits.Circuit.mapInputs_program, Cslib.Circuits.Program.cost_mapInputs,
    Cslib.Circuits.Circuit.cost_wiring, Nat.zero_add, Nat.add_zero]

/-- The plan's unranker is an affine+LUT circuit whose computed price is `P.cost`. -/
theorem fast : ConcreteUFastXoro P.cost P.N 40 P.unrank := by
  refine ⟨P.radices, rfl,
    ⟨(Cslib.Circuits.Circuit.wiring _ guessWire).comp ((shearsInvCircuit P.steps).comp P.front)⟩,
    ?_, fun out g => ?_⟩
  · simp only [AffineLUTSpec.gateCost, Cslib.Circuits.Circuit.cost_comp, cost_front]
    simp [cost]
  · simp only [AffineLUTSpec.eval, Cslib.Circuits.Circuit.eval_comp,
      Cslib.Circuits.Circuit.eval_wiring, eval_front, eval_shearsInvCircuit]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, Function.comp_apply, stateWires_guess]
    rfl

end SplitPlan

/-! ## Data-Driven Coupled Tetrahedron Certificates -/

lemma tetraCirc_of_guesses (p : List (Fin 768) → Bool)
    (h : p [1, 15, 17, 19, 51, 65, 100, 111, 143, 160, 161, 167, 177, 178, 192, 206, 208, 210, 232,
      233, 235, 250, 252, 268, 269, 270, 285, 302, 320, 334, 351, 367, 369, 526, 544, 594, 624,
      654, 671, 689] = true) : p tetraCirc.guesses = true :=
  tetraCirc_guesses ▸ h

structure TetPoint where
  u0 : Bool
  u1 : Bool
  u2 : Bool

def carryDots (rel : CarryRel 768) (x : BitVec xoroshiroSystem.nCols) : TetPoint :=
  let (r0, r1, r2) := carryShiftedRows rel
  ⟨gf2InnerProduct r0 x, gf2InnerProduct r1 x, gf2InnerProduct r2 x⟩

lemma carryDots_inTet (s : SeedPair) (rel : CarryRel 768) (hmem : rel ∈ xoroshiroSystem.carries) :
    let u := carryDots rel (xoroshiroModel.basisOf s)
    inTetrahedron u.u0 u.u1 u.u2 = true :=
  carryShiftedRows_inTetrahedron s rel hmem

lemma tetraWitness_eval (s : SeedPair) (a : AffineBit 40) (hc : a.const = false := by rfl) :
    a.eval (From2NextLongs s) (tetraWitness s) =
      gf2InnerProduct (affineToRowVec tetraCirc.guesses a) (xoroshiroModel.basisOf s) :=
  affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s a hc

def dot6 (m : BitVec 6) (u v : TetPoint) : Bool :=
  (m.getLsbD 0 && u.u0) ^^ (m.getLsbD 1 && u.u1) ^^ (m.getLsbD 2 && u.u2) ^^
  (m.getLsbD 3 && v.u0) ^^ (m.getLsbD 4 && v.u1) ^^ (m.getLsbD 5 && v.u2)

def combine6 (m : BitVec 6) (r1 r2 : CarryRel 768) : BitVec xoroshiroSystem.nCols :=
  let (u0, u1, u2) := carryShiftedRows r1
  let (v0, v1, v2) := carryShiftedRows r2
  (if m.getLsbD 0 then u0 else 0) ^^^ (if m.getLsbD 1 then u1 else 0) ^^^
  (if m.getLsbD 2 then u2 else 0) ^^^ (if m.getLsbD 3 then v0 else 0) ^^^
  (if m.getLsbD 4 then v1 else 0) ^^^ (if m.getLsbD 5 then v2 else 0)

lemma gf2Dot_combine6 (m : BitVec 6) (r1 r2 : CarryRel 768) (x : BitVec xoroshiroSystem.nCols) :
    gf2InnerProduct (combine6 m r1 r2) x = dot6 m (carryDots r1 x) (carryDots r2 x) := by
  have hite (b : Bool) (r : BitVec xoroshiroSystem.nCols) :
      gf2InnerProduct (if b then r else 0) x = (b && gf2InnerProduct r x) := by cases b <;> simp
  simp only [combine6, dot6, carryDots, gf2Dot_xor, hite]

public structure TripleCert where
  rel1 : CarryRel 768
  rel2 : CarryRel 768
  a1 : AffineBit 40
  a2 : AffineBit 40
  a3 : AffineBit 40
  n1 : Bool := false
  n2 : Bool := false
  n3 : Bool := false
  m1 : BitVec 6
  m2 : BitVec 6
  m3 : BitVec 6

public def TripleCert.check (gs : List (Fin 768)) (c : TripleCert) : Bool :=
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

lemma TripleCert.sound (c : TripleCert) (h : c.check tetraCirc.guesses = true) (s : SeedPair) :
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

/-! ## Generic Filter Unranker -/

def filterList {n : Nat} (p : BitVec n → Bool) : List (BitVec n) :=
  ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter p

def filterUnrank {n : Nat} (p : BitVec n → Bool) (i : Nat) : BitVec n :=
  (filterList p).getD i 0

lemma filterUnrank_surj {n M : Nat} (p : BitVec n → Bool) (hlen : (filterList p).length ≤ M)
    (u : BitVec n) (hu : p u = true) :
    ∃ i < M, filterUnrank p i = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (show u ∈ filterList p by
    simp only [filterList, List.mem_filter, List.mem_map, List.mem_range]
    exact ⟨⟨u.toNat, BitVec.isLt u, by simp⟩, hu⟩)
  exact ⟨k, Nat.lt_of_lt_of_le hk hlen, by simp [filterUnrank, List.getD_eq_getElem?_getD, hk, hget]⟩

/-! ## 3-Triangle Decomposition (`27 * 2^34`) -/

lemma satisfiesPolytope_tetraConstraints_iff (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔
      inTriangle ((mkBit 0x0001800000#40).eval out w) ((mkBit 0x0000080000#40).eval out w) = true ∧
      inTriangle ((mkBit 0x0003000000#40).eval out w) ((mkBit 0x0021000000#40).eval out w) = true ∧
      inTriangle ((mkBit 0x8000001000#40).eval out w)
        ((mkBit 0x0000001000#40 0x00000000000000000002000000000000#128).eval out w) = true := by
  simp only [satisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    TetrahedronConstraint.holds, mkBit]

def shears6 : List ShearStep :=
  [ { p := 23, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := 0x00000000000000000002000000000000#128 } ]

def perm6 : Fin 40 ≃ Fin 40 := permOfList (completePerm 40 [23, 19, 25, 29, 39, 12])

def valid6 (u : BitVec 6) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) && !(u.getLsbD 4 && u.getLsbD 5)

/-- Each pair of bits `valid6` constrains is one base-3 digit, so the decoder is pure wiring. -/
lemma valid6_digitsFit (u : BitVec 6) (hu : valid6 u = true) :
    DigitsFit [3, 3, 3] fun l => u.getLsbD l := by
  simp only [valid6, Bool.and_eq_true] at hu
  exact ⟨digitFit_three _ hu.1.1, digitFit_three _ hu.1.2, digitFit_three _ hu.2, trivial⟩

/-- The tri3 unranker: three base-3 digits wired onto the six constrained bits, 34 raw bits, and
the five shears of `shears6`. -/
def tri3Plan : SplitPlan where
  a := 6
  b := 34
  hab := rfl
  qs := [3, 3, 3]
  steps := shears6
  perm := perm6
  decode := SplitPlan.wiredDecode [3, 3, 3] (by decide)

def totalEquiv (out : TwoOutputs) : BitVec 40 ≃ BitVec 6 × BitVec 34 := tri3Plan.equiv out

lemma totalEquiv_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 6) :
    (totalEquiv out w).1.getLsbD j = (applyShears shears6 out w).getLsbD (perm6 ⟨j, by omega⟩).1 :=
  tri3Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesPolytope_iff_valid6 (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔ valid6 (totalEquiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [valid6, inTriangle, Bool.and_eq_true, Bool.not_eq_true', and_assoc,
    totalEquiv_coord]
  rw [eval_applyShears_eq shears6 (guessBit 23) (mkBit 0x0001800000#40),
    eval_applyShears_eq shears6 (guessBit 19) (mkBit 0x0000080000#40),
    eval_applyShears_eq shears6 (guessBit 25) (mkBit 0x0003000000#40),
    eval_applyShears_eq shears6 (guessBit 29) (mkBit 0x0021000000#40),
    eval_applyShears_eq shears6 (guessBit 39) (mkBit 0x8000001000#40),
    eval_applyShears_eq shears6 (guessBit 12)
      (mkBit 0x0000001000#40 0x00000000000000000002000000000000#128)]
  simp only [eval_guessBit]
  rfl

lemma tetraVolume_eq (out : TwoOutputs) :
    (Finset.univ.filter fun w : BitVec 40 => satisfiesPolytope tetraConstraints out w = true).card =
      27 * 2 ^ 34 := by
  calc
    _ = ((Finset.univ.filter fun u : BitVec 6 => valid6 u = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ 34)))).card :=
      Finset.card_equiv
        ((totalEquiv out).trans
          ((Equiv.refl _).prodCongr
            ⟨BitVec.toFin, BitVec.ofFin, fun _ => by simp, fun _ => by simp⟩))
        (by simp [satisfiesPolytope_iff_valid6])
    _ = (Finset.univ.filter fun u : BitVec 6 => valid6 u = true).card * 2 ^ 34 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = 27 * 2 ^ 34 := by
      rw [show (Finset.univ.filter fun u : BitVec 6 => valid6 u = true).card = 27 by decide]

lemma tetraWorstCaseVolume :
    ∀ out : TwoOutputs,
      (Finset.univ.filter fun w : BitVec 40 =>
        satisfiesPolytope tetraConstraints out w = true).card ≤ 27 * 2 ^ 34 :=
  fun out => (tetraVolume_eq out).le

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  ⟨40, tetraConstraints, 27 * 2 ^ 34, by decide, by decide, tetraWorstCaseVolume⟩

def tri3Unranker : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34) :=
  tri3Plan.toVerified (fun out w => satisfiesPolytope tetraConstraints out w = true)
    tetraRelaxationSoundness fun out w hw =>
      tri3Plan.exists_decodeFn_wired (by decide) rfl out _
        (valid6_digitsFit _ ((satisfiesPolytope_iff_valid6 out w).mp hw))

set_option maxRecDepth 100000 in
/-- The tri3 unranker costs 5 gates: one XOR per shear, and nothing for the wired digits. -/
lemma tri3Plan_cost : tri3Plan.cost = 5 := by decide

lemma tri3Unranker_fast : ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 tri3Unranker.unrank :=
  ConcreteUFast.mono (by rw [tri3Plan_cost]; decide) tri3Plan.fast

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
    tetraRelaxationSoundness, tetraWorstCaseVolume, fun _ _ => Iff.rfl,
    tri3Unranker_fast⟩

public theorem exists_unranker_tri3 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34),
      ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 U.unrank :=
  ⟨tri3Unranker, tri3Unranker_fast⟩

/-! ## 14-Bit Coupled Decomposition (`3969 * 2^26`) -/

def c9e0 : AffineBit 40 := mkBit 0x0000000000#40 0x00000000000000000000000000000001#128
def c9e1 : AffineBit 40 := mkBit 0x0010000002#40
def c9e2 : AffineBit 40 := mkBit 0x1000000027#40 0x00000000000200000000000000000002#128
def c9e3 : AffineBit 40 := mkBit 0x0010000004#40 0x00000000000300000000000000000000#128

def cert3 : TripleCert :=
  { rel1 := .carry3 268 12 76 267, rel2 := .carry3 413 332 29 412
    a1 := mkBit 0x0000040000#40
    a2 := mkBit 0x00001c0100#40 0x00000000400000000000000000000000#128
    a3 := mkBit 0x0000840000#40 0x00000000200000000000000000000000#128
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def cert5 : TripleCert :=
  { rel1 := .carry3 285 29 93 284, rel2 := .carry3 430 349 46 429
    a1 := mkBit 0x000000a001#40
    a2 := mkBit 0x008820a081#40 0x00008000000000000000000000000000#128
    a3 := mkBit 0x000400a001#40 0x00004000000000000000000000000000#128
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def SatisfiesDecomp38 (out : TwoOutputs) (w : BitVec 40) : Prop :=
  satisfiesPolytope tetraConstraints out w = true ∧
  inTriangle (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) (!(c9e3.eval out w)) = true ∧
  cert3.holds out w ∧ cert5.holds out w

set_option maxRecDepth 100000 in
lemma decomp38_sound : ∀ s : SeedPair, SatisfiesDecomp38 (From2NextLongs s) (tetraWitness s) := by
  let rel9a : CarryRel 768 := .carry3 400 383 16 399
  let rel9b : CarryRel 768 := .carry2 640 623 128
  let checkCoupledDecomp38 (gs : List (Fin 768)) : Bool :=
    hasCarry xoroshiroSystem.carries rel9a &&
    hasCarry xoroshiroSystem.carries rel9b &&
    (affineToRowVec gs c9e0 == combine6 0b011000#6 rel9a rel9b) &&
    (affineToRowVec gs c9e1 == combine6 0b110000#6 rel9a rel9b) &&
    (affineToRowVec gs c9e2 == combine6 0b010010#6 rel9a rel9b) &&
    (affineToRowVec gs c9e3 == combine6 0b000111#6 rel9a rel9b) &&
    cert3.check gs && cert5.check gs
  have hlaw : ∀ u0 u1 u2 v0 v1 v2 : Bool,
      inTetrahedron u0 u1 u2 = true → inTetrahedron v0 v1 v2 = true →
      let u : TetPoint := ⟨u0, u1, u2⟩
      let v : TetPoint := ⟨v0, v1, v2⟩
      ((dot6 0b010010#6 u v ^^ (dot6 0b011000#6 u v && dot6 0b110000#6 u v)) &&
       !(dot6 0b000111#6 u v)) = false := by decide
  have hchk := tetraCirc_of_guesses checkCoupledDecomp38 (by native_decide)
  simp only [checkCoupledDecomp38, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨h9a, h9b, he90, he91, he92, he93, hc3, hc5⟩
  intro s
  refine ⟨tetraRelaxationSoundness s, ?_, cert3.sound hc3 s, cert5.sound hc5 s⟩
  simp only [inTriangle, Bool.not_eq_true', tetraWitness_eval s c9e0, tetraWitness_eval s c9e1,
    tetraWitness_eval s c9e2, tetraWitness_eval s c9e3, he90, he91, he92, he93, gf2Dot_combine6]
  exact hlaw _ _ _ _ _ _
    (carryDots_inTet s rel9a (hasCarry_eq_true.mp h9a))
    (carryDots_inTet s rel9b (hasCarry_eq_true.mp h9b))

/-- The coupled shears. The `p := 36` step is gated by observation bit 0 (the value of `c9e0`):
when that bit is set, the step also adds guess bits 1 and 28. -/
def shears38 : List ShearStep :=
  -- phi5
  [ { p := 31, mask := 0x000820a081#40, obsMask := cert5.a2.obsMask }
  , { p := 26, mask := 0x000000a001#40, obsMask := cert5.a3.obsMask }
  , { p := 13, mask := 0x0000008001#40 }
  -- phi9
  , { p := 36, mask := 0x0000000027#40, obsMask := c9e2.obsMask
      condObs := some 0, condMask := 0x0010000002#40 }
  , { p := 28, mask := 0x0000000004#40, obsMask := c9e3.obsMask, const := true }
  -- phi3
  , { p := 8,  mask := 0x00001c0000#40, obsMask := cert3.a2.obsMask }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 24, mask := 0x0000800000#40 }
  , { p := 23, mask := 0x0000040000#40, obsMask := cert3.a3.obsMask }
  -- phi241
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := 0x00000000000000000002000000000000#128 } ]

/-- The coupled shears with the gate fixed to `b`: purely affine steps. -/
def shears38At (b : Bool) : List ShearStep := shears38.map (·.specialize b)

def phiEquiv38 (out : TwoOutputs) : BitVec 40 ≃ BitVec 40 :=
  applyShears shears38 out

lemma c9e0_eval (out : TwoOutputs) (w : BitVec 40) : c9e0.eval out w = (packOut2 out).getLsbD 0 := by
  rw [show c9e0 = obsBit 0 from AffineBit.eq_of_fields, eval_obsBit]
  rfl

/-- Fixing the gate to its actual value, `c9e0`, does not change the shears. -/
lemma phiEquiv38_eq (out : TwoOutputs) :
    phiEquiv38 out = applyShears (shears38At (c9e0.eval out 0)) out := by
  refine applyShears_specialize _ _ _ fun s hs => ?_
  simp only [shears38, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr rfl
    | exact .inl (by rw [c9e0_eval]; rfl)

lemma phiEquiv38_lin (a target : AffineBit 40)
    (h : ∀ b : Bool, pullbackShears (shears38At b) a = target := by
      rintro (_ | _) <;> exact AffineBit.eq_of_fields)
    (out : TwoOutputs) (w : BitVec 40) :
    target.eval out w = a.eval out (phiEquiv38 out w) := by
  rw [phiEquiv38_eq, eval_applyShears (shears38At _) (condMask_specialize shears38 _), h]

lemma phiEquiv38_bit36 (out : TwoOutputs) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 36 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
  have h36 : (phiEquiv38 out w).getLsbD 36 = (guessBit 36).eval out (phiEquiv38 out w) :=
    (eval_guessBit 36 out _).symm
  rw [h36, phiEquiv38_eq, eval_applyShears (shears38At _) (condMask_specialize shears38 _),
    show c9e0.eval out w = c9e0.eval out 0 by rw [c9e0_eval, c9e0_eval]]
  cases c9e0.eval out 0
  · simp [show pullbackShears (shears38At false) (guessBit 36) = c9e2 from AffineBit.eq_of_fields]
  · simp [show pullbackShears (shears38At true) (guessBit 36) = c9e2 ^^^ c9e1 from
      AffineBit.eq_of_fields, AffineBit.eval_xor]

def perm14 : Fin 40 ≃ Fin 40 :=
  permOfList (completePerm 40 [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26])

/-- The coupled14 unranker: four base-3 and two base-7 digits wired onto the fourteen
constrained bits, 26 raw bits, and the gated shears. -/
def coupled14Plan : SplitPlan where
  a := 14
  b := 26
  hab := rfl
  qs := [3, 3, 3, 3, 7, 7]
  steps := shears38
  perm := perm14
  decode := SplitPlan.wiredDecode [3, 3, 3, 3, 7, 7] (by decide)

def totalEquiv38 (out : TwoOutputs) : BitVec 40 ≃ BitVec 14 × BitVec 26 := coupled14Plan.equiv out

def valid14 (u : BitVec 14) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) &&
  !(u.getLsbD 4 && u.getLsbD 5) && !(u.getLsbD 6 && u.getLsbD 7) &&
  !(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10) && !(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13)

lemma totalEquiv38_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 14) :
    (totalEquiv38 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm14 ⟨j, by omega⟩).1 :=
  coupled14Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesDecomp38_iff_valid14 (out : TwoOutputs) (w : BitVec 40) :
    SatisfiesDecomp38 out w ↔ valid14 (totalEquiv38 out w).1 = true := by
  rw [SatisfiesDecomp38, satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [valid14, TripleCert.holds, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc, totalEquiv38_coord]
  rw [phiEquiv38_lin (guessBit 24) (mkBit 0x0001800000#40),
    phiEquiv38_lin (guessBit 19) (mkBit 0x0000080000#40),
    phiEquiv38_lin (guessBit 25) (mkBit 0x0003000000#40),
    phiEquiv38_lin (guessBit 29) (mkBit 0x0021000000#40),
    phiEquiv38_lin (guessBit 39) (mkBit 0x8000001000#40),
    phiEquiv38_lin (guessBit 12) (mkBit 0x0000001000#40 0x00000000000000000002000000000000#128),
    ← phiEquiv38_bit36, ← eval_negBit c9e3, phiEquiv38_lin (guessBit 28) (negBit c9e3),
    phiEquiv38_lin (guessBit 18) cert3.a1, phiEquiv38_lin (guessBit 8) cert3.a2,
    phiEquiv38_lin (guessBit 23) cert3.a3, phiEquiv38_lin (guessBit 13) cert5.a1,
    phiEquiv38_lin (guessBit 31) cert5.a2, phiEquiv38_lin (guessBit 26) cert5.a3]
  simp only [eval_guessBit, cert3, cert5, Bool.xor_false]
  rfl

/-- Each block `valid14` constrains is one digit: four pairs in base 3, two triples in base 7. -/
lemma valid14_digitsFit (u : BitVec 14) (hu : valid14 u = true) :
    DigitsFit [3, 3, 3, 3, 7, 7] fun l => u.getLsbD l := by
  simp only [valid14, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hu
  exact ⟨digitFit_three _ h0, digitFit_three _ h1, digitFit_three _ h2, digitFit_three _ h3,
    digitFit_seven _ h4, digitFit_seven _ h5, trivial⟩

set_option maxRecDepth 100000 in
/-- The coupled14 unranker's price: the gated shears, and nothing for the wired digits. -/
lemma coupled14Plan_cost : coupled14Plan.cost = 38 := by decide

public theorem exists_unranker_coupled14 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (3969 * 2 ^ 26),
      ConcreteUFastXoro 38 (3969 * 2 ^ 26) 40 U.unrank :=
  ⟨coupled14Plan.toVerified SatisfiesDecomp38 decomp38_sound fun out w hw =>
      coupled14Plan.exists_decodeFn_wired (by decide) rfl out _
        (valid14_digitsFit _ ((satisfiesDecomp38_iff_valid14 out w).mp hw)),
    coupled14Plan_cost ▸ coupled14Plan.fast⟩

/-! ## 18-Bit Coupled Decomposition (`27 * 1311 * 2^22`) -/

def pb38 (a : AffineBit 40) : AffineBit 40 := pullbackShears (shears38At false) a

lemma pb38_eval (a : AffineBit 40)
    (h : pullbackShears (shears38At true) a = pullbackShears (shears38At false) a)
    (out : TwoOutputs) (w : BitVec 40) :
    (pb38 a).eval out w = a.eval out (phiEquiv38 out w) :=
  phiEquiv38_lin a (pb38 a) (fun | false => rfl | true => h) out w

def certs148 : List TripleCert :=
  let rel3b : CarryRel 768 := .carry3 413 332 29 412
  let rel5a : CarryRel 768 := .carry3 285 29 93 284
  let rel142 : CarryRel 768 := .carry3 526 142 206 525
  let rel206 : CarryRel 768 := .carry3 654 637 142 653
  let c5 := pb38 (guessBit 13)
  let c6 := pb38 (guessBit 15 ^^^ guessBit 33)
  [ { rel1 := rel5a,  rel2 := rel3b,  a1 := c5, a2 := pb38 (guessBit 8 ^^^ guessBit 23 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110), a3 := pb38 (guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110), n1 := true, m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel5a,  rel2 := rel142, a1 := c6, a2 := c5, a3 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 33 ^^^ obsBit 110), n2 := true, m1 := 0b010000#6, m2 := 0b000011#6, m3 := 0b001001#6 }
  , { rel1 := rel5a,  rel2 := rel206, a1 := c5, a2 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 37 ^^^ obsBit 110), a3 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 14 ^^^ obsBit 110), n1 := true, m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel3b,  rel2 := rel142, a1 := c6, a2 := pb38 (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 33 ^^^ obsBit 93), a3 := pb38 (guessBit 29 ^^^ guessBit 33 ^^^ obsBit 93), m1 := 0b010000#6, m2 := 0b001010#6, m3 := 0b001101#6 }
  , { rel1 := rel3b,  rel2 := rel206, a1 := pb38 (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 37 ^^^ obsBit 93), a2 := pb38 (guessBit 37 ^^^ obsBit 14), a3 := pb38 (guessBit 29 ^^^ guessBit 37 ^^^ obsBit 93), n2 := true, m1 := 0b010010#6, m2 := 0b111000#6, m3 := 0b010101#6 }
  , { rel1 := rel142, rel2 := rel206, a1 := c6, a2 := pb38 (guessBit 33 ^^^ guessBit 37), a3 := pb38 (guessBit 33 ^^^ obsBit 14), m1 := 0b000010#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel142, rel2 := .carry3 671 590 159 670, a1 := c6, a2 := pb38 (guessBit 38 ^^^ obsBit 31), a3 := pb38 (guessBit 15 ^^^ guessBit 38), n2 := true, m1 := 0b000010#6, m2 := 0b111000#6, m3 := 0b001101#6 } ]

lemma decomp148_sound :
    ∀ s : SeedPair,
      SatisfiesDecomp38 (From2NextLongs s) (tetraWitness s) ∧
      ∀ c ∈ certs148, c.holds (From2NextLongs s) (tetraWitness s) :=
  have hvalid := tetraCirc_of_guesses (fun gs => certs148.all (·.check gs)) (by native_decide)
  fun s => ⟨decomp38_sound s, fun c hc => c.sound (List.all_eq_true.mp hvalid c hc) s⟩

def obs4 (out : TwoOutputs) : BitVec 4 :=
  let p := packOut2 out
  BitVec.ofBoolListLE [p.getLsbD 93, p.getLsbD 110, p.getLsbD 14, p.getLsbD 31]

def perm18 : Fin 40 ≃ Fin 40 :=
  permOfList (completePerm 40
    [24, 19, 39, 12, 36, 28, 25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38])


def comp2Valid (o : BitVec 4) (u : BitVec 12) : Bool :=
  let v25 := u.getLsbD 0;  let v29 := u.getLsbD 1;  let v18 := u.getLsbD 2;  let v8  := u.getLsbD 3
  let v23 := u.getLsbD 4;  let v13 := u.getLsbD 5;  let v31 := u.getLsbD 6;  let v26 := u.getLsbD 7
  let v15 := u.getLsbD 8;  let v33 := u.getLsbD 9;  let v37 := u.getLsbD 10; let v38 := u.getLsbD 11
  let o93 := o.getLsbD 0;  let o110 := o.getLsbD 1; let o14 := o.getLsbD 2;  let o31 := o.getLsbD 3
  !(v25 && v29) &&
  !(v18 && v8 && v23) &&
  !(v13 && v31 && v26) &&
  !(!v13 && (v8 ^^ v23 ^^ v13 ^^ v26 ^^ o93 ^^ o110) && (v13 ^^ v26 ^^ o93 ^^ o110)) &&
  !((v15 ^^ v33) && !v13 && (v29 ^^ v13 ^^ v26 ^^ v33 ^^ o110)) &&
  !(!v13 && (v29 ^^ v13 ^^ v26 ^^ v37 ^^ o110) && (v29 ^^ v13 ^^ v26 ^^ o14 ^^ o110)) &&
  !((v15 ^^ v33) && (v29 ^^ v8 ^^ v23 ^^ v33 ^^ o93) && (v29 ^^ v33 ^^ o93)) &&
  !((v29 ^^ v8 ^^ v23 ^^ v37 ^^ o93) && !(v37 ^^ o14) && (v29 ^^ v37 ^^ o93)) &&
  !((v15 ^^ v33) && (v33 ^^ v37) && (v33 ^^ o14)) &&
  !((v15 ^^ v33) && !(v38 ^^ o31) && (v15 ^^ v38))

/-! ### The coupled18 decoder

The first six decoded bits are three base-3 digits, wired as in tri3. The other twelve depend on
four observation bits, so they come from lookup tables: row `o + 16 d` of table `j` holds bit `j`
of the `d`-th completion valid for observation bits `o`. -/

/-- The valid completions for each value of the four observation bits, computed once. -/
def comp2Lists : List (List (BitVec 12)) :=
  (List.range 16).map fun o => filterList (comp2Valid (BitVec.ofNat 4 o))

lemma comp2Lists_getD (o : BitVec 4) (d : Nat) :
    (comp2Lists.getD o.toNat []).getD d 0 = filterUnrank (comp2Valid o) d := by
  simp [comp2Lists, filterUnrank, List.getD_eq_getElem?_getD, o.isLt]

def comp2Table (j : Fin 12) : BitVec (2 ^ 15) :=
  bvOfFn fun idx => ((comp2Lists.getD (idx.val % 16) []).getD (idx.val / 16) 0).getLsbD j

lemma digitWidth18 : digitWidth [3, 3, 3, 1311] = 17 := by decide

/-- The observation bits `obs4` reads. -/
def obs4Wire (i : Fin 4) : Fin 128 := ⟨[93, 110, 14, 31].getD i.val 0, by revert i; decide⟩

/-- The table inputs: the four observation bits, then the eleven bits of the base-1311 digit. -/
def sel18 (i : Fin 15) : Fin (128 + digitWidth [3, 3, 3, 1311]) :=
  if h : i.val < 4 then Fin.castAdd _ (obs4Wire ⟨i, h⟩)
  else Fin.natAdd 128 ⟨6 + (i.val - 4), by rw [digitWidth18]; omega⟩

def decode18 : LUTCircuit (128 + digitWidth [3, 3, 3, 1311]) (6 + 12) :=
  (Cslib.Circuits.Circuit.wiring _ fun j : Fin 6 =>
      Fin.natAdd 128 ⟨j, by rw [digitWidth18]; omega⟩).append
    (lutLayer sel18 12 comp2Table)

/-- The coupled18 unranker: digits `[3, 3, 3, 1311]` decoded by `decode18`, 22 raw bits, and the
gated shears. -/
def coupled18Plan : SplitPlan where
  a := 18
  b := 22
  hab := rfl
  qs := [3, 3, 3, 1311]
  steps := shears38
  perm := perm18
  decode := decode18

def totalEquiv148 (out : TwoOutputs) : BitVec 40 ≃ BitVec 18 × BitVec 22 := coupled18Plan.equiv out

lemma totalEquiv148_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 18) :
    (totalEquiv148 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm18 ⟨j, by omega⟩).1 :=
  coupled18Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesDecomp148_iff (out : TwoOutputs) (w : BitVec 40) :
    (SatisfiesDecomp38 out w ∧ ∀ c ∈ certs148, c.holds out w) ↔
      valid6 ((totalEquiv148 out w).1.extractLsb' 0 6) = true ∧
      comp2Valid (obs4 out) ((totalEquiv148 out w).1.extractLsb' 6 12) = true := by
  rw [satisfiesDecomp38_iff_valid14]
  simp (disch := decide) only [valid14, certs148, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, TripleCert.holds, valid6, comp2Valid, Bool.and_eq_true,
    Bool.not_eq_true', Bool.xor_false, Bool.xor_true, and_assoc, obs4, BitVec.getLsbD_ofBoolListLE,
    BitVec.getLsbD_extractLsb', totalEquiv38_coord, totalEquiv148_coord]
  simp (disch := exact AffineBit.eq_of_fields) only [pb38_eval]
  simp only [AffineBit.eval_xor, eval_guessBit, eval_obsBit, Bool.xor_assoc]
  exact ⟨fun ⟨h01, h23, h45, h67, rest⟩ => ⟨h01, h45, h67, h23, rest⟩,
         fun ⟨h01, h45, h67, h23, rest⟩ => ⟨h01, h23, h45, h67, rest⟩⟩

/-- Bit `k` of the table row read for an index is observation bit `k` for `k < 4`, then bit
`k - 4` of the base-1311 digit. -/
lemma bitsToNat_sel18 (out : TwoOutputs) (q : Fin [3, 3, 3, 1311].prod) (d : Nat) (hd : d < 2 ^ 11)
    (hq : ∀ l : Fin (digitWidth [3, 3, 3, 1311]), 6 ≤ l.val →
      digitBits [3, 3, 3, 1311] q l = d.testBit (l.val - 6)) :
    bitsToNat (inputWires [3, 3, 3, 1311] out q ∘ sel18) = (obs4 out).toNat + 16 * d := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_bitsToNat, show (obs4 out).toNat + 16 * d = 2 ^ 4 * d + (obs4 out).toNat by omega,
    Nat.testBit_two_pow_mul_add _ (obs4 out).isLt]
  by_cases hk4 : k < 4
  · simp only [show k < 15 by omega, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18]
    unfold inputWires
    rw [Fin.append_left, BitVec.testBit_toNat]
    change (packOut2 out).getLsbD (obs4Wire ⟨k, hk4⟩).val = (obs4 out).getLsbD k
    simp only [obs4, BitVec.getLsbD_ofBoolListLE]
    interval_cases k <;> rfl
  · by_cases hk : k < 15
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18, inputWires_natAdd]
      rw [hq _ (by simp)]
      congr 1
      show 6 + (k - 4) - 6 = k - 4
      omega
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Every bit pattern the coupled18 polytope allows is decoded from some index. -/
lemma decode18_surj (hlen : ∀ o : BitVec 4, (filterList (comp2Valid o)).length ≤ 1311)
    (out : TwoOutputs) (u : BitVec 18) (h6 : valid6 (u.extractLsb' 0 6) = true)
    (h12 : comp2Valid (obs4 out) (u.extractLsb' 6 12) = true) :
    ∃ q, coupled18Plan.decodeFn out q = u := by
  obtain ⟨d, hd, hdu⟩ := filterUnrank_surj _ (hlen (obs4 out)) _ h12
  set v := u.extractLsb' 0 6 with hv
  let t : Fin (digitWidth [3, 3, 3, 1311]) → Bool := fun l =>
    if l.val < 6 then v.getLsbD l else d.testBit (l.val - 6)
  have hlast : (bvOfFn fun i : Fin (Nat.clog 2 1311) =>
      t (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ i))))).toNat = d := by
    have h11 : Nat.clog 2 1311 = 11 := by decide
    have hc3 : Nat.clog 2 3 = 2 := by decide
    have hbits : (bvOfFn fun i : Fin (Nat.clog 2 1311) =>
        t (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ i))))) = BitVec.ofNat _ d :=
      BitVec.eq_of_getLsbD_eq fun i hi => by
        simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, t, BitVec.getLsbD_ofNat, decide_true,
          Bool.true_and, Fin.natAdd, Fin.castAdd, Fin.castLE, hc3]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 2 + (2 + (2 + i)) - 6 = i by omega]
    rw [hbits, BitVec.toNat_ofNat, h11, Nat.mod_eq_of_lt (by omega)]
  simp only [valid6, Bool.and_eq_true] at h6
  have ht : DigitsFit [3, 3, 3, 1311] t :=
    ⟨digitFit_three _ h6.1.1, digitFit_three _ h6.1.2, digitFit_three _ h6.2,
      by rw [hlast]; exact hd, trivial⟩
  obtain ⟨q, hq⟩ := exists_digitBits_eq _ t ht
  have hidx := bitsToNat_sel18 out q d (by omega) fun l hl => by
    rw [hq]; simp [t, show ¬l.val < 6 by omega]
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  have hi18 : i < 18 := hi
  refine (SplitPlan.getLsbD_decodeFn _ _ _ _ hi).trans ?_
  simp only [coupled18Plan, decode18, Cslib.Circuits.Circuit.eval_append,
    Cslib.Circuits.Circuit.eval_wiring]
  by_cases hi6 : i < 6
  · refine (append_val_lt _ _ i (by omega) hi6).trans ?_
    simp only [Function.comp_apply, inputWires_natAdd, hq, t, hi6, ↓reduceIte, hv,
      BitVec.getLsbD_extractLsb']
    simp
  · refine (append_val_ge _ _ i (by omega) (by omega)).trans ?_
    rw [eval_lutLayer, hidx]
    simp only [comp2Table, getLsbD_bvOfFn,
      show (obs4 out).toNat + 16 * d < 2 ^ 15 by have := (obs4 out).isLt; omega, ↓reduceDIte]
    rw [show ((obs4 out).toNat + 16 * d) % 16 = (obs4 out).toNat by omega,
      show ((obs4 out).toNat + 16 * d) / 16 = d by omega, comp2Lists_getD, hdu,
      BitVec.getLsbD_extractLsb']
    simp [show i - 6 < 12 by omega, show 6 + (i - 6) = i by omega]

/-- The coupled18 unranker's price: the 38-gate shears plus the twelve lookup tables, each priced
by its mux expansion. -/
lemma coupled18Plan_cost : coupled18Plan.cost = 142855 := by native_decide

public theorem exists_unranker_coupled18 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 1311 * 2 ^ 22),
      ConcreteUFastXoro 142855 (27 * 1311 * 2 ^ 22) 40 U.unrank :=
  have hlen : ∀ i : Fin 16, (filterList (comp2Valid (BitVec.ofFin i))).length ≤ 1311 := by
    native_decide
  ⟨coupled18Plan.toVerified
      (fun out w => SatisfiesDecomp38 out w ∧ ∀ c ∈ certs148, c.holds out w)
      decomp148_sound fun out w hw => by
        obtain ⟨hu6, hu12⟩ := (satisfiesDecomp148_iff out w).mp hw
        exact decode18_surj (fun o => by simpa using hlen o.toFin) out _ hu6 hu12,
    coupled18Plan_cost ▸ coupled18Plan.fast⟩
