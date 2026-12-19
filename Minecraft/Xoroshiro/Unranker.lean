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

@[expose] public def shearBitFun (p : Fin 40) (mask : GuessBits) (c : Bool) (w : GuessBits) : GuessBits :=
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

@[expose] public def stateWires (out : TwoOutputs) (v : GuessBits) : Fin 168 → Bool :=
  Fin.append (fun i : Fin 128 => (packOut2 out).getLsbD i.1) (fun j : Fin 40 => v.getLsbD j.1)

@[simp] public lemma stateWires_obs (out : TwoOutputs) (v : GuessBits) (i : Fin 128) :
    stateWires out v (obsWire i) = (packOut2 out).getLsbD i.1 :=
  Fin.append_left _ _ i

@[simp] public lemma stateWires_guess (out : TwoOutputs) (v : GuessBits) (j : Fin 40) :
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
@[expose] public def effMask (st : ShearStep) (out : TwoOutputs) : GuessBits :=
  st.mask ^^^ (if st.gate out then st.condMask else 0#40)

/-- The observation's contribution to the flip. -/
@[expose] public def offset (st : ShearStep) (out : TwoOutputs) : Bool :=
  gf2InnerProduct st.obsMask (packOut2 out) ^^ st.const

lemma effMask_hzero (st : ShearStep) (out : TwoOutputs) :
    (st.effMask out).getLsbD st.p.1 = false := by
  unfold effMask
  rw [BitVec.getLsbD_xor, st.hzero]
  split_ifs
  · rw [st.hcond]; rfl
  · simp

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
  refine ⟨fun i _ h => ?_, fun j hj h => ?_⟩
  · simp [Fin.ext_iff] at h; omega
  · have hjp : j = st.p := by simpa [Fin.ext_iff] using h
    have := getLsbD_of_mem_maskTerms hj
    rw [hjp, st.hzero] at this
    exact Bool.false_ne_true this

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
    simp only [Function.update_self, Function.update_idem, stateWires_guess, hpar, hc]
    congr 1
    generalize gf2InnerProduct st.obsMask (packOut2 out) = a
    generalize gf2InnerProduct st.mask v = b
    generalize v.getLsbD st.p.1 = c
    revert a b c; decide
  · rw [hx, hpar]
    simp only [stateWires_guess, hc, Bool.xor_false]
    congr 1
    generalize gf2InnerProduct st.obsMask (packOut2 out) = a
    generalize gf2InnerProduct st.mask v = b
    generalize v.getLsbD st.p.1 = c
    revert a b c; decide

/-- The step's circuit flips bit `p` of the guess exactly as `shearBitFun` describes. -/
public lemma eval_circuit (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.circuit.eval affineLUTInterp (stateWires out v) =
      stateWires out (shearBitFun st.p (st.effMask out) (st.offset out) v) := by
  rw [stateWires_shearBitFun, gf2Dot_effMask]
  unfold circuit
  split
  · rename_i i c cs hi hcs
    have hne : ∀ j ∈ c :: cs, j ≠ st.p := fun j hj h => by
      have := getLsbD_of_mem_maskTerms (hcs ▸ hj)
      rw [h, st.hcond] at this
      exact Bool.false_ne_true this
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
      generalize (packOut2 out).getLsbD i.1 = a
      generalize v.getLsbD st.p.1 = b
      generalize gf2InnerProduct st.mask v = d
      generalize (v.getLsbD c.1 ^^ parity (fun j => v.getLsbD j.1) cs) = e
      generalize st.offset out = f
      revert a b d e f; decide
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
@[expose] public def apply (st : ShearStep) (out : TwoOutputs) (v : GuessBits) : GuessBits :=
  bvOfFn fun j => st.circuit.eval affineLUTInterp (stateWires out v) (guessWire j)

public lemma apply_eq (st : ShearStep) (out : TwoOutputs) (v : GuessBits) :
    st.apply out v = shearBitFun st.p (st.effMask out) (st.offset out) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [apply, eval_circuit, hj]

public def equiv (st : ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  ⟨st.apply out, st.apply out,
    fun w => by rw [apply_eq, apply_eq]; exact shearBitFun_invol _ _ _ (st.effMask_hzero out) w,
    fun w => by rw [apply_eq, apply_eq]; exact shearBitFun_invol _ _ _ (st.effMask_hzero out) w⟩

/-- The purely affine step that agrees with `st` when its gate reads `b`. -/
@[expose] public def specialize (st : ShearStep) (b : Bool) : ShearStep where
  p := st.p
  mask := st.mask ^^^ (if b then st.condMask else 0#40)
  obsMask := st.obsMask
  const := st.const
  hzero := by
    rw [BitVec.getLsbD_xor, st.hzero]
    split_ifs
    · rw [st.hcond]; rfl
    · simp
  hcond := by simp

lemma gate_specialize (st : ShearStep) (b : Bool) (out : TwoOutputs) :
    (st.specialize b).gate out = false := rfl

/-- Specializing at the gate's actual value changes nothing; neither does specializing a step
whose gated term is empty. -/
public lemma equiv_eq_specialize (st : ShearStep) (out : TwoOutputs) {b : Bool}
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

@[expose] public def pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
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

public def applyShears (steps : List ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

@[expose] public def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

/-- Pulling an affine bit back through ungated steps; gated steps are first specialized. -/
public lemma eval_applyShears (steps : List ShearStep) (hc : ∀ s ∈ steps, s.condMask = 0#40)
    (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, Equiv.trans_apply,
      ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)), s.eval_equiv (hc s List.mem_cons_self)]

public lemma eval_applyShears_eq (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (hc : ∀ s ∈ steps, s.condMask = 0#40 := by decide)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears steps hc, h]

/-- Specializing every step at the gate's value leaves the composite unchanged, as long as
each step either is gated by that value or has no gated term. -/
public lemma applyShears_specialize (steps : List ShearStep) (out : TwoOutputs) (b : Bool)
    (hb : ∀ s ∈ steps, s.gate out = b ∨ s.condMask = 0#40) :
    applyShears steps out = applyShears (steps.map (·.specialize b)) out := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, List.map_cons, List.foldr_cons] at ih ⊢
    rw [s.equiv_eq_specialize out (hb s List.mem_cons_self),
      ih fun t ht => hb t (List.mem_cons_of_mem _ ht)]

/-- After specializing, no step has a gated term. -/
public lemma condMask_specialize (steps : List ShearStep) (b : Bool) :
    ∀ s ∈ steps.map (·.specialize b), s.condMask = 0#40 := by
  simp only [List.mem_map]
  rintro _ ⟨s, _, rfl⟩
  rfl

/-- Undo a list of shears: since each step is an involution, apply them in reverse order. -/
@[expose] public def shearsInvCircuit : List ShearStep → LUTCircuit 168 168
  | [] => Cslib.Circuits.Circuit.wiring _ id
  | s :: ss => s.circuit.comp (shearsInvCircuit ss)

public lemma eval_shearsInvCircuit (steps : List ShearStep) (out : TwoOutputs) (v : GuessBits) :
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

public lemma cost_shearsInvCircuit (steps : List ShearStep) :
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

/-! ## Splitting a guess -/

@[simp]
public lemma getLsbD_bvPermEquiv_symm {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat)
    (hi : i < n) : ((bvPermEquiv σ).symm v).getLsbD i = v.getLsbD (σ.symm ⟨i, hi⟩).1 := by
  simp [bvPermEquiv, hi]

/-- A guess split into its low `a` bits and its high `b` bits. -/
@[expose] public def guessSplit (a b : Nat) (hab : a + b = 40) :
    GuessBits ≃ BitVec a × BitVec b :=
  (⟨fun v => v.cast hab.symm, fun v => v.cast hab, fun _ => by simp, fun _ => by simp⟩ :
    GuessBits ≃ BitVec (a + b)).trans (bvSplitEquiv a b)

public lemma getLsbD_guessSplit_fst (a b : Nat) (hab : a + b = 40) (v : GuessBits) (i : Nat)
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
@[expose] public def equiv (out : TwoOutputs) : GuessBits ≃ BitVec P.a × BitVec P.b :=
  (applyShears P.steps out).trans ((bvPermEquiv P.perm).trans (guessSplit P.a P.b P.hab))

/-- The decoded part is the permuted, sheared guess, cut at `a`. -/
public lemma getLsbD_equiv_fst (out : TwoOutputs) (w : GuessBits) (j : Nat) (hj : j < P.a) :
    (P.equiv out w).1.getLsbD j =
      (applyShears P.steps out w).getLsbD (P.perm ⟨j, by have := P.hab; omega⟩).1 := by
  simp only [equiv, Equiv.trans_apply]
  rw [getLsbD_guessSplit_fst _ _ _ _ j hj, getLsbD_bvPermEquiv]

/-- The decoder's output, read off its circuit. -/
@[expose] public def decodeFn (out : TwoOutputs) (q : Fin P.qs.prod) : BitVec P.a :=
  bvOfFn (P.decode.eval affineLUTInterp (inputWires P.qs out q))

@[expose] public def unrank (out : TwoOutputs) (g : Fin P.N) : GuessBits :=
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
@[expose] public def toVerified (valid : TwoOutputs → GuessBits → Prop)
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
@[expose] public def wiredDecode (qs : List Nat) {a : Nat} (h : a = digitWidth qs) :
    LUTCircuit (128 + digitWidth qs) a :=
  Cslib.Circuits.Circuit.wiring _ fun j => Fin.natAdd 128 (j.cast h)

/-- With wired digits, the decoder reaches exactly the bit patterns that fit the radices. -/
public lemma exists_decodeFn_wired (h : P.a = digitWidth P.qs) (hdec : P.decode = wiredDecode P.qs h)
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
@[expose] public def decodeInputs : Fin (128 + digitWidth P.qs) → Fin (128 + digitWidth P.radices) :=
  Fin.addCases (Fin.castAdd _) fun l => Fin.natAdd 128 (Fin.natAdd (Nat.clog 2 (2 ^ P.b)) l)

lemma inputWires_comp_decodeInputs (out : TwoOutputs) (g : Fin P.N) :
    inputWires P.radices out g ∘ P.decodeInputs = inputWires P.qs out (Fin.modNat g) := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · simp [decodeInputs, inputWires]
  · simp only [Function.comp_apply, decodeInputs, Fin.addCases_right, inputWires_natAdd]
    exact (inputWires_natAdd P.radices out g _).trans (digitBits_cons_natAdd _ _ g j)

lemma clog_two_pow : Nat.clog 2 (2 ^ P.b) = P.b := Nat.clog_pow 2 P.b (by decide)

/-- Each state wire's source: an observation bit, a decoder output, or a top-digit bit. -/
@[expose] public def frontSelect (x : Fin 168) : Fin ((128 + digitWidth P.radices) + P.a) :=
  if hx : x.val < 128 then ⟨x.val, by omega⟩
  else
    let k := (P.perm.symm ⟨x.val - 128, by omega⟩).val
    if hk : k < P.a then ⟨128 + digitWidth P.radices + k, by omega⟩
    else ⟨128 + (k - P.a), by
      have := P.clog_two_pow; have := P.hab
      have : k < 40 := (P.perm.symm _).isLt
      simp only [digitWidth] at *; omega⟩

@[expose] public def front : LUTCircuit (128 + digitWidth P.radices) 168 :=
  (Cslib.Circuits.Circuit.wiring _ P.frontSelect).comp
    ((Cslib.Circuits.Circuit.wiring _ id).append (P.decode.mapInputs P.decodeInputs))

/-- Guess bit `k` (before the permutation) comes from the decoder when `k < a`, and otherwise
from the top digit's bit `k - a`. -/
lemma front_bit (out : TwoOutputs) (g : Fin P.N) (k : Fin 40) :
    Fin.append (inputWires P.radices out g)
        (P.decode.eval affineLUTInterp (inputWires P.qs out (Fin.modNat g)))
        (if hk : k.val < P.a then ⟨128 + digitWidth P.radices + k, by omega⟩
          else ⟨128 + (k - P.a), by
            have := P.clog_two_pow; have := P.hab; simp only [digitWidth] at *; omega⟩) =
      ((guessSplit P.a P.b P.hab).symm
        (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))).getLsbD k := by
  have hb := P.clog_two_pow
  have hab := P.hab
  rw [getLsbD_guessSplit_symm _ _ _ _ _ _ k.isLt]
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
public theorem fast : ConcreteUFastXoro P.cost P.N 40 P.unrank := by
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
