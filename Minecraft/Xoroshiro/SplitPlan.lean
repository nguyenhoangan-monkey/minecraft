module

public import Minecraft.Xoroshiro.Tetrahedron
import Mathlib.Tactic.Lemma

public abbrev GuessBits := BitVec 40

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

public abbrev obsWire (i : Fin 128) : Fin 168 := Fin.castAdd 40 i
public abbrev guessWire (j : Fin 40) : Fin 168 := Fin.natAdd 128 j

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

@[expose] public def maskTermsBelow {n : Nat} (m : BitVec n) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => (if m.getLsbD k then [⟨k, hk⟩] else []) ++ maskTermsBelow m k (by omega)

@[expose] public def maskTerms {n : Nat} (m : BitVec n) : List (Fin n) :=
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

public structure ShearStep where
  p : Fin 40
  form : AffineBit 40
  hzero : form.guessMask.getLsbD p.1 = false := by decide
  condObs : Option (Fin 128) := none
  condMask : GuessBits := 0#40
  hcond : condMask.getLsbD p.1 = false := by decide

@[expose] public def shearPivot (p : Fin 40) (a : AffineBit 40) : ShearStep where
  p := p
  form := a.clearPivot p
  hzero := a.getLsbD_clearPivot p
  hcond := by simp

@[expose] public def ShearStep.condBit (st : ShearStep) (out : TwoOutputs) : Bool :=
  match st.condObs with
  | none => false
  | some i => (packOut2 out).getLsbD i.1

def ShearStep.effectiveMask (st : ShearStep) (out : TwoOutputs) : GuessBits :=
  st.form.guessMask ^^^ (if st.condBit out then st.condMask else 0#40)

def ShearStep.offset (st : ShearStep) (out : TwoOutputs) : Bool :=
  st.form.eval out 0#40

public lemma ShearStep.getLsbD_xor_condMask (st : ShearStep) (b : Bool) :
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

@[expose] public def ShearStep.formWires (st : ShearStep) : List (Fin 168) :=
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

@[expose] public def ShearStep.affineCircuit (st : ShearStep) : LUTCircuit 168 168 :=
  if st.form.const then
    (xorConstInto true (guessWire st.p)).comp (xorList st.formWires (guessWire st.p))
  else
    xorList st.formWires (guessWire st.p)

@[expose] public def ShearStep.circuit (st : ShearStep) : LUTCircuit 168 168 :=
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
  · rw [Cslib.Circuits.Circuit.eval_comp, hEvalTerms, eval_xorConstInto, hTermsParity]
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

public def ShearStep.equiv (st : ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits where
  toFun := st.shear out
  invFun := st.shear out
  left_inv := st.shear_involutive out
  right_inv := st.shear_involutive out

@[expose] public def ShearStep.specialize (st : ShearStep) (b : Bool) : ShearStep where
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

@[expose] public def ShearStep.pullback (st : ShearStep) (a : AffineBit 40) : AffineBit 40 :=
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

public def applyShears (steps : List ShearStep) (out : TwoOutputs) : GuessBits ≃ GuessBits :=
  steps.foldr (fun s e => (s.equiv out).trans e) (Equiv.refl _)

@[expose] public def pullbackShears (steps : List ShearStep) (a : AffineBit 40) : AffineBit 40 :=
  steps.foldr ShearStep.pullback a

public lemma eval_applyShears (steps : List ShearStep) (hc : ∀ s ∈ steps, s.condMask = 0#40)
    (a : AffineBit 40) (out : TwoOutputs) (w : GuessBits) :
    a.eval out (applyShears steps out w) = (pullbackShears steps a).eval out w := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, pullbackShears, List.foldr_cons, Equiv.trans_apply] at ih ⊢
    rw [ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)), s.eval_equiv (hc s List.mem_cons_self)]

public lemma target_eval_eq_eval_applyShears (steps : List ShearStep) (a target : AffineBit 40)
    (h : pullbackShears steps a = target := by exact AffineBit.eq_of_fields)
    (hc : ∀ s ∈ steps, s.condMask = 0#40 := by decide)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears steps out w) := by
  rw [eval_applyShears steps hc, h]

public lemma applyShears_specialize (steps : List ShearStep) (out : TwoOutputs) (b : Bool)
    (hb : ∀ s ∈ steps, s.condBit out = b ∨ s.condMask = 0#40) :
    applyShears steps out = applyShears (steps.map (·.specialize b)) out := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShears, List.map_cons, List.foldr_cons] at ih ⊢
    rw [s.equiv_eq_specialize out (hb s List.mem_cons_self),
      ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))]

public lemma condMask_eq_zero_of_map_specialize (steps : List ShearStep) (b : Bool) :
    ∀ s ∈ steps.map (·.specialize b), s.condMask = 0#40 :=
  List.forall_mem_map.mpr fun _ _ => rfl

@[expose] public def applyShearsInvCircuit : List ShearStep → LUTCircuit 168 168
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

def bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) : BitVec n ≃ BitVec n where
  toFun v := bvOfFn fun i => v.getLsbD (σ i).val
  invFun v := bvOfFn fun i => v.getLsbD (σ.symm i).val
  left_inv v := BitVec.eq_of_getLsbD_eq fun i hi => by simp [getElem_bvOfFn, hi]
  right_inv v := BitVec.eq_of_getLsbD_eq fun i hi => by simp [getElem_bvOfFn, hi]

lemma getLsbD_bvPermEquiv {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat) (hi : i < n) :
    (bvPermEquiv σ v).getLsbD i = v.getLsbD (σ ⟨i, hi⟩).val := by
  simp [bvPermEquiv, hi, getElem_bvOfFn]

lemma getLsbD_bvPermEquiv_symm {n : Nat} (σ : Fin n ≃ Fin n) (v : BitVec n) (i : Nat)
    (hi : i < n) : ((bvPermEquiv σ).symm v).getLsbD i = v.getLsbD (σ.symm ⟨i, hi⟩).val := by
  simp [bvPermEquiv, hi, getElem_bvOfFn]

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

public structure SplitPlan where
  decodedWidth : Nat
  rawWidth : Nat
  width_sum : decodedWidth + rawWidth = 40
  tailRadices : List Nat
  steps : List ShearStep
  perm : Fin 40 ≃ Fin 40
  decode : LUTCircuit (128 + digitWidth tailRadices) decodedWidth

variable (P : SplitPlan)

section Unranking

public abbrev SplitPlan.radices : List Nat := 2 ^ P.rawWidth :: P.tailRadices

public abbrev SplitPlan.N : Nat := P.radices.prod

public def SplitPlan.equiv (out : TwoOutputs) :
    GuessBits ≃ BitVec P.decodedWidth × BitVec P.rawWidth :=
  (applyShears P.steps out).trans ((bvPermEquiv P.perm).trans
    (guessSplit P.decodedWidth P.rawWidth P.width_sum))

public lemma SplitPlan.getLsbD_equiv_fst (out : TwoOutputs) (w : GuessBits) (j : Nat)
    (hj : j < P.decodedWidth) :
    (P.equiv out w).1.getLsbD j =
      (applyShears P.steps out w).getLsbD
        (P.perm ⟨j, by have := P.width_sum; omega⟩).val := by
  simp only [SplitPlan.equiv, Equiv.trans_apply]
  rw [getLsbD_guessSplit_fst _ _ _ _ j hj, getLsbD_bvPermEquiv]

public def SplitPlan.decodeFn (out : TwoOutputs) (q : Fin P.tailRadices.prod) :
    BitVec P.decodedWidth :=
  bvOfFn (P.decode.eval affineLUTInterp (inputWires P.tailRadices out q))

public lemma SplitPlan.getLsbD_decodeFn (out : TwoOutputs) (q : Fin P.tailRadices.prod) (i : Nat)
    (hi : i < P.decodedWidth) :
    (P.decodeFn out q).getLsbD i =
      P.decode.eval affineLUTInterp (inputWires P.tailRadices out q) ⟨i, hi⟩ := by
  simp [SplitPlan.decodeFn, hi, getElem_bvOfFn]

public def SplitPlan.unrank (out : TwoOutputs) (g : Fin P.N) : GuessBits :=
  (P.equiv out).symm (P.decodeFn out (Fin.modNat g), BitVec.ofFin (Fin.divNat g))

@[expose] public def SplitPlan.cost : Nat :=
  P.decode.program.cost affineLUTCost + (applyShearsInvCircuit P.steps).program.cost affineLUTCost

public lemma SplitPlan.unrank_surj (out : TwoOutputs) (w : GuessBits) (q : Fin P.tailRadices.prod)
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

@[expose] public def SplitPlan.toVerified (valid : TwoOutputs → GuessBits → Prop)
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

@[expose] public def SplitPlan.wiredDecode (tailRadices : List Nat) {a : Nat}
    (h : a = digitWidth tailRadices) :
    LUTCircuit (128 + digitWidth tailRadices) a :=
  Cslib.Circuits.Circuit.wiring _ fun j => Fin.natAdd 128 (j.cast h)

public lemma SplitPlan.exists_decodeFn_wired (h : P.decodedWidth = digitWidth P.tailRadices)
    (hdec : P.decode = SplitPlan.wiredDecode P.tailRadices h)
    (out : TwoOutputs) (u : BitVec P.decodedWidth)
    (hu : DigitsFit P.tailRadices fun l => u.getLsbD l) :
    ∃ q, P.decodeFn out q = u := by
  obtain ⟨q, hdigits⟩ := exists_digitBits_eq P.tailRadices (fun l => u.getLsbD l) hu
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  simp only [SplitPlan.decodeFn, hdec, SplitPlan.wiredDecode, getLsbD_bvOfFn, hi, ↓reduceDIte,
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
    simp only [SplitPlan.decodeFn, getLsbD_bvOfFn, hka, ↓reduceDIte, Nat.add_sub_cancel_left]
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

public theorem SplitPlan.concreteUFast : ConcreteUFastXoro P.cost P.N 40 P.unrank := by
  let invShears : LUTCircuit (128 + digitWidth P.radices) 168 :=
    (applyShearsInvCircuit P.steps).comp P.stateWiresCircuit
  let extractGuesses : LUTCircuit 168 40 := Cslib.Circuits.Circuit.wiring _ guessWire
  refine ⟨P.radices, rfl, ⟨extractGuesses.comp invShears⟩, ?_, fun out g => ?_⟩
  · simp only [AffineLUTSpec.gateCost, extractGuesses, invShears,
      Cslib.Circuits.Circuit.cost_comp, SplitPlan.cost_stateWiresCircuit]
    simp [SplitPlan.cost]
  · simp only [AffineLUTSpec.eval, extractGuesses, invShears,
      Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
      SplitPlan.eval_stateWiresCircuit, eval_applyShearsInvCircuit]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, Function.comp_apply, stateWires_guess]
    rfl

end SplitPlanSpec
