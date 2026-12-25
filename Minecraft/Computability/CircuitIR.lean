module

public import Minecraft.Computability.Unranker
import Batteries.Data.BitVec.Lemmas
import Minecraft.Computability.WordSynthesis
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

variable {nRows nCols : Nat}

public theorem toNat_ofFnLE_eq {n d : Nat} (f : Fin n → Bool) (hf : ∀ i, f i = d.testBit i.val)
    (hd : d < 2 ^ n) : (BitVec.ofFnLE f).toNat = d := by
  have hb : BitVec.ofFnLE f = BitVec.ofNat n d := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte, hf, BitVec.getLsbD_ofNat, decide_true,
      Bool.true_and]
  rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

theorem getLsbD_or_twoPow {n : Nat} (m : BitVec n) (r : Fin n) (j : Nat) :
    (m ||| BitVec.twoPow n r.val).getLsbD j = (m.getLsbD j || decide (r.val = j)) := by
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, r.isLt]

@[expose] public def gf2DotAux {m : Nat} : Nat → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

@[expose] public def gf2InnerProduct {m : Nat} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

@[simp] public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
    gf2InnerProduct (0#m) v = false := by
  suffices ∀ k, gf2DotAux k (0#m) v = false from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih]

public theorem gf2Dot_xor {m : Nat} (u w v : BitVec m) :
    gf2InnerProduct (u ^^^ w) v = Bool.xor (gf2InnerProduct u v) (gf2InnerProduct w v) := by
  suffices ∀ k, gf2DotAux k (u ^^^ w) v = Bool.xor (gf2DotAux k u v) (gf2DotAux k w v) from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
    exact (by decide : ∀ a b c d e : Bool,
      Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
        Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _

public theorem gf2Dot_unit {n : Nat} (v : BitVec n) (idx : Fin n) :
    gf2InnerProduct (BitVec.twoPow n idx.val) v = v.getLsbD idx.val := by
  suffices ∀ k ≤ n, gf2DotAux k (BitVec.twoPow n idx.val) v =
      if idx.val < k then v.getLsbD idx.val else false by
    exact (this n (Nat.le_refl n)).trans (ite_eq_left idx.isLt)
  intro k
  induction k with
  | zero => intro _; simp [gf2DotAux]
  | succ k ih =>
    intro hk
    have hbit : (BitVec.twoPow n idx.val).getLsbD k = decide (idx.val = k) := by
      simp [show k < n by omega]
      exact eq_comm
    simp only [gf2DotAux, ih (by omega), hbit]
    by_cases h' : idx.val = k
    · rw [h']; simp
    · simp [h', show idx.val < k + 1 ↔ idx.val < k by omega]

theorem gf2Dot_comm {n : Nat} (a b : BitVec n) :
    gf2InnerProduct a b = gf2InnerProduct b a := by
  suffices h : ∀ k, gf2DotAux k a b = gf2DotAux k b a from h n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [gf2DotAux, ih, Bool.and_comm]

public theorem gf2Dot_xor_right {n : Nat} (m a b : BitVec n) :
    gf2InnerProduct m (a ^^^ b) = (gf2InnerProduct m a ^^ gf2InnerProduct m b) := by
  rw [gf2Dot_comm, gf2Dot_xor, gf2Dot_comm a, gf2Dot_comm b]

public theorem gf2Dot_unit_right {n : Nat} (m : BitVec n) (i : Fin n) :
    gf2InnerProduct m (BitVec.twoPow n i.val) = m.getLsbD i.val := by
  rw [gf2Dot_comm, gf2Dot_unit _ i]

@[simp] public theorem gf2Dot_zero_right {n : Nat} (m : BitVec n) :
    gf2InnerProduct m 0#n = false := by
  rw [gf2Dot_comm, gf2Dot_zero]

@[expose] public def majCarry (x y cin : Bool) : Bool :=
  (x && y) || (cin && Bool.xor x y)

public inductive CarryRel (nRows : Nat) where
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

@[expose] public def CarryRel.holds (trace : Fin nRows → Bool) :
    CarryRel nRows → Prop
  | .carry2 dst x y     => trace dst = (trace x && trace y)
  | .carry3 dst x y cin => trace dst = majCarry (trace x) (trace y) (trace cin)

@[expose] public def hasCarry (cs : List (CarryRel nRows))
    (rel : CarryRel nRows) : Bool :=
  cs.contains rel

@[simp] public theorem hasCarry_eq_true {cs : List (CarryRel nRows)}
    {rel : CarryRel nRows} :
    hasCarry cs rel = true ↔ rel ∈ cs :=
  List.contains_iff_mem

public structure ArxGf2System (nRows nCols : Nat) where
  rows    : Vector (BitVec nCols) nRows
  carries : List (CarryRel nRows)
  obs     : List (Fin nRows)
  targets : List (Fin nRows)
deriving Repr

@[expose] public def ArxGf2System.row
    (sys : ArxGf2System nRows nCols) (r : Fin nRows) : BitVec nCols :=
  sys.rows[r]

@[expose] public def ArxGf2System.evalRow
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols) (r : Fin nRows) : Bool :=
  gf2InnerProduct (sys.row r) basis

public inductive CircuitStep (nRows : Nat) where
  | xor    (dst : Fin nRows) (srcs : List (Fin nRows))
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

public structure Circuit (nRows : Nat) where
  guesses : List (Fin nRows)
  steps   : List (CircuitStep nRows)
deriving Repr

def loadBitsGo {α : Type} (getBit : Nat → α) :
    List (Fin nRows) → Nat → Vector α nRows → Vector α nRows
  | [], _, st => st
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (st.set r.val (getBit i) r.isLt)

@[expose] public def CircuitStep.dst : CircuitStep nRows → Fin nRows
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def CircuitStep.inputs : CircuitStep nRows → List (Fin nRows)
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

def CircuitStep.value (get : Fin nRows → Bool) :
    CircuitStep nRows → Bool
  | .xor _ srcs => srcs.foldl (fun acc r => Bool.xor acc (get r)) false
  | .carry2 _ x y => get x && get y
  | .carry3 _ x y cin => majCarry (get x) (get y) (get cin)

@[expose] public def CircuitStep.justified
    (sys : ArxGf2System nRows nCols) : CircuitStep nRows → Bool
  | .xor dst srcs       => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#nCols) == sys.row dst
  | .carry2 dst x y     => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

def evalStep (st : Vector Bool nRows)
    (s : CircuitStep nRows) : Vector Bool nRows :=
  st.set s.dst.val (s.value fun r => st[r]) s.dst.isLt

def Circuit.evalState
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (obsBit : Nat → Bool) (guessBit : Nat → Bool) : Vector Bool nRows :=
  let st0 := Vector.replicate nRows false
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  c.steps.foldl evalStep st2

public def packTrace (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) : BitVec rs.length :=
  BitVec.ofFnLE fun i => trace rs[i]

public def Circuit.evalBool
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packTrace (fun r => st[r]) sys.targets

theorem packTrace_agree (f g : Fin nRows → Bool) (rs : List (Fin nRows))
    (h : ∀ r ∈ rs, f r = g r) :
    packTrace f rs = packTrace g rs :=
  congrArg BitVec.ofFnLE (funext fun i => h _ (List.getElem_mem i.isLt))

public theorem getLsbD_packTrace (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  rw [packTrace, BitVec.getLsbD_ofFnLE]
  simp [hj]

@[expose] public def maskOfList (n : Nat) : List (Fin n) → BitVec n
  | []      => 0#n
  | r :: rs => BitVec.twoPow n r.val ||| maskOfList n rs

@[expose] public def checkStep
    (sys : ArxGf2System nRows nCols) (k : BitVec nRows)
    (s : CircuitStep nRows) : Option (BitVec nRows) :=
  if s.inputs.all (fun r => k.getLsbD r.val) && s.justified sys then
    some (k ||| BitVec.twoPow nRows s.dst.val)
  else
    none

@[expose] public def checkSteps
    (sys : ArxGf2System nRows nCols) (k : BitVec nRows) :
    List (CircuitStep nRows) → Option (BitVec nRows)
  | []      => some k
  | s :: ss =>
    match checkStep sys k s with
    | none    => none
    | some k' => checkSteps sys k' ss

@[expose] public def Circuit.check
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows) : Bool :=
  let init := maskOfList nRows sys.obs ||| maskOfList nRows c.guesses
  match checkSteps sys init c.steps with
  | none    => false
  | some k3 => sys.targets.all (fun r => k3.getLsbD r.val)

def traceAgreesOnKnown {n : Nat} (trace : Fin n → Bool) (st : Vector Bool n)
    (k : BitVec n) : Prop :=
  ∀ r : Fin n, k.getLsbD r.val = true → st[r] = trace r

theorem agrees_setAt {n : Nat} {trace : Fin n → Bool} {st : Vector Bool n}
    {k : BitVec n} {r : Fin n} {v : Bool}
    (hagree : traceAgreesOnKnown trace st k) (hval : v = trace r) :
    traceAgreesOnKnown trace (st.set r.val v r.isLt) (k ||| BitVec.twoPow n r.val) := by
  intro j hj
  rw [getLsbD_or_twoPow k r j.val] at hj
  by_cases h : r = j
  · subst h; simp [hval]
  · have hne : r.val ≠ j.val := fun heq => h (Fin.ext heq)
    simp only [hne, decide_false, Bool.or_false] at hj
    simpa [hne, Ne.symm hne] using hagree j hj

theorem loadBitsGo_agrees {n : Nat} (trace : Fin n → Bool) (getBit : Nat → Bool)
    (rs : List (Fin n)) (i : Nat) (st : Vector Bool n) (k : BitVec n)
    (hagree : traceAgreesOnKnown trace st k)
    (hsrc : ∀ j (hj : j < rs.length), getBit (i + j) = trace rs[j]) :
    traceAgreesOnKnown trace (loadBitsGo getBit rs i st) (k ||| maskOfList n rs) := by
  induction rs generalizing i st k with
  | nil => simpa [loadBitsGo, maskOfList] using hagree
  | cons r rs ih =>
    have hhead : getBit i = trace r := by
      simpa using hsrc 0 (Nat.zero_lt_succ _)
    have htail : ∀ j (hj : j < rs.length), getBit (i + 1 + j) = trace rs[j] := fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsrc (j + 1) (Nat.succ_lt_succ hj)
    rw [loadBitsGo, maskOfList, ← BitVec.or_assoc]
    exact ih (i + 1) _ _ (agrees_setAt hagree hhead) htail

theorem CircuitStep.value_congr (s : CircuitStep nRows)
    {get₁ get₂ : Fin nRows → Bool}
    (h : ∀ r ∈ s.inputs, get₁ r = get₂ r) : s.value get₁ = s.value get₂ := by
  cases s with
  | xor _ srcs => exact List.foldl_rel (r := Eq) rfl fun r hr _ _ hacc => by rw [hacc, h r hr]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp_all [CircuitStep.inputs, CircuitStep.value]

theorem CircuitStep.value_trace
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (s : CircuitStep nRows) (hjust : s.justified sys = true) :
    s.value (sys.evalRow basis) = sys.evalRow basis s.dst := by
  cases s with
  | xor dst srcs =>
    simp only [CircuitStep.justified, beq_iff_eq] at hjust
    have hfold :
        srcs.foldl (fun b r => Bool.xor b (sys.evalRow basis r)) (gf2InnerProduct (0#nCols) basis) =
          gf2InnerProduct (srcs.foldl (fun v r => v ^^^ sys.row r) (0#nCols)) basis :=
      List.foldl_hom (gf2InnerProduct · basis) fun v r => (gf2Dot_xor v (sys.row r) basis).symm
    simpa [CircuitStep.value, CircuitStep.dst, ArxGf2System.evalRow, gf2Dot_zero, hjust] using hfold
  | carry2 dst x y | carry3 dst x y cin =>
    simpa [CircuitStep.value, CircuitStep.dst, CarryRel.holds] using
      (hcarries _ (hasCarry_eq_true.mp hjust)).symm

public theorem checkStep_eq_some_iff
    {sys : ArxGf2System nRows nCols} {k k' : BitVec nRows}
    {s : CircuitStep nRows} :
    checkStep sys k s = some k' ↔
      (∀ r ∈ s.inputs, k.getLsbD r.val = true) ∧
      s.justified sys = true ∧ k ||| BitVec.twoPow nRows s.dst.val = k' := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem evalStep_agrees
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Vector Bool nRows) (k k' : BitVec nRows) (s : CircuitStep nRows)
    (hagree : traceAgreesOnKnown (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    traceAgreesOnKnown (sys.evalRow basis) (evalStep st s) k' := by
  obtain ⟨hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hcheck
  exact agrees_setAt hagree
    ((s.value_congr fun r hr => hagree r (hinputs r hr)).trans
      (s.value_trace sys basis hcarries hjust))

theorem checkSteps_agrees
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List (CircuitStep nRows)) (st : Vector Bool nRows)
    (k k' : BitVec nRows)
    (hagree : traceAgreesOnKnown (sys.evalRow basis) st k)
    (hcheck : checkSteps sys k steps = some k') :
    traceAgreesOnKnown (sys.evalRow basis) (steps.foldl evalStep st) k' := by
  induction steps generalizing st k with
  | nil => cases hcheck; exact hagree
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k1 =>
      exact ih _ k1 (evalStep_agrees sys basis hcarries st k k1 s hagree hstep)
        (by simpa [hstep] using hcheck)

public theorem Circuit.check_eq_true_iff
    {sys : ArxGf2System nRows nCols} {c : Circuit nRows} :
    c.check sys = true ↔
      ∃ k3,
        checkSteps sys (maskOfList nRows sys.obs ||| maskOfList nRows c.guesses)
          c.steps = some k3 ∧
        ∀ t ∈ sys.targets, k3.getLsbD t.val = true := by
  simp only [Circuit.check]; split <;> simp [*]

theorem Circuit.check_sound
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (hcheck : c.check sys = true)
    (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis)) :
    let trace := sys.evalRow basis
    c.evalBool sys (packTrace trace sys.obs) (packTrace trace c.guesses) =
      packTrace trace sys.targets := by
  intro trace
  obtain ⟨k3, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  have ha0 : traceAgreesOnKnown trace (Vector.replicate nRows false) (0#nRows) :=
    fun _ hr => by simp at hr
  have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
    sys.obs 0 _ (0#nRows) ha0 fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj
  rw [BitVec.zero_or] at ha1
  have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
    c.guesses 0 _ _ ha1 fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj
  have ha3 := checkSteps_agrees sys basis hcarries c.steps _ _ k3 ha2 h3
  rw [Circuit.evalBool]
  exact packTrace_agree _ trace sys.targets fun r hr => ha3 r (htargets r hr)

@[expose] public def CircuitStep.gateCost : CircuitStep nRows → Nat
  | .xor _ [] => 1
  | .xor _ (_ :: srcs) => srcs.length
  | .carry2 .. => 1
  | .carry3 .. => 4

@[expose] public def Circuit.gateCost (c : Circuit nRows) : Nat :=
  (c.steps.map CircuitStep.gateCost).sum

section Compile

variable {n : Nat}

theorem synth_foldl_xor {S : Set ((Fin n → Bool) → Bool)}
    (get : Fin nRows → (Fin n → Bool) → Bool) :
    ∀ (rs : List (Fin nRows)) {acc : (Fin n → Bool) → Bool}, acc ∈ S → (∀ r ∈ rs, get r ∈ S) →
      Synthesis gf2Interp S {fun x => rs.foldl (fun b r => b ^^ get r x) (acc x)} rs.length
  | [], _, hacc, _ => Synthesis.of_mem hacc
  | r :: rs, acc, hacc, hrs => by
    have h₁ := synth_xor_mem hacc (hrs r List.mem_cons_self)
    have h₂ := synth_foldl_xor get rs (acc := fun x => acc x ^^ get r x)
      (Set.mem_union_right _ (Set.mem_singleton _)) fun r' hr' =>
        Set.mem_union_left _ (hrs r' (List.mem_cons_of_mem r hr'))
    exact (h₁.trans h₂).mono subset_rfl subset_rfl (by simp only [List.length_cons]; omega)

theorem CircuitStep.synth_value {S : Set ((Fin n → Bool) → Bool)}
    (get : Fin nRows → (Fin n → Bool) → Bool) (s : CircuitStep nRows)
    (h : ∀ r ∈ s.inputs, get r ∈ S) :
    Synthesis gf2Interp S {fun x => s.value fun r => get r x} s.gateCost := by
  cases s with
  | xor dst srcs =>
    cases srcs with
    | nil =>
      simpa [CircuitStep.value, CircuitStep.gateCost, gf2Interp] using
        Synthesis.gate (I := gf2Interp) (s := S) (Gf2Op.const false) (fun i => i.elim0)
          (fun i => i.elim0)
    | cons a srcs =>
      have hin : ∀ r ∈ a :: srcs, get r ∈ S := h
      simpa [CircuitStep.value, CircuitStep.gateCost] using
        synth_foldl_xor get srcs (hin a List.mem_cons_self)
          fun r hr => hin r (List.mem_cons_of_mem a hr)
  | carry2 dst a b =>
    have hin : ∀ r ∈ [a, b], get r ∈ S := h
    simpa [CircuitStep.value, CircuitStep.gateCost] using
      synth_and_mem (hin a (by simp)) (hin b (by simp))
  | carry3 dst a b c =>
    have hin : ∀ r ∈ [a, b, c], get r ∈ S := h
    have ha := hin a (by simp)
    have hb := hin b (by simp)
    have hc := hin c (by simp)
    have hmaj : ∀ u v w : Bool, majCarry u v w = ((u && v) ^^ (w && (u ^^ v))) := by decide
    have h₄ := synth_xor (synth_and_mem ha hb) (synth_and (Synthesis.of_mem hc) (synth_xor_mem ha hb))
    simpa [CircuitStep.value, CircuitStep.gateCost, hmaj] using h₄

def RowsIn (S : Set ((Fin n → Bool) → Bool)) (st : (Fin n → Bool) → Vector Bool nRows)
    (k : BitVec nRows) : Prop :=
  ∀ r : Fin nRows, k.getLsbD r.val = true → (fun x => (st x)[r]) ∈ S

theorem RowsIn.mono {S S' : Set ((Fin n → Bool) → Bool)} {st : (Fin n → Bool) → Vector Bool nRows}
    {k : BitVec nRows} (h : RowsIn S st k) (hS : S ⊆ S') : RowsIn S' st k :=
  fun r hr => hS (h r hr)

theorem RowsIn.set {S : Set ((Fin n → Bool) → Bool)} {st : (Fin n → Bool) → Vector Bool nRows}
    {k : BitVec nRows} (h : RowsIn S st k) (r : Fin nRows) {v : (Fin n → Bool) → Bool}
    (hv : v ∈ S) :
    RowsIn S (fun x => (st x).set r.val (v x) r.isLt) (k ||| BitVec.twoPow nRows r.val) := by
  intro j hj
  rw [getLsbD_or_twoPow k r j.val] at hj
  by_cases hrj : r = j
  · subst hrj
    simpa using hv
  · have hne : r.val ≠ j.val := fun e => hrj (Fin.ext e)
    simp only [hne, decide_false, Bool.or_false] at hj
    simpa [Vector.getElem_set_ne _ _ hne] using h j hj

theorem RowsIn.loadBits {S : Set ((Fin n → Bool) → Bool)} (getBit : (Fin n → Bool) → Nat → Bool)
    (rs : List (Fin nRows)) (i : Nat) {st : (Fin n → Bool) → Vector Bool nRows} {k : BitVec nRows}
    (h : RowsIn S st k) (hbits : ∀ j < rs.length, (fun x => getBit x (i + j)) ∈ S) :
    RowsIn S (fun x => loadBitsGo (getBit x) rs i (st x)) (k ||| maskOfList nRows rs) := by
  induction rs generalizing i st k with
  | nil => simpa [loadBitsGo, maskOfList] using h
  | cons r rs ih =>
    have hhead : (fun x => getBit x i) ∈ S := by simpa using hbits 0 (Nat.zero_lt_succ _)
    have htail : ∀ j < rs.length, (fun x => getBit x (i + 1 + j)) ∈ S := fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hbits (j + 1) (Nat.succ_lt_succ hj)
    rw [maskOfList, ← BitVec.or_assoc]
    exact ih (i + 1) (h.set r hhead) htail

theorem synth_checkSteps (sys : ArxGf2System nRows nCols) :
    ∀ (steps : List (CircuitStep nRows)) {S : Set ((Fin n → Bool) → Bool)}
      {st : (Fin n → Bool) → Vector Bool nRows} {k k' : BitVec nRows},
      RowsIn S st k → checkSteps sys k steps = some k' →
      ∃ T, Synthesis gf2Interp S T (steps.map CircuitStep.gateCost).sum ∧
        RowsIn (S ∪ T) (fun x => steps.foldl evalStep (st x)) k'
  | [], S, st, k, k', h, hcheck => by
    cases hcheck
    exact ⟨∅, Synthesis.of_subset (Set.empty_subset _), h.mono Set.subset_union_left⟩
  | s :: ss, S, st, k, k', h, hcheck => by
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k₁ =>
      rw [hstep] at hcheck
      obtain ⟨hinputs, -, rfl⟩ := checkStep_eq_some_iff.mp hstep
      let v : (Fin n → Bool) → Bool := fun x => s.value fun r => (st x)[r]
      have hv : Synthesis gf2Interp S {v} s.gateCost :=
        s.synth_value (fun r x => (st x)[r]) fun r hr => h r (hinputs r hr)
      have h₁ : RowsIn (S ∪ {v}) (fun x => evalStep (st x) s) (k ||| BitVec.twoPow nRows s.dst.val) :=
        (h.mono Set.subset_union_left).set s.dst (Set.mem_union_right _ (Set.mem_singleton _))
      obtain ⟨T, hT, hfin⟩ := synth_checkSteps sys ss h₁ hcheck
      refine ⟨{v} ∪ T, (hv.comp hT).mono subset_rfl subset_rfl (by simp), ?_⟩
      rw [← Set.union_assoc]
      exact hfin

theorem Circuit.synth_targets (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (hcheck : c.check sys = true) (obsBit guessBit : (Fin n → Bool) → Nat → Bool)
    (hobs : ∀ i < sys.obs.length, (fun x => obsBit x i) ∈ inputs n)
    (hguess : ∀ i < c.guesses.length, (fun x => guessBit x i) ∈ inputs n) :
    Synthesis gf2Interp (inputs n)
      (Set.range fun j : Fin sys.targets.length =>
        fun x => (c.evalState sys (obsBit x) (guessBit x))[sys.targets[j]]) c.gateCost := by
  obtain ⟨k₃, h₃, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  have h₀ : RowsIn (inputs n) (fun _ => Vector.replicate nRows false) (0#nRows) :=
    fun _ hr => by simp at hr
  have h₁ := h₀.loadBits obsBit sys.obs 0 fun j hj => by simpa using hobs j hj
  rw [BitVec.zero_or] at h₁
  have h₂ := h₁.loadBits guessBit c.guesses 0 fun j hj => by simpa using hguess j hj
  obtain ⟨T, hT, hfin⟩ := synth_checkSteps sys c.steps h₂ h₃
  refine ((Synthesis.of_subset subset_rfl).union hT).mono subset_rfl ?_
    (by simp [Circuit.gateCost])
  rintro _ ⟨j, rfl⟩
  exact hfin _ (htargets _ (List.getElem_mem j.isLt))

theorem Circuit.exists_gf2Circuit (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (hcheck : c.check sys = true) :
    ∃ d : Gf2Circuit (sys.obs.length + c.guesses.length) sys.targets.length,
      (∀ y, BitVec.ofFnLE (d.eval gf2Interp y) =
        c.evalBool sys (BitVec.ofFnLE (y ∘ Fin.castAdd _)) (BitVec.ofFnLE (y ∘ Fin.natAdd _))) ∧
      d.size ≤ c.gateCost := by
  have hsyn := c.synth_targets sys hcheck
    (fun y => (BitVec.ofFnLE (y ∘ Fin.castAdd c.guesses.length)).getLsbD)
    (fun y => (BitVec.ofFnLE (y ∘ Fin.natAdd sys.obs.length)).getLsbD)
    (fun i hi => ⟨Fin.castAdd _ ⟨i, hi⟩, by funext y; simp [hi]⟩)
    (fun i hi => ⟨Fin.natAdd _ ⟨i, hi⟩, by funext y; simp [hi]⟩)
  obtain ⟨d, hd, hsize⟩ := hsyn.exists_circuit_outputs
  refine ⟨d, fun y => ?_, hsize⟩
  rw [hd y]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_ofFnLE, hj, ↓reduceDIte, Circuit.evalBool, getLsbD_packTrace]
  rfl

theorem Circuit.exists_lutCircuit (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (hcheck : c.check sys = true) :
    ∃ d : LUTCircuit (sys.obs.length + c.guesses.length) sys.targets.length,
      (∀ y, BitVec.ofFnLE (d.eval affineLUTInterp y) =
        c.evalBool sys (BitVec.ofFnLE (y ∘ Fin.castAdd _)) (BitVec.ofFnLE (y ∘ Fin.natAdd _))) ∧
      d.program.cost affineLUTCost ≤ c.gateCost := by
  obtain ⟨d, hd, hsize⟩ := c.exists_gf2Circuit sys hcheck
  obtain ⟨e, he, hcost⟩ := gf2Circuit_to_lutCircuit d
  exact ⟨e, fun y => by rw [he, hd], hcost.trans hsize⟩

end Compile

public structure traceBitModel {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) {In Out : Type} (f : In → Out) where
  basisOf    : In → BitVec nCols
  extractObs : Out → BitVec sys.obs.length
  packTarget : BitVec sys.targets.length → In
  carries_ok : ∀ x, ∀ rel ∈ sys.carries, rel.holds (sys.evalRow (basisOf x))
  obs_ok     : ∀ x, extractObs (f x) = packTrace (sys.evalRow (basisOf x)) sys.obs
  target_ok  : ∀ x, packTarget (packTrace (sys.evalRow (basisOf x)) sys.targets) = x

@[expose] public def traceBitModel.make
    {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {In Out : Type} {f : In → Out}
    (model : traceBitModel sys f) (c : Circuit nRows) (h : c.check sys = true) :
    GuessInversion f (BitVec c.guesses.length) where
  reconstruct y g := model.packTarget (c.evalBool sys (model.extractObs y) g)
  witness x       := packTrace (sys.evalRow (model.basisOf x)) c.guesses
  complete x      := by
    rw [model.obs_ok x, c.check_sound sys h (model.basisOf x) (model.carries_ok x),
      model.target_ok x]


variable {State Obs : Type}

/--
Characterization of what I mean by "cost". Very useful for later proofs that
invoke CSLib's cost constraints for the seed map.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def ast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : traceBitModel sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit nRows) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.make circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

@[expose] public def PrunedCircuitIRFast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : traceBitModel sys f) (UFast : UnrankerClass Obs) :
    perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit nRows) (h : circ.check sys = true)
      (hk : circ.guesses.length = k)
      (unrank : Obs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ model.make circ h).reconstruct out (unrank out g)

variable {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {f : State → Obs}

public theorem haveToGuessXTimes_of_checkedCircuit (model : traceBitModel sys f)
    (circ : Circuit nRows) (h : circ.check sys = true) :
    HaveToGuessXTimes f (ast sys model) (2 ^ circ.guesses.length) := by
  let sol := model.make circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => sol.complete x
  }, ⟨circ, h, rfl, rfl⟩⟩

public theorem ast_to_pruned (model : traceBitModel sys f) {UFast : UnrankerClass Obs}
    (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes f (ast sys model) N →
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N := by
  have hsub : ∀ {N decode}, ast sys model N decode →
      PrunedCircuitIRFast sys model UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨R, hR⟩
  exact ⟨R, hsub hR⟩

theorem haveToGuessXTimes_of_unrankedDecoder (model : traceBitModel sys f)
    {Fast : perGuessCostClass State Obs} {N k : Nat}
    (circ : Circuit nRows) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : Fast N fun out g => (hk ▸ model.make circ h).reconstruct out (U.unrank out g)) :
    HaveToGuessXTimes f Fast N :=
  let sol := hk ▸ model.make circ h
  have hex s := U.unrank_surj _ _ (U.witness_valid s)
  ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => (hex s).choose
    complete    := fun s => by rw [(hex s).choose_spec]; exact sol.complete s
  }, hfast⟩

public theorem haveToGuessXTimes_of_verifiedUnranker (model : traceBitModel sys f)
    {UFast : UnrankerClass Obs} {N k : Nat}
    (circ : Circuit nRows) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N :=
  haveToGuessXTimes_of_unrankedDecoder model circ h hk U ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩

public structure traceBitModel.RawWiring {sys : ArxGf2System nRows nCols} {State Obs : Type}
    {f : State → Obs} (model : traceBitModel sys f) (wObs wState : Nat) [RawBits Obs wObs]
    [RawBits State wState] where
  obsWire : Fin sys.obs.length → Fin wObs
  extractObs_getLsbD : ∀ (o : Obs) (j : Fin sys.obs.length),
    (model.extractObs o).getLsbD j = (RawBits.toBits o).getLsbD (obsWire j)
  targetWire : Fin wState → Fin sys.targets.length
  packTarget_getLsbD : ∀ (t : BitVec sys.targets.length) (i : Fin wState),
    (RawBits.toBits (model.packTarget t)).getLsbD i = t.getLsbD (targetWire i)
  toBits_injective : Function.Injective (RawBits.toBits : State → BitVec wState)

section Decoder

variable {sys : ArxGf2System nRows nCols} {State Obs : Type} {f : State → Obs}
  {wObs wState : Nat} [RawBits Obs wObs] [RawBits State wState] {model : traceBitModel sys f}

theorem circuitDecoder_of_unranker (wiring : model.RawWiring wObs wState)
    (circ : Circuit nRows) (h : circ.check sys = true) {G N : Nat}
    {unrank : Obs → Fin N → BitVec circ.guesses.length}
    (hU : ConcreteUFast Obs G N circ.guesses.length unrank) :
    CircuitDecoder State Obs (G + circ.gateCost) N
      fun o g => (model.make circ h).reconstruct o (unrank o g) := by
  obtain ⟨rs, hrs, spec, hcost, heval⟩ := hU
  obtain ⟨R, hR, hRcost⟩ := circ.exists_lutCircuit sys h
  let feed : LUTCircuit (wObs + digitWidth rs) (sys.obs.length + circ.guesses.length) :=
    (Circuit.wiring _ fun j => Fin.castAdd (digitWidth rs) (wiring.obsWire j)).append spec.circuit
  let D : LUTCircuit (wObs + digitWidth rs) wState :=
    (Circuit.wiring _ wiring.targetWire).comp (R.comp feed)
  refine ⟨wiring.toBits_injective, rs, hrs, ⟨D⟩, ?_, fun o g => ?_⟩
  · have hspec : spec.circuit.program.cost affineLUTCost ≤ G := hcost
    show D.program.cost affineLUTCost ≤ G + circ.gateCost
    simp only [D, feed]
    rw [Circuit.cost_comp, Circuit.cost_comp, Circuit.cost_append, Circuit.cost_wiring,
      Circuit.cost_wiring]
    omega
  · let x := inputWires rs o g
    have hobs : BitVec.ofFnLE (feed.eval affineLUTInterp x ∘ Fin.castAdd circ.guesses.length) =
        model.extractObs o := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_ofFnLE, hj, ↓reduceDIte, Function.comp_apply, feed,
        Circuit.eval_append, Fin.append_left, Circuit.eval_wiring, x, inputWires_castAdd]
      exact (wiring.extractObs_getLsbD o ⟨j, hj⟩).symm
    have hguess : BitVec.ofFnLE (feed.eval affineLUTInterp x ∘ Fin.natAdd sys.obs.length) =
        unrank o (g.cast hrs) := by
      rw [← heval o g, AffineLUTSpec.eval]
      congr 1
      funext j
      simp only [Function.comp_apply, feed, Circuit.eval_append, Fin.append_right, x]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun v => v.getLsbD (wiring.targetWire ⟨i, hi⟩)) (hR (feed.eval affineLUTInterp x))
    simp only [BitVec.getLsbD_ofFnLE, (wiring.targetWire _).isLt, ↓reduceDIte, hobs, hguess] at hbit
    simp only [AffineLUTSpec.eval, BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte, D, Circuit.eval_comp,
      Circuit.eval_wiring, Function.comp_apply]
    rw [hbit]
    exact (wiring.packTarget_getLsbD _ ⟨i, hi⟩).symm

public theorem haveToGuessXTimes_circuitDecoder (wiring : model.RawWiring wObs wState)
    (circ : Circuit nRows) (h : circ.check sys = true) {G N k : Nat}
    (hk : circ.guesses.length = k) (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : ConcreteUFast Obs G N k U.unrank) :
    HaveToGuessXTimes f (CircuitDecoder State Obs (G + circ.gateCost)) N := by
  subst hk
  exact haveToGuessXTimes_of_unrankedDecoder model circ h rfl U
    (circuitDecoder_of_unranker wiring circ h hfast)

end Decoder
