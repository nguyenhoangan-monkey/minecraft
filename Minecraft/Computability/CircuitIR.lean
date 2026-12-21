module

/-!
## 1. Bit & GF(2) Utilities

Low-level bit-setting helpers and the GF(2) inner product (`gf2InnerProduct`),
along with the linearity lemmas (`gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`)
needed to justify XOR gates algebraically.
-/

@[expose] public def writeBit {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) : BitVec n :=
  if b then x ||| (1#n <<< i) else x

theorem getLsbD_or_one_shiftLeft {n : Nat} (m : BitVec n) (r j : Nat) (hr : r < n) :
    (m ||| (1#n <<< r)).getLsbD j = (m.getLsbD j || decide (r = j)) := by
  change (m ||| BitVec.twoPow n r).getLsbD j = _
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hr]

theorem getLsbD_setBit0 {n : Nat} (x : BitVec n) (i j : Nat) (b : Bool) (hi : i < n) :
    (writeBit x i b).getLsbD j = if i = j then (x.getLsbD j || b) else x.getLsbD j := by
  cases b
  · simp [writeBit]
  · simp only [writeBit, ↓reduceIte, getLsbD_or_one_shiftLeft x i j hi]
    by_cases h : i = j <;> simp [h]


@[expose] public def gf2DotAux {m : Nat} : Nat → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

@[expose] public def gf2InnerProduct {m : Nat} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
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

public theorem gf2Dot_unit {n : Nat} (v : BitVec n) (idx : Nat) (h : idx < n) :
    gf2InnerProduct (1#n <<< idx) v = v.getLsbD idx := by
  suffices ∀ k ≤ n, gf2DotAux k (1#n <<< idx) v = if idx < k then v.getLsbD idx else false by
    exact (this n (Nat.le_refl n)).trans (ite_eq_left h)
  intro k
  induction k with
  | zero => intro _; simp [gf2DotAux]
  | succ k ih =>
    intro hk
    have hbit : (1#n <<< idx).getLsbD k = decide (idx = k) := by
      change (BitVec.twoPow n idx).getLsbD k = _
      rw [BitVec.getLsbD_twoPow]; grind
    simp only [gf2DotAux, ih (by omega), hbit]
    by_cases h' : idx = k
    · subst h'; simp
    · simp [h', show idx < k + 1 ↔ idx < k by omega]


/-!
## 2. ARX / GF(2) Constraint System

Defines the mathematical model (`ArxGf2System`): each trace bit is a GF(2)
linear combination of `basis` bits, linked by nonlinear 2- and 3-input carry
relations (`CarryRel`).
-/

@[expose] public def majCarry (x y cin : Bool) : Bool :=
  (x && y) || (cin && Bool.xor x y)

public inductive CarryRel (nRows : Nat) where
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

@[expose] public def CarryRel.holds {nRows : Nat} (trace : Fin nRows → Bool) :
    CarryRel nRows → Prop
  | .carry2 dst x y     => trace dst = (trace x && trace y)
  | .carry3 dst x y cin => trace dst = majCarry (trace x) (trace y) (trace cin)

@[expose] public def hasCarry {nRows : Nat} (cs : List (CarryRel nRows))
    (rel : CarryRel nRows) : Bool :=
  cs.contains rel

@[simp] public theorem hasCarry_eq_true {nRows : Nat} {cs : List (CarryRel nRows)}
    {rel : CarryRel nRows} :
    hasCarry cs rel = true ↔ rel ∈ cs :=
  List.contains_iff_mem

/-- Generic ARX / GF(2) constraint system:
    - `nCols` basis bits (`COL_ORDER`)
    - `nRows` trace bits (`ROW_ORDER`), each a GF(2) linear combination of basis bits
    - `carries`: nonlinear 2- or 3-input carry identities linking trace bits
    - `obs`: trace indices observed from the PRNG output
    - `targets`: trace indices whose bits reconstruct the secret input -/
public structure ArxGf2System where
  nRows   : Nat
  nCols   : Nat
  rows    : Vector (BitVec nCols) nRows
  carries : List (CarryRel nRows)
  obs     : List (Fin nRows)
  targets : List (Fin nRows)
deriving Repr

@[expose] public def ArxGf2System.row (sys : ArxGf2System) (r : Fin sys.nRows) :
    BitVec sys.nCols :=
  sys.rows[r.val]

@[expose] public def ArxGf2System.evalRow (sys : ArxGf2System)
    (basis : BitVec sys.nCols) (r : Fin sys.nRows) : Bool :=
  gf2InnerProduct (sys.row r) basis


/-!
## 3. Circuit VM & Static Checker

Defines the executable reconstruction circuit (`Circuit`, `CircuitStep`), its
concrete bit evaluator (`Circuit.evalBool`) with packing/loading lemmas, and
the decidable static verifier (`Circuit.check`) that tracks known row indices
via a `BitVec sys.nRows` bitmask.
-/

public inductive CircuitStep (nRows : Nat) where
  | xor    (dst : Fin nRows) (srcs : List (Fin nRows))
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

public structure Circuit (nRows : Nat) where
  guesses : List (Fin nRows)
  steps   : List (CircuitStep nRows)
deriving Repr

@[expose] public def loadBitsGo {nRows : Nat} {α : Type} (getBit : Nat → α) :
    List (Fin nRows) → Nat → Vector α nRows → Vector α nRows
  | [], _, st => st
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (st.set r.val (getBit i) r.isLt)

@[expose] public def CircuitStep.dst {nRows : Nat} : CircuitStep nRows → Fin nRows
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def CircuitStep.inputs {nRows : Nat} : CircuitStep nRows → List (Fin nRows)
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def CircuitStep.value {nRows : Nat} (get : Fin nRows → Bool) :
    CircuitStep nRows → Bool
  | .xor _ srcs => srcs.foldl (fun acc r => Bool.xor acc (get r)) false
  | .carry2 _ x y => get x && get y
  | .carry3 _ x y cin => majCarry (get x) (get y) (get cin)

@[expose] public def CircuitStep.justified (sys : ArxGf2System) :
    CircuitStep sys.nRows → Bool
  | .xor dst srcs       => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) == sys.row dst
  | .carry2 dst x y     => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

@[expose] public def evalStep {nRows : Nat} (st : Vector Bool nRows)
    (s : CircuitStep nRows) : Vector Bool nRows :=
  st.set s.dst.val (s.value fun r => st[r]) s.dst.isLt

@[expose] public def Circuit.evalState
    (sys : ArxGf2System) (c : Circuit sys.nRows)
    (obsBit : Nat → Bool) (guessBit : Nat → Bool) : Vector Bool sys.nRows :=
  let st0 := Vector.replicate sys.nRows false
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  c.steps.foldl evalStep st2

@[expose] public def packTraceGo {nRows n : Nat} (trace : Fin nRows → Bool) :
    List (Fin nRows) → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | r :: rs, i, acc => packTraceGo trace rs (i + 1) (writeBit acc i (trace r))

@[expose] public def packTrace {nRows : Nat} (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) : BitVec rs.length :=
  packTraceGo trace rs 0 (0#rs.length)

@[expose] public def Circuit.evalBool (sys : ArxGf2System) (c : Circuit sys.nRows)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packTrace (fun r => st[r]) sys.targets

theorem packTrace_agree {nRows n : Nat} (f g : Fin nRows → Bool)
    (rs : List (Fin nRows)) (i : Nat) (acc : BitVec n)
    (h : ∀ r ∈ rs, f r = g r) :
    packTraceGo f rs i acc = packTraceGo g rs i acc := by
  induction rs generalizing i acc with
  | nil => rfl
  | cons r rs ih =>
    simp [packTraceGo, h r (by simp), ih (i + 1) _ fun r' hr' => h r' (by simp [hr'])]

theorem getLsbD_packTraceGo {nRows n : Nat} (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) (i k : Nat) (acc : BitVec n)
    (hbound : i + rs.length ≤ n) :
    (packTraceGo trace rs i acc).getLsbD k =
      if h : i ≤ k ∧ k < i + rs.length then
        acc.getLsbD k || trace (rs[k - i]'(by omega))
      else
        acc.getLsbD k := by
  induction rs generalizing i acc with
  | nil =>
    simp only [packTraceGo, List.length_nil, Nat.add_zero]
    simp [show ¬(i ≤ k ∧ k < i) by omega]
  | cons r rs ih =>
    simp only [packTraceGo, List.length_cons] at hbound ⊢
    rw [ih (i + 1) _ (by omega), getLsbD_setBit0 _ i k _ (by omega)]
    by_cases h1 : i = k
    · subst h1
      simp [show i < i + (rs.length + 1) by omega, show ¬ i + 1 ≤ i by omega]
    · by_cases h2 : i + 1 ≤ k ∧ k < i + 1 + rs.length
      · have h3 : i ≤ k ∧ k < i + (rs.length + 1) := by omega
        simp [h1, h2, h3, List.getElem_cons, show k - i ≠ 0 by omega,
          show k - i - 1 = k - (i + 1) by omega]
      · have h3 : ¬ (i ≤ k ∧ k < i + (rs.length + 1)) := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

public theorem getLsbD_packTrace {nRows : Nat} (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  simpa [packTrace, hj] using getLsbD_packTraceGo trace rs 0 j (0#rs.length) (by omega)

/-- Loading bits leaves every row outside `rs` as it was. -/
theorem getElem_loadBitsGo_of_not_mem {nRows : Nat} {α : Type} (getBit : Nat → α)
    (rs : List (Fin nRows)) (i : Nat) (st : Vector α nRows)
    {r : Fin nRows} (hr : r ∉ rs) :
    (loadBitsGo getBit rs i st)[r] = st[r] := by
  induction rs generalizing i st with
  | nil => rfl
  | cons r' rs ih =>
    simp only [List.mem_cons, not_or] at hr
    rw [loadBitsGo, ih _ _ hr.2]
    simp [Fin.val_inj, Ne.symm hr.1]

/--
Loading `getBit i, getBit (i + 1), …` into the distinct, in-range rows `rs` puts bit `i + j` in
row `rs[j]`. Distinctness matters: a repeated row would keep only the last bit written to it.
-/
theorem getElem_loadBitsGo {nRows : Nat} {α : Type} (getBit : Nat → α)
    (rs : List (Fin nRows)) (hrs : rs.Nodup) (i : Nat)
    (st : Vector α nRows) (j : Nat) (hj : j < rs.length) :
    (loadBitsGo getBit rs i st)[rs[j]] = getBit (i + j) := by
  induction rs generalizing i st j with
  | nil => simp at hj
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.nodup_cons.mp hrs
    rw [loadBitsGo]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [getElem_loadBitsGo_of_not_mem _ _ _ _ hr]
      simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [ih hrs _ _ j (by simpa using hj)]
      congr 1; omega

@[expose] public def maskOfList (n : Nat) : List (Fin n) → BitVec n
  | []      => 0#n
  | r :: rs => maskOfList n rs ||| (1#n <<< r.val)

@[expose] public def checkStep (sys : ArxGf2System) (k : BitVec sys.nRows)
    (s : CircuitStep sys.nRows) : Option (BitVec sys.nRows) :=
  if s.inputs.all (fun r => k.getLsbD r.val) && s.justified sys then
    some (k ||| (1#sys.nRows <<< s.dst.val))
  else
    none

@[expose] public def checkSteps (sys : ArxGf2System) (k : BitVec sys.nRows) :
    List (CircuitStep sys.nRows) → Option (BitVec sys.nRows)
  | []      => some k
  | s :: ss =>
    match checkStep sys k s with
    | none    => none
    | some k' => checkSteps sys k' ss

@[expose] public def Circuit.check (sys : ArxGf2System) (c : Circuit sys.nRows) : Bool :=
  let init := maskOfList sys.nRows sys.obs ||| maskOfList sys.nRows c.guesses
  match checkSteps sys init c.steps with
  | none    => false
  | some k3 => sys.targets.all (fun r => k3.getLsbD r.val)

/-!
## 4. Soundness

Proves that `Circuit.check sys = true` implies `Circuit.evalBool` agrees with
the true trace on all `sys.targets` (via `traceAgreesOnKnown`).
-/

def traceAgreesOnKnown {n : Nat} (trace : Fin n → Bool) (st : Vector Bool n)
    (k : BitVec n) : Prop :=
  ∀ r : Fin n, k.getLsbD r.val = true → st[r] = trace r

theorem agrees_setAt {n : Nat} {trace : Fin n → Bool} {st : Vector Bool n}
    {k : BitVec n} {r : Fin n} {v : Bool}
    (hagree : traceAgreesOnKnown trace st k) (hval : v = trace r) :
    traceAgreesOnKnown trace (st.set r.val v r.isLt) (k ||| (1#n <<< r.val)) := by
  intro j hj
  rw [getLsbD_or_one_shiftLeft k r.val j.val r.isLt] at hj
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
    rw [loadBitsGo, maskOfList, BitVec.or_comm (maskOfList n rs), ← BitVec.or_assoc]
    refine ih (i + 1) _ _ (agrees_setAt hagree
        (by have h0 : getBit (i + 0) = trace r := hsrc 0 (by simp); simpa using h0))
      fun j hj => ?_
    have hj' : getBit (i + (j + 1)) = trace rs[j] := hsrc (j + 1) (by simp; omega)
    rwa [show i + (j + 1) = i + 1 + j by omega] at hj'

theorem CircuitStep.value_congr {nRows : Nat} (s : CircuitStep nRows)
    {get₁ get₂ : Fin nRows → Bool}
    (h : ∀ r ∈ s.inputs, get₁ r = get₂ r) : s.value get₁ = s.value get₂ := by
  cases s with
  | xor _ srcs => exact List.foldl_rel (r := Eq) rfl fun r hr _ _ hacc => by rw [hacc, h r hr]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp_all [CircuitStep.inputs, CircuitStep.value]

theorem CircuitStep.value_trace (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (s : CircuitStep sys.nRows) (hjust : s.justified sys = true) :
    s.value (sys.evalRow basis) = sys.evalRow basis s.dst := by
  cases s with
  | xor dst srcs =>
    simp only [CircuitStep.justified, beq_iff_eq] at hjust
    have hfold :
        srcs.foldl (fun b r => Bool.xor b (sys.evalRow basis r)) (gf2InnerProduct (0#sys.nCols) basis) =
          gf2InnerProduct (srcs.foldl (fun v r => v ^^^ sys.row r) (0#sys.nCols)) basis :=
      List.foldl_hom (gf2InnerProduct · basis) fun v r => (gf2Dot_xor v (sys.row r) basis).symm
    simpa [CircuitStep.value, CircuitStep.dst, ArxGf2System.evalRow, gf2Dot_zero, hjust] using hfold
  | carry2 dst x y | carry3 dst x y cin =>
    simpa [CircuitStep.value, CircuitStep.dst, CarryRel.holds] using
      (hcarries _ (hasCarry_eq_true.mp hjust)).symm

public theorem checkStep_eq_some_iff {sys : ArxGf2System} {k k' : BitVec sys.nRows}
    {s : CircuitStep sys.nRows} :
    checkStep sys k s = some k' ↔
      (∀ r ∈ s.inputs, k.getLsbD r.val = true) ∧
      s.justified sys = true ∧ k ||| (1#sys.nRows <<< s.dst.val) = k' := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem evalStep_agrees (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Vector Bool sys.nRows) (k k' : BitVec sys.nRows) (s : CircuitStep sys.nRows)
    (hagree : traceAgreesOnKnown (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    traceAgreesOnKnown (sys.evalRow basis) (evalStep st s) k' := by
  obtain ⟨hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hcheck
  exact agrees_setAt hagree
    ((s.value_congr fun r hr => hagree r (hinputs r hr)).trans
      (s.value_trace sys basis hcarries hjust))

theorem checkSteps_agrees (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List (CircuitStep sys.nRows)) (st : Vector Bool sys.nRows)
    (k k' : BitVec sys.nRows)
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

public theorem Circuit.check_eq_true_iff {sys : ArxGf2System} {c : Circuit sys.nRows} :
    c.check sys = true ↔
      ∃ k3,
        checkSteps sys (maskOfList sys.nRows sys.obs ||| maskOfList sys.nRows c.guesses)
          c.steps = some k3 ∧
        ∀ t ∈ sys.targets, k3.getLsbD t.val = true := by
  simp only [Circuit.check]; split <;> simp [*]

public theorem Circuit.check_sound (sys : ArxGf2System) (c : Circuit sys.nRows)
    (hcheck : c.check sys = true)
    (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis)) :
    let trace := sys.evalRow basis
    c.evalBool sys (packTrace trace sys.obs) (packTrace trace c.guesses) =
      packTrace trace sys.targets := by
  intro trace
  obtain ⟨k3, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  have ha0 : traceAgreesOnKnown trace (Vector.replicate sys.nRows false) (0#sys.nRows) :=
    fun _ hr => by simp at hr
  have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
    sys.obs 0 _ (0#sys.nRows) ha0 fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj
  rw [BitVec.zero_or] at ha1
  have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
    c.guesses 0 _ _ ha1 fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj
  have ha3 := checkSteps_agrees sys basis hcarries c.steps _ _ k3 ha2 h3
  exact packTrace_agree _ trace sys.targets 0 _
    fun r hr => ha3 r (htargets r hr)
