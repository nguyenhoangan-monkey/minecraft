module

public import Minecraft.Computability.Reconstructor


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

theorem gf2DotAux_zero {m : Nat} (k : Nat) (v : BitVec m) :
    gf2DotAux k (0#m) v = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih]

public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
    gf2InnerProduct (0#m) v = false :=
  gf2DotAux_zero m v

theorem gf2DotAux_xor {m : Nat} (k : Nat) (u w v : BitVec m) :
    gf2DotAux k (u ^^^ w) v = Bool.xor (gf2DotAux k u v) (gf2DotAux k w v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
    exact (by decide : ∀ a b c d e : Bool,
      Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
        Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _

public theorem gf2Dot_xor {m : Nat} (u w v : BitVec m) :
    gf2InnerProduct (u ^^^ w) v = Bool.xor (gf2InnerProduct u v) (gf2InnerProduct w v) :=
  gf2DotAux_xor m u w v

public theorem gf2Dot_unit {n : Nat} (v : BitVec n) (idx : Nat) (h : idx < n) :
    gf2InnerProduct (1#n <<< idx) v = v.getLsbD idx := by
  have haux : ∀ k ≤ n, gf2DotAux k (1#n <<< idx) v = if idx < k then v.getLsbD idx else false := by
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
  rw [gf2InnerProduct, haux n (Nat.le_refl _), ite_eq_left h]


@[expose] public def majCarry (x y cin : Bool) : Bool :=
  (x && y) || (cin && Bool.xor x y)

public inductive CarryRel where
  | carry2 (dst x y : Nat)
  | carry3 (dst x y cin : Nat)
deriving Repr

@[expose] public def CarryRel.beq : CarryRel → CarryRel → Bool
  | .carry2 d₁ x₁ y₁,    .carry2 d₂ x₂ y₂    => d₁ == d₂ && x₁ == x₂ && y₁ == y₂
  | .carry3 d₁ x₁ y₁ c₁, .carry3 d₂ x₂ y₂ c₂ => d₁ == d₂ && x₁ == x₂ && y₁ == y₂ && c₁ == c₂
  | _, _ => false

public instance : BEq CarryRel := ⟨CarryRel.beq⟩

public instance : LawfulBEq CarryRel where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp_all [BEq.beq, CarryRel.beq]
  rfl {a} := by cases a <;> simp [BEq.beq, CarryRel.beq]

@[expose] public def CarryRel.holds (trace : Nat → Bool) : CarryRel → Prop
  | .carry2 dst x y     => trace dst = (trace x && trace y)
  | .carry3 dst x y cin => trace dst = majCarry (trace x) (trace y) (trace cin)

@[expose] public def hasCarry (cs : List CarryRel) (rel : CarryRel) : Bool :=
  cs.contains rel

@[simp] public theorem hasCarry_eq_true {cs : List CarryRel} {rel : CarryRel} :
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
  rows    : Array (BitVec nCols)
  carries : List CarryRel
  obs     : List Nat
  targets : List Nat
deriving Repr

@[expose] public def ArxGf2System.row (sys : ArxGf2System) (r : Nat) :
    BitVec sys.nCols :=
  sys.rows.getD r (0#sys.nCols)

@[expose] public def ArxGf2System.evalRow (sys : ArxGf2System)
    (basis : BitVec sys.nCols) (r : Nat) : Bool :=
  gf2InnerProduct (sys.row r) basis


public inductive CircuitStep where
  | xor    (dst : Nat) (srcs : List Nat)
  | carry2 (dst x y : Nat)
  | carry3 (dst x y cin : Nat)
deriving Repr

public structure Circuit where
  guesses : List Nat
  steps   : List CircuitStep
deriving Repr

@[expose] public def loadBitsGo {α : Type} (getBit : Nat → α) :
    List Nat → Nat → Array α → Array α
  | [], _, st => st
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (st.setIfInBounds r (getBit i))

@[expose] public def CircuitStep.dst : CircuitStep → Nat
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def CircuitStep.inputs : CircuitStep → List Nat
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def CircuitStep.value (get : Nat → Bool) : CircuitStep → Bool
  | .xor _ srcs => srcs.foldl (fun acc r => Bool.xor acc (get r)) false
  | .carry2 _ x y => get x && get y
  | .carry3 _ x y cin => majCarry (get x) (get y) (get cin)

@[expose] public def CircuitStep.justified (sys : ArxGf2System) : CircuitStep → Bool
  | .xor dst srcs => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) == sys.row dst
  | .carry2 dst x y => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

@[expose] public def evalStep (st : Array Bool) (s : CircuitStep) : Array Bool :=
  st.setIfInBounds s.dst (s.value (st.getD · false))

@[expose] public def Circuit.evalState
    (sys : ArxGf2System) (c : Circuit)
    (obsBit : Nat → Bool) (guessBit : Nat → Bool) : Array Bool :=
  let st0 := Array.replicate sys.nRows false
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  c.steps.foldl evalStep st2

@[expose] public def packTraceGo {n : Nat} (trace : Nat → Bool) :
    List Nat → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | r :: rs, i, acc => packTraceGo trace rs (i + 1) (writeBit acc i (trace r))

@[expose] public def packTrace (trace : Nat → Bool) (rs : List Nat) : BitVec rs.length :=
  packTraceGo trace rs 0 (0#rs.length)

@[expose] public def Circuit.evalBool (sys : ArxGf2System) (c : Circuit)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packTrace (fun r => st.getD r false) sys.targets


theorem packTrace_agree {n : Nat} (f g : Nat → Bool)
    (rs : List Nat) (i : Nat) (acc : BitVec n)
    (h : ∀ r ∈ rs, f r = g r) :
    packTraceGo f rs i acc = packTraceGo g rs i acc := by
  induction rs generalizing i acc with
  | nil => rfl
  | cons r rs ih => simp [packTraceGo, h r (by simp), ih (i + 1) _ fun r' hr' => h r' (by simp [hr'])]

theorem getLsbD_packTraceGo {n : Nat} (trace : Nat → Bool)
    (rs : List Nat) (i k : Nat) (acc : BitVec n)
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
      simp [show i < i + (rs.length + 1) by omega]
    · by_cases h2 : i + 1 ≤ k ∧ k < i + 1 + rs.length
      · have h3 : i ≤ k ∧ k < i + (rs.length + 1) := by omega
        simp [h1, h2, h3, List.getElem_cons, show k - i ≠ 0 by omega,
          show k - i - 1 = k - (i + 1) by omega]
      · have h3 : ¬ (i ≤ k ∧ k < i + (rs.length + 1)) := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

public theorem getLsbD_packTrace (trace : Nat → Bool) (rs : List Nat)
    (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  simpa [packTrace, hj] using getLsbD_packTraceGo trace rs 0 j (0#rs.length) (by omega)

public theorem size_loadBitsGo (getBit : Nat → Bool) (rs : List Nat) (i : Nat) (st : Array Bool) :
    (loadBitsGo getBit rs i st).size = st.size := by
  induction rs generalizing i st with
  | nil => rfl
  | cons r rs ih => simp [loadBitsGo, ih]

/-- Loading bits leaves every row outside `rs` as it was. -/
public theorem getD_loadBitsGo_of_not_mem (getBit : Nat → Bool) (rs : List Nat) (i : Nat)
    (st : Array Bool) {r : Nat} (hr : r ∉ rs) :
    (loadBitsGo getBit rs i st).getD r false = st.getD r false := by
  induction rs generalizing i st with
  | nil => rfl
  | cons r' rs ih =>
    simp only [List.mem_cons, not_or] at hr
    rw [loadBitsGo, ih _ _ hr.2]
    simp [Array.getD_eq_getD_getElem?, Ne.symm hr.1]

/--
Loading `getBit i, getBit (i + 1), …` into the distinct, in-range rows `rs` puts bit `i + j` in
row `rs[j]`. Distinctness matters: a repeated row would keep only the last bit written to it.
-/
public theorem getD_loadBitsGo (getBit : Nat → Bool) (rs : List Nat) (hrs : rs.Nodup) (i : Nat)
    (st : Array Bool) (hlt : ∀ r ∈ rs, r < st.size) (j : Nat) (hj : j < rs.length) :
    (loadBitsGo getBit rs i st).getD rs[j] false = getBit (i + j) := by
  induction rs generalizing i st j with
  | nil => simp at hj
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.nodup_cons.mp hrs
    rw [loadBitsGo]
    cases j with
    | zero =>
      rw [List.getElem_cons_zero, getD_loadBitsGo_of_not_mem _ _ _ _ hr]
      simp [Array.getD_eq_getD_getElem?, hlt r (by simp)]
    | succ j =>
      rw [List.getElem_cons_succ, ih hrs _ _ (fun r' hr' => by simpa using hlt r' (by simp [hr']))
        j (by simpa using hj)]
      congr 1; omega


@[expose] public def decideKnownBits (n : Nat) : List Nat → BitVec n → Option (BitVec n)
  | [], k => some k
  | r :: rs, k =>
    if r < n then decideKnownBits n rs (k ||| (1#n <<< r))
    else none

@[expose] public def checkStep (sys : ArxGf2System) (k : BitVec sys.nRows) (s : CircuitStep) :
    Option (BitVec sys.nRows) :=
  if s.dst < sys.nRows && s.inputs.all (k.getLsbD ·) && s.justified sys then
    some (k ||| (1#sys.nRows <<< s.dst))
  else
    none

@[expose] public def checkSteps (sys : ArxGf2System) (k : BitVec sys.nRows) :
    List CircuitStep → Option (BitVec sys.nRows)
  | [] => some k
  | s :: ss =>
    match checkStep sys k s with
    | none => none
    | some k' => checkSteps sys k' ss

@[expose] public def Circuit.check (sys : ArxGf2System) (c : Circuit) : Bool :=
  match decideKnownBits sys.nRows sys.obs (0#sys.nRows) with
  | none => false
  | some k1 =>
    match decideKnownBits sys.nRows c.guesses k1 with
    | none => false
    | some k2 =>
      match checkSteps sys k2 c.steps with
      | none => false
      | some k3 => sys.targets.all (fun r => k3.getLsbD r)


def traceAgreesOnKnown (n : Nat) (trace : Nat → Bool) (st : Array Bool) (known : BitVec n) : Prop :=
  st.size = n ∧ ∀ r, known.getLsbD r = true → st.getD r false = trace r

theorem agrees_setAt {n : Nat} {trace : Nat → Bool} {st : Array Bool} {k : BitVec n}
    {dst : Nat} {v : Bool}
    (hagree : traceAgreesOnKnown n trace st k) (hdst : dst < n) (hv : v = trace dst) :
    traceAgreesOnKnown n trace (st.setIfInBounds dst v) (k ||| (1#n <<< dst)) := by
  refine ⟨by rw [Array.size_setIfInBounds, hagree.1], fun r hr => ?_⟩
  rw [getLsbD_or_one_shiftLeft k dst r hdst, Bool.or_eq_true, decide_eq_true_eq] at hr
  by_cases h : dst = r
  · subst h; simp [Array.getD, hagree.1, hdst, hv]
  · have h' := hagree.2 r (hr.resolve_right h)
    by_cases hrlt : r < st.size
    · simp_all [Array.getD]
    · simp [Array.getD, hrlt] at h' ⊢; exact h'

theorem loadBitsGo_agrees {n : Nat} (trace : Nat → Bool) (getBit : Nat → Bool)
    (rs : List Nat) (i : Nat) (st : Array Bool) (k k' : BitVec n)
    (hagree : traceAgreesOnKnown n trace st k)
    (hmark : decideKnownBits n rs k = some k')
    (hsrc : ∀ j (hj : j < rs.length), getBit (i + j) = trace rs[j]) :
    traceAgreesOnKnown n trace (loadBitsGo getBit rs i st) k' := by
  induction rs generalizing i st k with
  | nil => cases hmark; exact hagree
  | cons r rs ih =>
    simp only [decideKnownBits] at hmark
    split at hmark
    · refine ih (i + 1) _ _ (agrees_setAt hagree ‹_›
          (by have h0 : getBit (i + 0) = trace r := hsrc 0 (by simp); simpa using h0)) hmark
        fun j hj => ?_
      have hj' : getBit (i + (j + 1)) = trace rs[j] := hsrc (j + 1) (by simp; omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at hj'
    · cases hmark

theorem CircuitStep.value_congr (s : CircuitStep) {get₁ get₂ : Nat → Bool}
    (h : ∀ r ∈ s.inputs, get₁ r = get₂ r) : s.value get₁ = s.value get₂ := by
  cases s with
  | xor _ srcs => exact List.foldl_rel (r := Eq) rfl fun r hr _ _ hacc => by rw [hacc, h r hr]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp_all [CircuitStep.inputs, CircuitStep.value]

theorem CircuitStep.value_trace (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (s : CircuitStep) (hjust : s.justified sys = true) :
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

public theorem checkStep_eq_some_iff {sys : ArxGf2System} {k k' : BitVec sys.nRows} {s : CircuitStep} :
    checkStep sys k s = some k' ↔
      s.dst < sys.nRows ∧ (∀ r ∈ s.inputs, k.getLsbD r = true) ∧
      s.justified sys = true ∧ k ||| (1#sys.nRows <<< s.dst) = k' := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

theorem evalStep_agrees (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Array Bool) (k k' : BitVec sys.nRows) (s : CircuitStep)
    (hagree : traceAgreesOnKnown sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    traceAgreesOnKnown sys.nRows (sys.evalRow basis) (evalStep st s) k' := by
  obtain ⟨hdst, hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hcheck
  exact agrees_setAt hagree hdst
    ((s.value_congr fun r hr => hagree.2 r (hinputs r hr)).trans
      (s.value_trace sys basis hcarries hjust))

theorem checkSteps_agrees (sys : ArxGf2System) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List CircuitStep) (st : Array Bool) (k k' : BitVec sys.nRows)
    (hagree : traceAgreesOnKnown sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkSteps sys k steps = some k') :
    traceAgreesOnKnown sys.nRows (sys.evalRow basis) (steps.foldl evalStep st) k' := by
  induction steps generalizing st k with
  | nil => cases hcheck; exact hagree
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k1 => exact ih _ k1 (evalStep_agrees sys basis hcarries st k k1 s hagree hstep) (by simpa [hstep] using hcheck)

public theorem Circuit.check_eq_true_iff {sys : ArxGf2System} {c : Circuit} :
    c.check sys = true ↔
      ∃ k1 k2 k3,
        decideKnownBits sys.nRows sys.obs (0#sys.nRows) = some k1 ∧
        decideKnownBits sys.nRows c.guesses k1 = some k2 ∧
        checkSteps sys k2 c.steps = some k3 ∧
        ∀ t ∈ sys.targets, k3.getLsbD t = true := by
  simp only [Circuit.check]; repeat (split <;> simp [*])

theorem Circuit.check_sound (sys : ArxGf2System) (c : Circuit)
    (hcheck : c.check sys = true)
    (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis)) :
    let trace := sys.evalRow basis
    c.evalBool sys (packTrace trace sys.obs) (packTrace trace c.guesses) =
      packTrace trace sys.targets := by
  intro trace
  obtain ⟨k1, k2, k3, h1, h2, h3, hcheck⟩ := Circuit.check_eq_true_iff.mp hcheck
  have ha0 : traceAgreesOnKnown sys.nRows trace (Array.replicate sys.nRows false) (0#sys.nRows) :=
    ⟨by simp, fun _ hr => by simp at hr⟩
  have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
    sys.obs 0 _ _ k1 ha0 h1 fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj
  have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
    c.guesses 0 _ k1 k2 ha1 h2 fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj
  have ha3 := checkSteps_agrees sys basis hcarries c.steps _ k2 k3 ha2 h3
  exact packTrace_agree _ trace sys.targets 0 _
    fun r hr => ha3.2 r (hcheck r hr)

/-- Proof obligation tying a concrete function `f : In → Out` to a `ArxGf2System`.
    Proved once per PRNG family (or observation layout), then reused across all circuits. -/
public structure prngToBitReconstructor (sys : ArxGf2System) {In Out : Type} (f : In → Out) where
  basisOf    : In → BitVec sys.nCols
  extractObs : Out → BitVec sys.obs.length
  packTarget : BitVec sys.targets.length → In
  carries_ok : ∀ x, ∀ rel ∈ sys.carries, rel.holds (sys.evalRow (basisOf x))
  obs_ok     : ∀ x, extractObs (f x) = packTrace (sys.evalRow (basisOf x)) sys.obs
  target_ok  : ∀ x, packTarget (packTrace (sys.evalRow (basisOf x)) sys.targets) = x

@[expose] public def prngToBitReconstructor.mkReconstructor
    {sys : ArxGf2System} {In Out : Type} {f : In → Out}
    (model : prngToBitReconstructor sys f) (c : Circuit) (h : c.check sys = true) :
    bitVecReconstructor f c.guesses.length where
  reconstruct y g := model.packTarget (c.evalBool sys (model.extractObs y) g)
  witness x       := packTrace (sys.evalRow (model.basisOf x)) c.guesses
  complete x      := by
    rw [model.obs_ok x, c.check_sound sys h (model.basisOf x) (model.carries_ok x),
      model.target_ok x]
