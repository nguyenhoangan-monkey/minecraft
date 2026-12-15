module

public import Minecraft.Reconstructor


@[expose] public def writeBit {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) : BitVec n :=
  if b then x ||| (1#n <<< i) else x

@[expose] public def arrayGetD {α : Type} (a : Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

@[expose] public def arraySetD {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

public theorem size_setAt {α : Type} (a : Array α) (i : Nat) (v : α) :
    (arraySetD a i v).size = a.size := by
  unfold arraySetD; split <;> simp

public theorem setAt_of_not_lt {α : Type} {a : Array α} {i : Nat} (v : α)
    (hi : ¬ i < a.size) : arraySetD a i v = a := by
  simp [arraySetD, hi]

public theorem getAt_setAt {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) :
    arrayGetD (arraySetD a i v) j d = if i = j then v else arrayGetD a j d := by
  by_cases hij : i = j
  · subst hij; simp [arraySetD, arrayGetD, hi]
  · by_cases hj : j < a.size <;> simp [arraySetD, arrayGetD, hi, hij, hj]

public theorem getAt_replicate {α : Type} (n r : Nat) (v : α) :
    arrayGetD (Array.replicate n v) r v = v := by
  unfold arrayGetD; split <;> simp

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


public class BitCarrier (α : Type) where
  zero : α
  allOnes : α
  band : α → α → α
  bor  : α → α → α
  bxor : α → α → α

public instance : BitCarrier Bool where
  zero := false
  allOnes := true
  band := Bool.and
  bor  := Bool.or
  bxor := Bool.xor

public instance {w : Nat} : BitCarrier (BitVec w) where
  zero := 0#w
  allOnes := BitVec.allOnes w
  band := (· &&& ·)
  bor  := (· ||| ·)
  bxor := (· ^^^ ·)

public instance : BitCarrier UInt64 where
  zero := 0
  allOnes := 0xffffffffffffffff
  band := (· &&& ·)
  bor  := (· ||| ·)
  bxor := (· ^^^ ·)


@[expose] public def gf2DotAux {m : Nat} : Nat → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

@[expose] public def gf2InnerProduct {m : Nat} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

public theorem gf2DotAux_zero {m : Nat} (k : Nat) (v : BitVec m) :
    gf2DotAux k (0#m) v = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih]

public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
    gf2InnerProduct (0#m) v = false :=
  gf2DotAux_zero m v

public theorem gf2DotAux_xor {m : Nat} (k : Nat) (u w v : BitVec m) :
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


@[expose] public def andCarry (x y : Bool) : Bool :=
  x && y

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
  | .carry2 dst x y     => trace dst = andCarry (trace x) (trace y)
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
  arrayGetD sys.rows r (0#sys.nCols)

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
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (arraySetD st r (getBit i))

@[expose] public def CircuitStep.dst : CircuitStep → Nat
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def CircuitStep.inputs : CircuitStep → List Nat
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def CircuitStep.value {α : Type} [BitCarrier α] (get : Nat → α) : CircuitStep → α
  | .xor _ srcs => srcs.foldl (fun acc r => BitCarrier.bxor acc (get r)) BitCarrier.zero
  | .carry2 _ x y => BitCarrier.band (get x) (get y)
  | .carry3 _ x y cin =>
    BitCarrier.bor (BitCarrier.band (get x) (get y)) (BitCarrier.band (get cin) (BitCarrier.bxor (get x) (get y)))

@[expose] public def CircuitStep.justified (sys : ArxGf2System) : CircuitStep → Bool
  | .xor dst srcs => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) == sys.row dst
  | .carry2 dst x y => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

@[expose] public def evalStep {α : Type} [BitCarrier α] (st : Array α) (s : CircuitStep) : Array α :=
  arraySetD st s.dst (s.value (arrayGetD st · BitCarrier.zero))

@[expose] public def Circuit.evalState {α : Type} [BitCarrier α]
    (sys : ArxGf2System) (c : Circuit)
    (obsBit : Nat → α) (guessBit : Nat → α) : Array α :=
  let st0 := Array.replicate sys.nRows BitCarrier.zero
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
  packTrace (fun r => arrayGetD st r false) sys.targets

@[expose] public def Circuit.evalWord {α : Type} [BitCarrier α]
    (sys : ArxGf2System) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array α) : Array α :=
  let obsBit i := if obs.getLsbD i then BitCarrier.allOnes else BitCarrier.zero
  let guessBit i := arrayGetD guesses i BitCarrier.zero
  let st := c.evalState sys obsBit guessBit
  sys.targets.toArray.map (fun r => arrayGetD st r BitCarrier.zero)

@[expose] public def Circuit.evalLanes {lane : Nat} (sys : ArxGf2System) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array (BitVec lane)) :
    Array (BitVec lane) :=
  c.evalWord sys obs guesses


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
      simp [show ¬(i + 1 ≤ i ∧ i < i + 1 + rs.length) by omega,
        show i < i + (rs.length + 1) by omega]
    · by_cases h2 : i + 1 ≤ k ∧ k < i + 1 + rs.length
      · have h3 : i ≤ k ∧ k < i + (rs.length + 1) := by omega
        simp [h1, h2, h3, List.getElem_cons, show k - i ≠ 0 by omega,
          show k - i - 1 = k - (i + 1) by omega]
      · have h3 : ¬ (i ≤ k ∧ k < i + (rs.length + 1)) := by omega
        simp [h1, h2, h3]

public theorem getLsbD_packTrace (trace : Nat → Bool) (rs : List Nat)
    (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  simpa [packTrace, hj] using getLsbD_packTraceGo trace rs 0 j (0#rs.length) (by omega)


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
  st.size = n ∧ ∀ r, known.getLsbD r = true → arrayGetD st r false = trace r

theorem agrees_setAt {n : Nat} {trace : Nat → Bool} {st : Array Bool} {k : BitVec n}
    {dst : Nat} {v : Bool}
    (hagree : traceAgreesOnKnown n trace st k) (hdst : dst < n) (hv : v = trace dst) :
    traceAgreesOnKnown n trace (arraySetD st dst v) (k ||| (1#n <<< dst)) := by
  refine ⟨by rw [size_setAt, hagree.1], fun r hr => ?_⟩
  rw [getLsbD_or_one_shiftLeft k dst r hdst, Bool.or_eq_true, decide_eq_true_eq] at hr
  rw [getAt_setAt st dst r v false (hagree.1 ▸ hdst)]
  split
  · subst_vars; rfl
  · exact hagree.2 r (hr.resolve_right ‹_›)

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

theorem CircuitStep.value_congr {α : Type} [BitCarrier α] (s : CircuitStep) {get₁ get₂ : Nat → α}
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
    simpa [CircuitStep.value, CircuitStep.dst, BitCarrier.zero, BitCarrier.bxor, ArxGf2System.evalRow,
      gf2Dot_zero, hjust] using hfold
  | carry2 dst x y | carry3 dst x y cin =>
    simpa [CircuitStep.value, CircuitStep.dst, CarryRel.holds, andCarry, majCarry,
      BitCarrier.band, BitCarrier.bor, BitCarrier.bxor] using (hcarries _ (hasCarry_eq_true.mp hjust)).symm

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

public theorem Circuit.check_sound (sys : ArxGf2System) (c : Circuit)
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

public structure bitWordHomomorphism (α β : Type) [BitCarrier α] [BitCarrier β] where
  toFun    : α → β
  map_zero : toFun BitCarrier.zero = BitCarrier.zero
  map_band : ∀ x y, toFun (BitCarrier.band x y) = BitCarrier.band (toFun x) (toFun y)
  map_bor  : ∀ x y, toFun (BitCarrier.bor x y)  = BitCarrier.bor (toFun x) (toFun y)
  map_bxor : ∀ x y, toFun (BitCarrier.bxor x y) = BitCarrier.bxor (toFun x) (toFun y)

def StateRel {α β : Type} [BitCarrier α] [BitCarrier β]
    (φ : bitWordHomomorphism α β) (stA : Array α) (stB : Array β) : Prop :=
  stA.size = stB.size ∧
  ∀ r, φ.toFun (arrayGetD stA r BitCarrier.zero) = arrayGetD stB r BitCarrier.zero

def bitWordHomomorphism.getLsbD {lane : Nat} (j : Nat) : bitWordHomomorphism (BitVec lane) Bool where
  toFun x  := x.getLsbD j
  map_zero := by simp [BitCarrier.zero]
  map_band := fun _ _ => by simp [BitCarrier.band]
  map_bor  := fun _ _ => by simp [BitCarrier.bor]
  map_bxor := fun _ _ => by simp [BitCarrier.bxor]

theorem CircuitStep.value_hom {α β : Type} [BitCarrier α] [BitCarrier β] (φ : bitWordHomomorphism α β)
    (s : CircuitStep) (get : Nat → α) :
    φ.toFun (s.value get) = s.value (fun r => φ.toFun (get r)) := by
  cases s with
  | xor _ srcs =>
    exact List.foldl_rel (r := fun a b => φ.toFun a = b) φ.map_zero
      fun _ _ _ _ hacc => by rw [φ.map_bxor, hacc]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp [CircuitStep.value, φ.map_band, φ.map_bor, φ.map_bxor]

section StateRel
variable {α β : Type} [BitCarrier α] [BitCarrier β] {φ : bitWordHomomorphism α β}

theorem stateRel_setAt {stA : Array α} {stB : Array β} {vA : α} {vB : β}
    (h : StateRel φ stA stB) (dst : Nat) (hv : φ.toFun vA = vB) :
    StateRel φ (arraySetD stA dst vA) (arraySetD stB dst vB) := by
  obtain ⟨hsize, hget⟩ := h
  refine ⟨by simp [size_setAt, hsize], fun r => ?_⟩
  by_cases hdst : dst < stA.size
  · rw [getAt_setAt _ _ _ _ _ hdst, getAt_setAt _ _ _ _ _ (hsize ▸ hdst)]
    split <;> simp [hv, hget]
  · rw [setAt_of_not_lt _ hdst, setAt_of_not_lt _ (hsize ▸ hdst)]
    exact hget r

theorem loadBitsGo_stateRel (getBit : Nat → α) (rs : List Nat) (i : Nat)
    {stA : Array α} {stB : Array β} (h : StateRel φ stA stB) :
    StateRel φ (loadBitsGo getBit rs i stA)
      (loadBitsGo (fun k => φ.toFun (getBit k)) rs i stB) := by
  induction rs generalizing i stA stB with
  | nil => exact h
  | cons r rs ih => exact ih (i + 1) (stateRel_setAt h r rfl)

end StateRel

public theorem Circuit.evalState_hom {α β : Type} [BitCarrier α] [BitCarrier β]
    (φ : bitWordHomomorphism α β) (sys : ArxGf2System) (c : Circuit)
    (obsBit : Nat → α) (guessBit : Nat → α) :
    let stA := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => φ.toFun (obsBit i)) (fun i => φ.toFun (guessBit i))
    stA.size = stB.size ∧ ∀ r, φ.toFun (arrayGetD stA r BitCarrier.zero) = arrayGetD stB r BitCarrier.zero :=
  List.foldl_rel (r := StateRel φ)
    (loadBitsGo_stateRel guessBit c.guesses 0
      (loadBitsGo_stateRel obsBit sys.obs 0
        ⟨by simp, fun _ => by simp [getAt_replicate, φ.map_zero]⟩))
    fun s _ _ _ h =>
      stateRel_setAt h s.dst ((s.value_hom φ _).trans (s.value_congr fun r _ => h.2 r))

public theorem Circuit.evalState_getLsbD {lane : Nat}
    (sys : ArxGf2System) (c : Circuit)
    (obsBit : Nat → BitVec lane) (guessBit : Nat → BitVec lane) (j : Nat) :
    let stL := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => (obsBit i).getLsbD j) (fun i => (guessBit i).getLsbD j)
    stL.size = stB.size ∧ ∀ r, (arrayGetD stL r (0#lane)).getLsbD j = arrayGetD stB r false := by
  simpa only [bitWordHomomorphism.getLsbD, BitCarrier.zero] using
    Circuit.evalState_hom (bitWordHomomorphism.getLsbD j) sys c obsBit guessBit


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
