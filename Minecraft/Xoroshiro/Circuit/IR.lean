module

public import Minecraft.Reconstructor

-- ============================================================================
-- Bit-packing and array helpers
-- ============================================================================

@[expose] public def setBitZero {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) : BitVec n :=
  if b then x ||| (1#n <<< i) else x

@[expose] public def getAt {α : Type} (a : Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

@[expose] public def setAt {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

public theorem size_setAt {α : Type} (a : Array α) (i : Nat) (v : α) :
    (setAt a i v).size = a.size := by
  unfold setAt; split <;> simp

public theorem setAt_of_not_lt {α : Type} {a : Array α} {i : Nat} (v : α)
    (hi : ¬ i < a.size) : setAt a i v = a := by
  simp [setAt, hi]

public theorem getAt_setAt {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) :
    getAt (setAt a i v) j d = if i = j then v else getAt a j d := by
  by_cases hij : i = j
  · subst hij; simp [setAt, getAt, hi]
  · by_cases hj : j < a.size <;> simp [setAt, getAt, hi, hij, hj]

public theorem getAt_replicate {α : Type} (n r : Nat) (v : α) :
    getAt (Array.replicate n v) r v = v := by
  unfold getAt; split <;> simp

theorem getLsbD_or_one_shiftLeft {n : Nat} (m : BitVec n) (r j : Nat) (hr : r < n) :
    (m ||| (1#n <<< r)).getLsbD j = (m.getLsbD j || decide (r = j)) := by
  change (m ||| BitVec.twoPow n r).getLsbD j = _
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hr]

theorem getLsbD_setBit0 {n : Nat} (x : BitVec n) (i j : Nat) (b : Bool) (hi : i < n) :
    (setBitZero x i b).getLsbD j = if i = j then (x.getLsbD j || b) else x.getLsbD j := by
  cases b
  · simp [setBitZero]
  · simp only [setBitZero, ↓reduceIte, getLsbD_or_one_shiftLeft x i j hi]
    by_cases h : i = j <;> simp [h]

-- ============================================================================
-- BitWord abstraction (Bool, BitVec lane, UInt64)
-- ============================================================================

public class BitWord (α : Type) where
  zero : α
  band : α → α → α
  bor  : α → α → α
  bxor : α → α → α

public instance : BitWord Bool where
  zero := false
  band := Bool.and
  bor  := Bool.or
  bxor := Bool.xor

public instance {w : Nat} : BitWord (BitVec w) where
  zero := 0#w
  band := (· &&& ·)
  bor  := (· ||| ·)
  bxor := (· ^^^ ·)

public instance : BitWord UInt64 where
  zero := 0
  band := (· &&& ·)
  bor  := (· ||| ·)
  bxor := (· ^^^ ·)

-- ============================================================================
-- GF(2) inner product
-- ============================================================================

@[expose] public def gf2DotAux {m : Nat} : Nat → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

@[expose] public def gf2Dot {m : Nat} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

public theorem gf2DotAux_zero {m : Nat} (k : Nat) (v : BitVec m) :
    gf2DotAux k (0#m) v = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih]

public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
    gf2Dot (0#m) v = false :=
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
    gf2Dot (u ^^^ w) v = Bool.xor (gf2Dot u v) (gf2Dot w v) :=
  gf2DotAux_xor m u w v

-- ============================================================================
-- Linear + Carry System (ARX / GF(2))
-- ============================================================================

@[expose] public def carry2Val (x y : Bool) : Bool :=
  x && y

@[expose] public def carry3Val (x y cin : Bool) : Bool :=
  (x && y) || (cin && Bool.xor x y)

public inductive CarryRel where
  | carry2 (dst x y : Nat)
  | carry3 (dst x y cin : Nat)
deriving Repr, DecidableEq

@[expose] public def CarryRel.holds (trace : Nat → Bool) : CarryRel → Prop
  | .carry2 dst x y     => trace dst = carry2Val (trace x) (trace y)
  | .carry3 dst x y cin => trace dst = carry3Val (trace x) (trace y) (trace cin)

@[expose] public def hasCarry (cs : List CarryRel) (rel : CarryRel) : Bool :=
  match cs with
  | [] => false
  | c :: rest => if c = rel then true else hasCarry rest rel

theorem mem_of_hasCarry {cs : List CarryRel} {rel : CarryRel}
    (h : hasCarry cs rel = true) : rel ∈ cs := by
  induction cs with
  | nil => simp [hasCarry] at h
  | cons c rest ih => simp only [hasCarry] at h; split at h <;> simp_all

/-- Generic ARX / GF(2) constraint system:
    - `nCols` basis bits (`COL_ORDER`)
    - `nRows` trace bits (`ROW_ORDER`), each a GF(2) linear combination of basis bits
    - `carries`: nonlinear 2- or 3-input carry identities linking trace bits
    - `obs`: trace indices observed from the PRNG output
    - `targets`: trace indices whose bits reconstruct the secret input -/
public structure LinearCarrySystem where
  nRows   : Nat
  nCols   : Nat
  rows    : Array (BitVec nCols)
  carries : List CarryRel
  obs     : List Nat
  targets : List Nat
deriving Repr, DecidableEq

@[expose] public def LinearCarrySystem.row (sys : LinearCarrySystem) (r : Nat) :
    BitVec sys.nCols :=
  getAt sys.rows r (0#sys.nCols)

@[expose] public def LinearCarrySystem.evalRow (sys : LinearCarrySystem)
    (basis : BitVec sys.nCols) (r : Nat) : Bool :=
  gf2Dot (sys.row r) basis

-- ============================================================================
-- Circuit IR and Polymorphic Evaluation
-- ============================================================================

public inductive Step where
  | xor    (dst : Nat) (srcs : List Nat)
  | carry2 (dst x y : Nat)
  | carry3 (dst x y cin : Nat)
deriving Repr, DecidableEq

public structure Circuit where
  guesses : List Nat
  steps   : List Step
deriving Repr, DecidableEq

@[expose] public def loadBitsGo {α : Type} (getBit : Nat → α) :
    List Nat → Nat → Array α → Array α
  | [], _, st => st
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (setAt st r (getBit i))

@[expose] public def Step.dst : Step → Nat
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def Step.inputs : Step → List Nat
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def Step.value {α : Type} [BitWord α] (get : Nat → α) : Step → α
  | .xor _ srcs => srcs.foldl (fun acc r => BitWord.bxor acc (get r)) BitWord.zero
  | .carry2 _ x y => BitWord.band (get x) (get y)
  | .carry3 _ x y cin =>
    BitWord.bor (BitWord.band (get x) (get y)) (BitWord.band (get cin) (BitWord.bxor (get x) (get y)))

@[expose] public def Step.justified (sys : LinearCarrySystem) : Step → Bool
  | .xor dst srcs => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) == sys.row dst
  | .carry2 dst x y => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

@[expose] public def evalStep {α : Type} [BitWord α] (st : Array α) (s : Step) : Array α :=
  setAt st s.dst (s.value (getAt st · BitWord.zero))

@[expose] public def Circuit.evalState {α : Type} [BitWord α]
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → α) (guessBit : Nat → α) : Array α :=
  let st0 := Array.replicate sys.nRows BitWord.zero
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  c.steps.foldl evalStep st2

@[expose] public def packRowsGo {n : Nat} (st : Array Bool) :
    List Nat → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | r :: rs, i, acc => packRowsGo st rs (i + 1) (setBitZero acc i (getAt st r false))

@[expose] public def packRows (st : Array Bool) (rs : List Nat) : BitVec rs.length :=
  packRowsGo st rs 0 (0#rs.length)

@[expose] public def packTraceGo {n : Nat} (trace : Nat → Bool) :
    List Nat → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | r :: rs, i, acc => packTraceGo trace rs (i + 1) (setBitZero acc i (trace r))

@[expose] public def packTrace (trace : Nat → Bool) (rs : List Nat) : BitVec rs.length :=
  packTraceGo trace rs 0 (0#rs.length)

@[expose] public def Circuit.evalBool (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packRows st sys.targets

@[expose] public def Circuit.evalLanes {lane : Nat} (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array (BitVec lane)) :
    Array (BitVec lane) :=
  let obsBit i := if obs.getLsbD i then BitVec.allOnes lane else 0#lane
  let guessBit i := getAt guesses i (0#lane)
  let st := c.evalState sys obsBit guessBit
  sys.targets.toArray.map (fun r => getAt st r (0#lane))

-- ============================================================================
-- Trace packing lemmas
-- ============================================================================

theorem packRowsGo_eq_packTraceGo {n : Nat} (st : Array Bool) (trace : Nat → Bool)
    (rs : List Nat) (i : Nat) (acc : BitVec n)
    (h : ∀ r ∈ rs, getAt st r false = trace r) :
    packRowsGo st rs i acc = packTraceGo trace rs i acc := by
  induction rs generalizing i acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [packRowsGo, packTraceGo, h r (by simp)]
    exact ih (i + 1) _ fun r' hr' => h r' (by simp [hr'])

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
        simp only [h1, h2, h3, and_self, ↓reduceIte, ↓reduceDIte]
        have hget : ∀ m (_ : m = k - i) (h : m < (r :: rs).length),
            (r :: rs)[m]'h = rs[k - (i + 1)]'(by omega) := by
          rintro (_ | m) hm h
          · omega
          · simp only [List.getElem_cons_succ]; congr 1; omega
        rw [hget (k - i) rfl]
      · have h3 : ¬ (i ≤ k ∧ k < i + (rs.length + 1)) := by omega
        simp [h1, h2, h3]

public theorem getLsbD_packTrace (trace : Nat → Bool) (rs : List Nat)
    (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  simpa [packTrace, hj] using getLsbD_packTraceGo trace rs 0 j (0#rs.length) (by omega)

-- ============================================================================
-- Executable Certificate Checker (`by decide`)
-- ============================================================================

@[expose] public def markKnown (n : Nat) : List Nat → BitVec n → Option (BitVec n)
  | [], k => some k
  | r :: rs, k =>
    if r < n then markKnown n rs (k ||| (1#n <<< r))
    else none

@[expose] public def checkStep (sys : LinearCarrySystem) (k : BitVec sys.nRows) (s : Step) :
    Option (BitVec sys.nRows) :=
  if s.dst < sys.nRows && s.inputs.all (k.getLsbD ·) && s.justified sys then
    some (k ||| (1#sys.nRows <<< s.dst))
  else
    none

@[expose] public def checkSteps (sys : LinearCarrySystem) (k : BitVec sys.nRows) :
    List Step → Option (BitVec sys.nRows)
  | [] => some k
  | s :: ss =>
    match checkStep sys k s with
    | none => none
    | some k' => checkSteps sys k' ss

@[expose] public def Circuit.check (sys : LinearCarrySystem) (c : Circuit) : Bool :=
  match markKnown sys.nRows sys.obs (0#sys.nRows) with
  | none => false
  | some k1 =>
    match markKnown sys.nRows c.guesses k1 with
    | none => false
    | some k2 =>
      match checkSteps sys k2 c.steps with
      | none => false
      | some k3 => sys.targets.all (fun r => k3.getLsbD r)

-- ============================================================================
-- Master Soundness Proof
-- ============================================================================

def Agrees (n : Nat) (trace : Nat → Bool) (st : Array Bool) (known : BitVec n) : Prop :=
  st.size = n ∧ ∀ r, known.getLsbD r = true → getAt st r false = trace r

theorem agrees_setAt {n : Nat} {trace : Nat → Bool} {st : Array Bool} {k : BitVec n}
    {dst : Nat} {v : Bool}
    (hagree : Agrees n trace st k) (hdst : dst < n) (hv : v = trace dst) :
    Agrees n trace (setAt st dst v) (k ||| (1#n <<< dst)) := by
  refine ⟨by rw [size_setAt, hagree.1], fun r hr => ?_⟩
  rw [getLsbD_or_one_shiftLeft k dst r hdst, Bool.or_eq_true, decide_eq_true_eq] at hr
  rw [getAt_setAt st dst r v false (hagree.1 ▸ hdst)]
  split
  · subst_vars; rfl
  · exact hagree.2 r (hr.resolve_right ‹_›)

theorem loadBitsGo_agrees {n : Nat} (trace : Nat → Bool) (getBit : Nat → Bool)
    (rs : List Nat) (i : Nat) (st : Array Bool) (k k' : BitVec n)
    (hagree : Agrees n trace st k)
    (hmark : markKnown n rs k = some k')
    (hsrc : ∀ j (hj : j < rs.length), getBit (i + j) = trace rs[j]) :
    Agrees n trace (loadBitsGo getBit rs i st) k' := by
  induction rs generalizing i st k with
  | nil => cases hmark; exact hagree
  | cons r rs ih =>
    simp only [markKnown] at hmark
    split at hmark
    · refine ih (i + 1) _ _ (agrees_setAt hagree ‹_›
          (by have h0 : getBit (i + 0) = trace r := hsrc 0 (by simp); simpa using h0)) hmark
        fun j hj => ?_
      have hj' : getBit (i + (j + 1)) = trace rs[j] := hsrc (j + 1) (by simp; omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at hj'
    · cases hmark

theorem Step.value_congr {α : Type} [BitWord α] (s : Step) {get₁ get₂ : Nat → α}
    (h : ∀ r ∈ s.inputs, get₁ r = get₂ r) : s.value get₁ = s.value get₂ := by
  cases s with
  | xor _ srcs => exact List.foldl_rel (r := Eq) rfl fun r hr _ _ hacc => by rw [hacc, h r hr]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp_all [Step.inputs, Step.value]

theorem Step.value_trace (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (s : Step) (hjust : s.justified sys = true) :
    s.value (sys.evalRow basis) = sys.evalRow basis s.dst := by
  cases s with
  | xor dst srcs =>
    simp only [Step.justified, beq_iff_eq] at hjust
    have hfold :
        srcs.foldl (fun b r => Bool.xor b (sys.evalRow basis r)) (gf2Dot (0#sys.nCols) basis) =
          gf2Dot (srcs.foldl (fun v r => v ^^^ sys.row r) (0#sys.nCols)) basis :=
      List.foldl_hom (gf2Dot · basis) fun v r => (gf2Dot_xor v (sys.row r) basis).symm
    simpa [Step.value, Step.dst, BitWord.zero, BitWord.bxor, LinearCarrySystem.evalRow,
      gf2Dot_zero, hjust] using hfold
  | carry2 dst x y | carry3 dst x y cin =>
    simpa [Step.value, Step.dst, CarryRel.holds, carry2Val, carry3Val,
      BitWord.band, BitWord.bor, BitWord.bxor] using (hcarries _ (mem_of_hasCarry hjust)).symm

theorem evalStep_agrees (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Array Bool) (k k' : BitVec sys.nRows) (s : Step)
    (hagree : Agrees sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    Agrees sys.nRows (sys.evalRow basis) (evalStep st s) k' := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, and_assoc] at hcheck
  obtain ⟨hdst, hinputs, hjust, rfl⟩ := hcheck
  exact agrees_setAt hagree hdst
    ((s.value_congr fun r hr => hagree.2 r (hinputs r hr)).trans
      (s.value_trace sys basis hcarries hjust))

theorem checkSteps_agrees (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List Step) (st : Array Bool) (k k' : BitVec sys.nRows)
    (hagree : Agrees sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkSteps sys k steps = some k') :
    Agrees sys.nRows (sys.evalRow basis) (steps.foldl evalStep st) k' := by
  induction steps generalizing st k with
  | nil => cases hcheck; exact hagree
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k1 =>
      exact ih _ k1 (evalStep_agrees sys basis hcarries st k k1 s hagree hstep)
        (by simpa [hstep] using hcheck)

public theorem Circuit.check_sound (sys : LinearCarrySystem) (c : Circuit)
    (hcheck : c.check sys = true)
    (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis)) :
    let trace := sys.evalRow basis
    c.evalBool sys (packTrace trace sys.obs) (packTrace trace c.guesses) =
      packTrace trace sys.targets := by
  intro trace
  unfold Circuit.check at hcheck
  cases h1 : markKnown sys.nRows sys.obs (0#sys.nRows) with
  | none => simp [h1] at hcheck
  | some k1 =>
  cases h2 : markKnown sys.nRows c.guesses k1 with
  | none => simp [h1, h2] at hcheck
  | some k2 =>
  cases h3 : checkSteps sys k2 c.steps with
  | none => simp [h1, h2, h3] at hcheck
  | some k3 =>
    simp only [h1, h2, h3, List.all_eq_true] at hcheck
    have ha0 : Agrees sys.nRows trace (Array.replicate sys.nRows false) (0#sys.nRows) :=
      ⟨by simp, fun _ hr => by simp at hr⟩
    have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
      sys.obs 0 _ _ k1 ha0 h1 fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj
    have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
      c.guesses 0 _ k1 k2 ha1 h2 fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj
    have ha3 := checkSteps_agrees sys basis hcarries c.steps _ k2 k3 ha2 h3
    exact packRowsGo_eq_packTraceGo _ trace sys.targets 0 _
      fun r hr => ha3.2 r (hcheck r hr)

-- ============================================================================
-- Verified Bitsliced Lane Agreement (`BitVec lane` ↔ `Bool`)
-- ============================================================================
public structure BitWordHom (α β : Type) [BitWord α] [BitWord β] where
  toFun    : α → β
  map_zero : toFun BitWord.zero = BitWord.zero
  map_band : ∀ x y, toFun (BitWord.band x y) = BitWord.band (toFun x) (toFun y)
  map_bor  : ∀ x y, toFun (BitWord.bor x y)  = BitWord.bor (toFun x) (toFun y)
  map_bxor : ∀ x y, toFun (BitWord.bxor x y) = BitWord.bxor (toFun x) (toFun y)

def StateRel {α β : Type} [BitWord α] [BitWord β]
    (φ : BitWordHom α β) (stA : Array α) (stB : Array β) : Prop :=
  stA.size = stB.size ∧
  ∀ r, φ.toFun (getAt stA r BitWord.zero) = getAt stB r BitWord.zero

def BitWordHom.getLsbD {lane : Nat} (j : Nat) : BitWordHom (BitVec lane) Bool where
  toFun x  := x.getLsbD j
  map_zero := by simp [BitWord.zero]
  map_band := fun _ _ => by simp [BitWord.band]
  map_bor  := fun _ _ => by simp [BitWord.bor]
  map_bxor := fun _ _ => by simp [BitWord.bxor]

theorem Step.value_hom {α β : Type} [BitWord α] [BitWord β] (φ : BitWordHom α β)
    (s : Step) (get : Nat → α) :
    φ.toFun (s.value get) = s.value (fun r => φ.toFun (get r)) := by
  cases s with
  | xor _ srcs =>
    exact List.foldl_rel (r := fun a b => φ.toFun a = b) φ.map_zero
      fun _ _ _ _ hacc => by rw [φ.map_bxor, hacc]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp [Step.value, φ.map_band, φ.map_bor, φ.map_bxor]

section StateRel
variable {α β : Type} [BitWord α] [BitWord β] {φ : BitWordHom α β}

theorem stateRel_setAt {stA : Array α} {stB : Array β} {vA : α} {vB : β}
    (h : StateRel φ stA stB) (dst : Nat) (hv : φ.toFun vA = vB) :
    StateRel φ (setAt stA dst vA) (setAt stB dst vB) := by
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

public theorem Circuit.evalState_hom {α β : Type} [BitWord α] [BitWord β]
    (φ : BitWordHom α β) (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → α) (guessBit : Nat → α) :
    let stA := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => φ.toFun (obsBit i)) (fun i => φ.toFun (guessBit i))
    stA.size = stB.size ∧ ∀ r, φ.toFun (getAt stA r BitWord.zero) = getAt stB r BitWord.zero :=
  List.foldl_rel (r := StateRel φ)
    (loadBitsGo_stateRel guessBit c.guesses 0
      (loadBitsGo_stateRel obsBit sys.obs 0
        ⟨by simp, fun _ => by simp [getAt_replicate, φ.map_zero]⟩))
    fun s _ _ _ h =>
      stateRel_setAt h s.dst ((s.value_hom φ _).trans (s.value_congr fun r _ => h.2 r))

public theorem Circuit.evalState_getLsbD {lane : Nat}
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → BitVec lane) (guessBit : Nat → BitVec lane) (j : Nat) :
    let stL := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => (obsBit i).getLsbD j) (fun i => (guessBit i).getLsbD j)
    stL.size = stB.size ∧ ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false := by
  simpa only [BitWordHom.getLsbD, BitWord.zero] using
    Circuit.evalState_hom (BitWordHom.getLsbD j) sys c obsBit guessBit

-- ============================================================================
-- Connecting Any PRNG / Function to `BitReconstructor`
-- ============================================================================

/-- Proof obligation tying a concrete function `f : In → Out` to a `LinearCarrySystem`.
    Proved once per PRNG family (or observation layout), then reused across all circuits. -/
public structure SystemModel (sys : LinearCarrySystem) {In Out : Type} (f : In → Out) where
  basisOf    : In → BitVec sys.nCols
  extractObs : Out → BitVec sys.obs.length
  packTarget : BitVec sys.targets.length → In
  carries_ok : ∀ x, ∀ rel ∈ sys.carries, rel.holds (sys.evalRow (basisOf x))
  obs_ok     : ∀ x, extractObs (f x) = packTrace (sys.evalRow (basisOf x)) sys.obs
  target_ok  : ∀ x, packTarget (packTrace (sys.evalRow (basisOf x)) sys.targets) = x

@[expose] public def SystemModel.mkReconstructor
    {sys : LinearCarrySystem} {In Out : Type} {f : In → Out}
    (model : SystemModel sys f) (c : Circuit) (h : c.check sys = true) :
    BitReconstructor f c.guesses.length where
  reconstruct y g := model.packTarget (c.evalBool sys (model.extractObs y) g)
  witness x       := packTrace (sys.evalRow (model.basisOf x)) c.guesses
  complete x      := by
    rw [model.obs_ok x, c.check_sound sys h (model.basisOf x) (model.carries_ok x),
      model.target_ok x]
