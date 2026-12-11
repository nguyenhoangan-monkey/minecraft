module

public import Minecraft.Reconstructor

namespace CircuitIR

-- ============================================================================
-- Bit-packing and array helpers
-- ============================================================================

@[expose] public def setBit0 {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) : BitVec n :=
  if b then x ||| (1#n <<< i) else x

@[expose] public def getAt {α : Type} (a : Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

@[expose] public def setAt {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

theorem size_setAt {α : Type} (a : Array α) (i : Nat) (v : α) :
    (setAt a i v).size = a.size := by
  unfold setAt
  split
  · simp
  · rfl

theorem getAt_setAt {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) :
    getAt (setAt a i v) j d = if i = j then v else getAt a j d := by
  unfold setAt getAt
  rw [dite_eq_left hi]
  by_cases hij : i = j
  · subst hij
    simp [hi]
  · by_cases hj : j < a.size
    · simp [hj, hij]
    · simp [hj, hij]

theorem getAt_replicate {α : Type} (n r : Nat) (v : α) :
    getAt (Array.replicate n v) r v = v := by
  unfold getAt
  split
  · simp
  · rfl

theorem getLsbD_one_shiftLeft {n : Nat} (r j : Nat) (hr : r < n) :
    (1#n <<< r).getLsbD j = decide (r = j) := by
  rw [BitVec.getLsbD_shiftLeft]
  have h0 : 0 < n := by omega
  by_cases h : r = j
  · subst h
    have h1 : (1#n).getLsbD 0 = true := by
      rw [BitVec.getLsbD_one]
      simp [h0]
    simp [hr, h1]
  · by_cases hj : j < n
    · by_cases hlt : j < r
      · simp [hj, hlt, h]
      · have h1 : (1#n).getLsbD (j - r) = false := by
          rw [BitVec.getLsbD_one]
          simp [show j - r ≠ 0 by omega]
        simp [hj, hlt, h, h1]
    · simp [hj, h]

theorem getLsbD_or_one_shiftLeft {n : Nat} (m : BitVec n) (r j : Nat) (hr : r < n) :
    (m ||| (1#n <<< r)).getLsbD j = (m.getLsbD j || decide (r = j)) := by
  rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft r j hr]

theorem getLsbD_setBit0 {n : Nat} (x : BitVec n) (i j : Nat) (b : Bool) (hi : i < n) :
    (setBit0 x i b).getLsbD j = if i = j then (x.getLsbD j || b) else x.getLsbD j := by
  unfold setBit0
  cases b
  · simp
  · simp only [ite_true, getLsbD_or_one_shiftLeft x i j hi]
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
    cases gf2DotAux k u v <;> cases gf2DotAux k w v <;>
      cases u.getLsbD k <;> cases w.getLsbD k <;> cases v.getLsbD k <;> rfl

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
  | cons c rest ih =>
    simp only [hasCarry] at h
    split at h
    · subst_vars; simp
    · simp [ih h]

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

@[expose] public def evalStep {α : Type} [BitWord α] (st : Array α) : Step → Array α
  | .xor dst srcs =>
    let v := srcs.foldl (fun acc r => BitWord.bxor acc (getAt st r BitWord.zero)) BitWord.zero
    setAt st dst v
  | .carry2 dst x y =>
    let vx := getAt st x BitWord.zero
    let vy := getAt st y BitWord.zero
    setAt st dst (BitWord.band vx vy)
  | .carry3 dst x y cin =>
    let vx := getAt st x BitWord.zero
    let vy := getAt st y BitWord.zero
    let vc := getAt st cin BitWord.zero
    setAt st dst (BitWord.bor (BitWord.band vx vy) (BitWord.band vc (BitWord.bxor vx vy)))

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
  | r :: rs, i, acc => packRowsGo st rs (i + 1) (setBit0 acc i (getAt st r false))

@[expose] public def packRows (st : Array Bool) (rs : List Nat) : BitVec rs.length :=
  packRowsGo st rs 0 (0#rs.length)

@[expose] public def packTraceGo {n : Nat} (trace : Nat → Bool) :
    List Nat → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | r :: rs, i, acc => packTraceGo trace rs (i + 1) (setBit0 acc i (trace r))

@[expose] public def packTrace (trace : Nat → Bool) (rs : List Nat) : BitVec rs.length :=
  packTraceGo trace rs 0 (0#rs.length)

/-- Single-candidate Boolean evaluation returning the packed target bits. -/
@[expose] public def Circuit.evalBool (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packRows st sys.targets

/-- Lane-parallel bitsliced evaluation (tests `lane` guesses simultaneously). -/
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
    simp only [packRowsGo, packTraceGo]
    rw [h r (by simp)]
    exact ih (i + 1) _ (fun r' hr' => h r' (by simp [hr']))

theorem getLsbD_packTraceGo_lt {n : Nat} (trace : Nat → Bool)
    (rs : List Nat) (i k : Nat) (acc : BitVec n)
    (hbound : i + rs.length ≤ n) (hk : k < i) :
    (packTraceGo trace rs i acc).getLsbD k = acc.getLsbD k := by
  induction rs generalizing i acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [packTraceGo]
    have hi : i < n := by simp at hbound; omega
    have hbound' : i + 1 + rs.length ≤ n := by simp at hbound; omega
    rw [ih (i + 1) _ hbound' (by omega), getLsbD_setBit0 _ i k _ hi, ite_eq_right (by omega)]

theorem getLsbD_packTraceGo {n : Nat} (trace : Nat → Bool)
    (rs : List Nat) (i j : Nat) (acc : BitVec n)
    (hbound : i + rs.length ≤ n)
    (hzero : ∀ k, i ≤ k → acc.getLsbD k = false)
    (hj : j < rs.length) :
    (packTraceGo trace rs i acc).getLsbD (i + j) = trace rs[j] := by
  induction rs generalizing i j acc with
  | nil => simp at hj
  | cons r rs ih =>
    simp only [packTraceGo]
    have hi : i < n := by simp at hbound; omega
    have hbound' : i + 1 + rs.length ≤ n := by simp at hbound; omega
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [getLsbD_packTraceGo_lt trace rs (i + 1) i _ hbound' (by omega)]
      rw [getLsbD_setBit0 _ i i _ hi, ite_eq_left rfl, hzero i (Nat.le_refl i), Bool.false_or]
    | succ j' =>
      have hzero' : ∀ k, i + 1 ≤ k → (setBit0 acc i (trace r)).getLsbD k = false := by
        intro k hk
        rw [getLsbD_setBit0 _ i k _ hi, ite_eq_right (by omega)]
        exact hzero k (by omega)
      have hj' : j' < rs.length := by simp at hj; omega
      have heq : i + (j' + 1) = (i + 1) + j' := by omega
      rw [heq, List.getElem_cons_succ]
      exact ih (i + 1) j' _ hbound' hzero' hj'

public theorem getLsbD_packTrace (trace : Nat → Bool) (rs : List Nat)
    (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  simpa [packTrace] using
    getLsbD_packTraceGo trace rs 0 j (0#rs.length) (by omega)
      (fun _ _ => BitVec.getLsbD_zero) hj

-- ============================================================================
-- Executable Certificate Checker (`by decide`)
-- ============================================================================

@[expose] public def markKnown (n : Nat) : List Nat → BitVec n → Option (BitVec n)
  | [], k => some k
  | r :: rs, k =>
    if r < n then markKnown n rs (k ||| (1#n <<< r))
    else none

@[expose] public def checkStep (sys : LinearCarrySystem) (k : BitVec sys.nRows) :
    Step → Option (BitVec sys.nRows)
  | .xor dst srcs =>
    if dst < sys.nRows && srcs.all (fun r => k.getLsbD r) &&
       (srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) == sys.row dst) then
      some (k ||| (1#sys.nRows <<< dst))
    else
      none
  | .carry2 dst x y =>
    if dst < sys.nRows && k.getLsbD x && k.getLsbD y &&
       hasCarry sys.carries (.carry2 dst x y) then
      some (k ||| (1#sys.nRows <<< dst))
    else
      none
  | .carry3 dst x y cin =>
    if dst < sys.nRows && k.getLsbD x && k.getLsbD y && k.getLsbD cin &&
       hasCarry sys.carries (.carry3 dst x y cin) then
      some (k ||| (1#sys.nRows <<< dst))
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
  constructor
  · rw [size_setAt, hagree.1]
  · intro r hr
    rw [getLsbD_or_one_shiftLeft k dst r hdst, Bool.or_eq_true, decide_eq_true_eq] at hr
    have hdst' : dst < st.size := hagree.1 ▸ hdst
    rw [getAt_setAt st dst r v false hdst']
    by_cases heq : dst = r
    · subst heq
      simp [hv]
    · simp only [ite_eq_right heq]
      rcases hr with hk | hEq
      · exact hagree.2 r hk
      · exact absurd hEq heq

theorem loadBitsGo_agrees {n : Nat} (trace : Nat → Bool) (getBit : Nat → Bool)
    (rs : List Nat) (i : Nat) (st : Array Bool) (k k' : BitVec n)
    (hagree : Agrees n trace st k)
    (hmark : markKnown n rs k = some k')
    (hsrc : ∀ j (hj : j < rs.length), getBit (i + j) = trace rs[j]) :
    Agrees n trace (loadBitsGo getBit rs i st) k' := by
  induction rs generalizing i st k with
  | nil =>
    simp only [markKnown] at hmark
    cases hmark
    exact hagree
  | cons r rs ih =>
    simp only [markKnown] at hmark
    split at hmark
    · rename_i hr
      simp only [loadBitsGo]
      have hv : getBit i = trace r := by
        have h := hsrc 0 (by simp)
        rw [Nat.add_zero, List.getElem_cons_zero] at h
        exact h
      apply ih (i + 1) (setAt st r (getBit i)) (k ||| (1#n <<< r))
      · exact agrees_setAt hagree hr hv
      · exact hmark
      · intro j hj
        have h := hsrc (j + 1) (by simp; omega)
        have heq : i + (j + 1) = (i + 1) + j := by omega
        rw [heq, List.getElem_cons_succ] at h
        exact h
    · cases hmark

theorem evalXor_foldl (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (st : Array Bool) (srcs : List Nat) (accB : Bool) (accV : BitVec sys.nCols)
    (hacc : accB = gf2Dot accV basis)
    (hsrcs : ∀ r ∈ srcs, getAt st r false = sys.evalRow basis r) :
    srcs.foldl (fun acc r => Bool.xor acc (getAt st r false)) accB =
      gf2Dot (srcs.foldl (fun acc r => acc ^^^ sys.row r) accV) basis := by
  induction srcs generalizing accB accV with
  | nil => exact hacc
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [hacc, hsrcs r (by simp), LinearCarrySystem.evalRow, gf2Dot_xor]
    · intro r' hr'
      exact hsrcs r' (by simp [hr'])

theorem evalStep_agrees (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Array Bool) (k k' : BitVec sys.nRows) (s : Step)
    (hagree : Agrees sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    Agrees sys.nRows (sys.evalRow basis) (evalStep st s) k' := by
  cases s with
  | xor dst srcs =>
    simp only [checkStep] at hcheck
    split at hcheck
    · rename_i hcond
      cases hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hdst, hsrcs⟩, hvec⟩ := hcond
      simp only [evalStep, BitWord.zero, BitWord.bxor]
      apply agrees_setAt hagree hdst
      have hfold := evalXor_foldl sys basis st srcs false (0#sys.nCols)
        (gf2Dot_zero basis).symm (fun r hr => hagree.2 r (hsrcs r hr))
      rw [hfold, hvec, LinearCarrySystem.evalRow]
    · cases hcheck
  | carry2 dst x y =>
    simp only [checkStep] at hcheck
    split at hcheck
    · rename_i hcond
      cases hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hdst, hx⟩, hy⟩, hmem⟩ := hcond
      simp only [evalStep, BitWord.zero, BitWord.band]
      apply agrees_setAt hagree hdst
      have hrel := hcarries (.carry2 dst x y) (mem_of_hasCarry hmem)
      simp only [CarryRel.holds, carry2Val] at hrel
      rw [hagree.2 x hx, hagree.2 y hy, hrel]
    · cases hcheck
  | carry3 dst x y cin =>
    simp only [checkStep] at hcheck
    split at hcheck
    · rename_i hcond
      cases hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hdst, hx⟩, hy⟩, hcin⟩, hmem⟩ := hcond
      simp only [evalStep, BitWord.zero, BitWord.band, BitWord.bor, BitWord.bxor]
      apply agrees_setAt hagree hdst
      have hrel := hcarries (.carry3 dst x y cin) (mem_of_hasCarry hmem)
      simp only [CarryRel.holds, carry3Val] at hrel
      rw [hagree.2 x hx, hagree.2 y hy, hagree.2 cin hcin, hrel]
    · cases hcheck

theorem checkSteps_agrees (sys : LinearCarrySystem) (basis : BitVec sys.nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List Step) (st : Array Bool) (k k' : BitVec sys.nRows)
    (hagree : Agrees sys.nRows (sys.evalRow basis) st k)
    (hcheck : checkSteps sys k steps = some k') :
    Agrees sys.nRows (sys.evalRow basis) (steps.foldl evalStep st) k' := by
  induction steps generalizing st k with
  | nil =>
    simp only [checkSteps] at hcheck
    cases hcheck
    exact hagree
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k1 =>
      simp only [hstep] at hcheck
      simp only [List.foldl_cons]
      exact ih (evalStep st s) k1
        (evalStep_agrees sys basis hcarries st k k1 s hagree hstep) hcheck

/-- Any circuit accepted by `Circuit.check` faithfully reconstructs `sys.targets`
    from `sys.obs` and `c.guesses` for every basis vector satisfying `sys.carries`. -/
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
    simp only [h1] at hcheck
    cases h2 : markKnown sys.nRows c.guesses k1 with
    | none => simp [h2] at hcheck
    | some k2 =>
      simp only [h2] at hcheck
      cases h3 : checkSteps sys k2 c.steps with
      | none => simp [h3] at hcheck
      | some k3 =>
        simp only [h3, List.all_eq_true] at hcheck
        have ha0 : Agrees sys.nRows trace (Array.replicate sys.nRows false) (0#sys.nRows) :=
          ⟨by simp, fun _ hr => by simp at hr⟩
        have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
          sys.obs 0 (Array.replicate sys.nRows false) (0#sys.nRows) k1 ha0 h1
          (fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj)
        have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
          c.guesses 0 _ k1 k2 ha1 h2
          (fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj)
        have ha3 := checkSteps_agrees sys basis hcarries c.steps _ k2 k3 ha2 h3
        unfold Circuit.evalBool Circuit.evalState packRows packTrace
        exact packRowsGo_eq_packTraceGo _ trace sys.targets 0 (0#sys.targets.length)
          (fun r hr => ha3.2 r (hcheck r hr))

-- ============================================================================
-- Verified Bitsliced Lane Agreement (`BitVec lane` ↔ `Bool`)
-- ============================================================================

theorem setAt_getLsbD {lane : Nat}
    (stL : Array (BitVec lane)) (stB : Array Bool)
    (dst : Nat) (vL : BitVec lane) (vB : Bool) (j : Nat)
    (hsize : stL.size = stB.size)
    (hagree : ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false)
    (hv : vL.getLsbD j = vB) :
    (setAt stL dst vL).size = (setAt stB dst vB).size ∧
    ∀ r, (getAt (setAt stL dst vL) r (0#lane)).getLsbD j =
      getAt (setAt stB dst vB) r false := by
  constructor
  · rw [size_setAt, size_setAt, hsize]
  · intro r
    by_cases hdst : dst < stL.size
    · have hdstB : dst < stB.size := hsize ▸ hdst
      rw [getAt_setAt _ _ _ _ _ hdst, getAt_setAt _ _ _ _ _ hdstB]
      split
      · exact hv
      · exact hagree r
    · have hdstB : ¬ dst < stB.size := fun h => hdst (hsize.symm ▸ h)
      simp [setAt, hdst, hdstB, hagree r]

theorem loadBitsGo_getLsbD {lane : Nat}
    (getBitL : Nat → BitVec lane) (rs : List Nat) (i j : Nat)
    (stL : Array (BitVec lane)) (stB : Array Bool)
    (hsize : stL.size = stB.size)
    (hagree : ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false) :
    let stL' := loadBitsGo getBitL rs i stL
    let stB' := loadBitsGo (fun k => (getBitL k).getLsbD j) rs i stB
    stL'.size = stB'.size ∧
    ∀ r, (getAt stL' r (0#lane)).getLsbD j = getAt stB' r false := by
  induction rs generalizing i stL stB with
  | nil => exact ⟨hsize, hagree⟩
  | cons r rs ih =>
    simp only [loadBitsGo]
    have hstep := setAt_getLsbD stL stB r (getBitL i) ((getBitL i).getLsbD j) j hsize hagree rfl
    exact ih (i + 1) _ _ hstep.1 hstep.2

theorem evalXor_getLsbD {lane : Nat}
    (stL : Array (BitVec lane)) (stB : Array Bool) (srcs : List Nat)
    (accL : BitVec lane) (accB : Bool) (j : Nat)
    (hacc : accL.getLsbD j = accB)
    (hagree : ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false) :
    (srcs.foldl (fun acc r => acc ^^^ getAt stL r (0#lane)) accL).getLsbD j =
      srcs.foldl (fun acc r => Bool.xor acc (getAt stB r false)) accB := by
  induction srcs generalizing accL accB with
  | nil => exact hacc
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [BitVec.getLsbD_xor, hacc, hagree r]

theorem evalStep_getLsbD {lane : Nat}
    (stL : Array (BitVec lane)) (stB : Array Bool) (s : Step) (j : Nat)
    (hsize : stL.size = stB.size)
    (hagree : ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false) :
    (evalStep stL s).size = (evalStep stB s).size ∧
    ∀ r, (getAt (evalStep stL s) r (0#lane)).getLsbD j =
      getAt (evalStep stB s) r false := by
  cases s with
  | xor dst srcs =>
    simp only [evalStep, BitWord.zero, BitWord.bxor]
    exact setAt_getLsbD stL stB dst _ _ j hsize hagree
      (evalXor_getLsbD stL stB srcs (0#lane) false j BitVec.getLsbD_zero hagree)
  | carry2 dst x y =>
    simp only [evalStep, BitWord.zero, BitWord.band]
    exact setAt_getLsbD stL stB dst _ _ j hsize hagree
      (by rw [BitVec.getLsbD_and, hagree x, hagree y])
  | carry3 dst x y cin =>
    simp only [evalStep, BitWord.zero, BitWord.band, BitWord.bor, BitWord.bxor]
    exact setAt_getLsbD stL stB dst _ _ j hsize hagree
      (by rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
              BitVec.getLsbD_xor, hagree x, hagree y, hagree cin])

/-- Every lane `j` of a bitsliced `BitVec lane` evaluation matches Boolean evaluation. -/
public theorem Circuit.evalState_getLsbD {lane : Nat}
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → BitVec lane) (guessBit : Nat → BitVec lane) (j : Nat) :
    let stL := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => (obsBit i).getLsbD j) (fun i => (guessBit i).getLsbD j)
    stL.size = stB.size ∧ ∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false := by
  unfold Circuit.evalState
  simp only [BitWord.zero]
  have h0 : (Array.replicate sys.nRows (0#lane)).size = (Array.replicate sys.nRows false).size ∧
      ∀ r, (getAt (Array.replicate sys.nRows (0#lane)) r (0#lane)).getLsbD j =
        getAt (Array.replicate sys.nRows false) r false := by
    refine ⟨by simp, fun r => ?_⟩
    rw [getAt_replicate, getAt_replicate, BitVec.getLsbD_zero]
  have h1 := loadBitsGo_getLsbD obsBit sys.obs 0 j _ _ h0.1 h0.2
  have h2 := loadBitsGo_getLsbD guessBit c.guesses 0 j _ _ h1.1 h1.2
  suffices ∀ (steps : List Step) (stL : Array (BitVec lane)) (stB : Array Bool),
      stL.size = stB.size →
      (∀ r, (getAt stL r (0#lane)).getLsbD j = getAt stB r false) →
      (steps.foldl evalStep stL).size = (steps.foldl evalStep stB).size ∧
      ∀ r, (getAt (steps.foldl evalStep stL) r (0#lane)).getLsbD j =
        getAt (steps.foldl evalStep stB) r false by
    exact this c.steps _ _ h2.1 h2.2
  intro steps
  induction steps with
  | nil => intro stL stB hs ha; exact ⟨hs, ha⟩
  | cons s ss ih =>
    intro stL stB hs ha
    simp only [List.foldl_cons]
    have hstep := evalStep_getLsbD stL stB s j hs ha
    exact ih _ _ hstep.1 hstep.2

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

/-- Turn any checked `Circuit` for `sys` into a verified `BitReconstructor f k`. -/
@[expose] public def SystemModel.mkReconstructor
    {sys : LinearCarrySystem} {In Out : Type} {f : In → Out}
    (model : SystemModel sys f) (c : Circuit) (h : c.check sys = true) :
    BitReconstructor f c.guesses.length where
  reconstruct y g := model.packTarget (c.evalBool sys (model.extractObs y) g)
  witness x       := packTrace (sys.evalRow (model.basisOf x)) c.guesses
  complete x      := by
    rw [model.obs_ok x]
    rw [c.check_sound sys h (model.basisOf x) (model.carries_ok x)]
    exact model.target_ok x

-- ============================================================================
-- CUDA / C Emitter Directly From Verified Circuits
-- ============================================================================

@[expose] public def Circuit.emitCuda (c : Circuit) (rowName : Nat → String) : String :=
  let guessLines := c.guesses.zipIdx.map fun (r, i) =>
    s!"{rowName r} = guess_bits[{i}];"
  let stepLines := c.steps.map fun
    | .xor dst srcs =>
      let rhs := String.intercalate " ^ " (srcs.map rowName)
      s!"{rowName dst} = {rhs};"
    | .carry2 dst x y =>
      s!"{rowName dst} = {rowName x} & {rowName y};"
    | .carry3 dst x y cin =>
      let (a, b, k) := (rowName x, rowName y, rowName cin)
      s!"{rowName dst} = (({a} & {b}) | ({b} & {k}) | ({a} & {k}));"
  String.intercalate "\n" (guessLines ++ stepLines)

end CircuitIR
