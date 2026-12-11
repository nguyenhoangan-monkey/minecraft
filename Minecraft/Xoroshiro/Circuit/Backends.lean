module

public import Minecraft.Xoroshiro.Circuit.IR

namespace CircuitIR

-- ============================================================================
-- Local array helpers (avoids needing lemmas from CircuitIR)
-- ============================================================================

theorem size_setAt' {α : Type} (a : Array α) (i : Nat) (v : α) :
    (setAt a i v).size = a.size := by
  unfold setAt
  split <;> simp

theorem getAt_setAt' {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) :
    getAt (setAt a i v) j d = if i = j then v else getAt a j d := by
  unfold setAt getAt
  rw [dite_eq_left hi]
  by_cases hij : i = j
  · subst hij; simp [hi]
  · by_cases hj : j < a.size
    · simp [hj, hij]
    · simp [hj, hij]

theorem getAt_replicate' {α : Type} (n r : Nat) (v : α) :
    getAt (Array.replicate n v) r v = v := by
  unfold getAt
  split <;> simp

-- ============================================================================
-- 1. Verified 64-Lane Bitsliced `UInt64` CPU Evaluator
-- ============================================================================

@[expose] public def Circuit.evalUInt64 (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array UInt64) : Array UInt64 :=
  let obsBit i := if obs.getLsbD i then (0xffffffffffffffff : UInt64) else 0
  let guessBit i := getAt guesses i 0
  let st := c.evalState sys obsBit guessBit
  sys.targets.toArray.map (fun r => getAt st r 0)

theorem setAt_toBitVec
    (stU : Array UInt64) (stB : Array (BitVec 64))
    (dst : Nat) (vU : UInt64) (vB : BitVec 64)
    (hsize : stU.size = stB.size)
    (hagree : ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64))
    (hv : vU.toBitVec = vB) :
    (setAt stU dst vU).size = (setAt stB dst vB).size ∧
    ∀ r, (getAt (setAt stU dst vU) r 0).toBitVec =
      getAt (setAt stB dst vB) r (0#64) := by
  constructor
  · rw [size_setAt', size_setAt', hsize]
  · intro r
    by_cases hdst : dst < stU.size
    · have hdstB : dst < stB.size := hsize ▸ hdst
      rw [getAt_setAt' _ _ _ _ _ hdst, getAt_setAt' _ _ _ _ _ hdstB]
      split
      · exact hv
      · exact hagree r
    · have hdstB : ¬ dst < stB.size := fun h => hdst (hsize.symm ▸ h)
      simp [setAt, hdst, hdstB, hagree r]

theorem loadBitsGo_toBitVec
    (getBitU : Nat → UInt64) (rs : List Nat) (i : Nat)
    (stU : Array UInt64) (stB : Array (BitVec 64))
    (hsize : stU.size = stB.size)
    (hagree : ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64)) :
    let stU' := loadBitsGo getBitU rs i stU
    let stB' := loadBitsGo (fun k => (getBitU k).toBitVec) rs i stB
    stU'.size = stB'.size ∧
    ∀ r, (getAt stU' r 0).toBitVec = getAt stB' r (0#64) := by
  induction rs generalizing i stU stB with
  | nil => exact ⟨hsize, hagree⟩
  | cons r rs ih =>
    simp only [loadBitsGo]
    have hstep := setAt_toBitVec stU stB r (getBitU i) (getBitU i).toBitVec hsize hagree rfl
    exact ih (i + 1) _ _ hstep.1 hstep.2

theorem evalXor_toBitVec
    (stU : Array UInt64) (stB : Array (BitVec 64)) (srcs : List Nat)
    (accU : UInt64) (accB : BitVec 64)
    (hacc : accU.toBitVec = accB)
    (hagree : ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64)) :
    (srcs.foldl (fun acc r => acc ^^^ getAt stU r 0) accU).toBitVec =
      srcs.foldl (fun acc r => acc ^^^ getAt stB r (0#64)) accB := by
  induction srcs generalizing accU accB with
  | nil => exact hacc
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [UInt64.toBitVec_xor, hacc, hagree r]

theorem evalStep_toBitVec
    (stU : Array UInt64) (stB : Array (BitVec 64)) (s : Step)
    (hsize : stU.size = stB.size)
    (hagree : ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64)) :
    (evalStep stU s).size = (evalStep stB s).size ∧
    ∀ r, (getAt (evalStep stU s) r 0).toBitVec = getAt (evalStep stB s) r (0#64) := by
  cases s with
  | xor dst srcs =>
    simp only [evalStep, BitWord.zero, BitWord.bxor]
    exact setAt_toBitVec stU stB dst _ _ hsize hagree
      (evalXor_toBitVec stU stB srcs 0 (0#64) rfl hagree)
  | carry2 dst x y =>
    simp only [evalStep, BitWord.zero, BitWord.band]
    exact setAt_toBitVec stU stB dst _ _ hsize hagree
      (by rw [UInt64.toBitVec_and, hagree x, hagree y])
  | carry3 dst x y cin =>
    simp only [evalStep, BitWord.zero, BitWord.band, BitWord.bor, BitWord.bxor]
    exact setAt_toBitVec stU stB dst _ _ hsize hagree
      (by rw [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and,
              UInt64.toBitVec_xor, hagree x, hagree y, hagree cin])

/-- `UInt64` evaluation agrees bit-for-bit with `BitVec 64` evaluation. -/
public theorem Circuit.evalState_u64_toBitVec
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → UInt64) (guessBit : Nat → UInt64) :
    let stU := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => (obsBit i).toBitVec) (fun i => (guessBit i).toBitVec)
    stU.size = stB.size ∧ ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64) := by
  unfold Circuit.evalState
  simp only [BitWord.zero]
  have h0 : (Array.replicate sys.nRows (0 : UInt64)).size =
      (Array.replicate sys.nRows (0#64)).size ∧
      ∀ r, (getAt (Array.replicate sys.nRows (0 : UInt64)) r 0).toBitVec =
        getAt (Array.replicate sys.nRows (0#64)) r (0#64) := by
    refine ⟨by simp, fun r => ?_⟩
    rw [getAt_replicate', getAt_replicate']
    rfl
  have h1 := loadBitsGo_toBitVec obsBit sys.obs 0 _ _ h0.1 h0.2
  have h2 := loadBitsGo_toBitVec guessBit c.guesses 0 _ _ h1.1 h1.2
  suffices ∀ (steps : List Step) (stU : Array UInt64) (stB : Array (BitVec 64)),
      stU.size = stB.size →
      (∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64)) →
      (steps.foldl evalStep stU).size = (steps.foldl evalStep stB).size ∧
      ∀ r, (getAt (steps.foldl evalStep stU) r 0).toBitVec =
        getAt (steps.foldl evalStep stB) r (0#64) by
    exact this c.steps _ _ h2.1 h2.2
  intro steps
  induction steps with
  | nil => intro stU stB hs ha; exact ⟨hs, ha⟩
  | cons s ss ih =>
    intro stU stB hs ha
    simp only [List.foldl_cons]
    have hstep := evalStep_toBitVec stU stB s hs ha
    exact ih _ _ hstep.1 hstep.2

/-- Every lane `j < 64` of `UInt64` bitsliced evaluation matches `Bool` evaluation. -/
public theorem Circuit.evalState_u64_getLsbD
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → UInt64) (guessBit : Nat → UInt64) (j : Nat) :
    let stU := c.evalState sys obsBit guessBit
    let stBool := c.evalState sys
      (fun i => (obsBit i).toBitVec.getLsbD j)
      (fun i => (guessBit i).toBitVec.getLsbD j)
    ∀ r, (getAt stU r 0).toBitVec.getLsbD j = getAt stBool r false := by
  intro stU stBool r
  have hU := (c.evalState_u64_toBitVec sys obsBit guessBit).2 r
  have hB := (c.evalState_getLsbD (lane := 64) sys
    (fun i => (obsBit i).toBitVec) (fun i => (guessBit i).toBitVec) j).2 r
  rw [hU, hB]

-- ============================================================================
-- 2. 64-Way Bitsliced CPU Brute-Force Sweeper
-- ============================================================================

public def laneMasks64 : Array UInt64 := #[
  0xaaaaaaaaaaaaaaaa, -- bit 0
  0xcccccccccccccccc, -- bit 1
  0xf0f0f0f0f0f0f0f0, -- bit 2
  0xff00ff00ff00ff00, -- bit 3
  0xffff0000ffff0000, -- bit 4
  0xffffffff00000000  -- bit 5
]

/-- Extracts candidate `lane` (`0..63`) from bitsliced target words. -/
@[expose] public def extractLane64 (words : Array UInt64) (lane : Nat) : BitVec words.size :=
  Id.run do
    let mut acc : BitVec words.size := 0#words.size
    let shift := UInt64.ofNat lane
    for i in [:words.size] do
      let bit := (((getAt words i 0) >>> shift) &&& 1) == 1
      acc := setBit0 acc i bit
    return acc

/-- Evaluates all `2^k` guesses in 64-candidate `UInt64` chunks and collects
    candidates accepted by `accept`. -/
@[expose] public def Circuit.solveAllUInt64 {α : Type}
    (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length)
    (accept : BitVec sys.targets.length → Option α) : List α :=
  Id.run do
    let k := c.guesses.length
    let total := 1 <<< k
    let nChunks := (total + 63) / 64
    let mut results : List α := []
    for chunk in [:nChunks] do
      let base := chunk * 64
      let lanes := min 64 (total - base)
      let mut gWords : Array UInt64 := Array.mkEmpty k
      for b in [:k] do
        let w : UInt64 :=
          if b < 6 then getAt laneMasks64 b 0
          else if ((base >>> b) &&& 1) == 1 then 0xffffffffffffffff
          else 0
        gWords := gWords.push w
      let outWords := c.evalUInt64 sys obs gWords
      for lane in [:lanes] do
        let cand := extractLane64 outWords lane
        -- `outWords.size == sys.targets.length`
        let cand' : BitVec sys.targets.length := BitVec.setWidth sys.targets.length cand
        if let some hit := accept cand' then
          results := hit :: results
    return results.reverse

-- ============================================================================
-- 3. Bitsliced SSA CUDA Kernel Emitter
-- ============================================================================

/-- Emits a self-contained bitsliced CUDA `__device__` function (`uint32_t` or `uint64_t`)
    directly from a verified `Circuit`. Each input/output entry is one bitplane word. -/
@[expose] public def Circuit.emitCudaBitsliced
    (sys : LinearCarrySystem) (c : Circuit)
    (fnName : String)
    (rowIdent : Nat → String)
    (wordType : String := "uint64_t") : String :=
  let obsLines := sys.obs.zipIdx.map fun (r, i) =>
    s!"  const {wordType} {rowIdent r} = obs_bits[{i}];"
  let guessLines := c.guesses.zipIdx.map fun (r, i) =>
    s!"  const {wordType} {rowIdent r} = guess_bits[{i}];"
  let stepLines := c.steps.map fun
    | .xor dst srcs =>
      let rhs := if srcs.isEmpty then "0" else String.intercalate " ^ " (srcs.map rowIdent)
      s!"  const {wordType} {rowIdent dst} = {rhs};"
    | .carry2 dst x y =>
      s!"  const {wordType} {rowIdent dst} = {rowIdent x} & {rowIdent y};"
    | .carry3 dst x y cin =>
      let (a, b, k) := (rowIdent x, rowIdent y, rowIdent cin)
      s!"  const {wordType} {rowIdent dst} = ({a} & {b}) | ({k} & ({a} ^ {b}));"
  let outLines := sys.targets.zipIdx.map fun (r, i) =>
    s!"  target_bits[{i}] = {rowIdent r};"
  let header :=
    s!"__device__ __forceinline__ void {fnName}(\n" ++
    s!"    const {wordType}* __restrict__ obs_bits,\n" ++
    s!"    const {wordType}* __restrict__ guess_bits,\n" ++
    s!"    {wordType}* __restrict__ target_bits) \{"
  String.intercalate "\n" ([header] ++ obsLines ++ guessLines ++ stepLines ++ outLines ++ ["}"])

end CircuitIR
