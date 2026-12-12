module

public import Minecraft.Xoroshiro.Circuit.IR

namespace CircuitIR

-- ============================================================================
-- 1. Verified 64-Lane Bitsliced `UInt64` CPU Evaluator
-- ============================================================================

@[expose] public def Circuit.evalUInt64 (sys : LinearCarrySystem) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array UInt64) : Array UInt64 :=
  let obsBit i := if obs.getLsbD i then (0xffffffffffffffff : UInt64) else 0
  let guessBit i := getAt guesses i 0
  let st := c.evalState sys obsBit guessBit
  sys.targets.toArray.map (fun r => getAt st r 0)

def BitWordHom.u64ToBitVec : BitWordHom UInt64 (BitVec 64) where
  toFun x  := x.toBitVec
  map_zero := by simp [BitWord.zero]
  map_band := fun _ _ => by simp [BitWord.band]
  map_bor  := fun _ _ => by simp [BitWord.bor]
  map_bxor := fun _ _ => by simp [BitWord.bxor]

/-- `UInt64` evaluation agrees bit-for-bit with `BitVec 64` evaluation. -/
public theorem Circuit.evalState_u64_toBitVec
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit : Nat → UInt64) (guessBit : Nat → UInt64) :
    let stU := c.evalState sys obsBit guessBit
    let stB := c.evalState sys (fun i => (obsBit i).toBitVec) (fun i => (guessBit i).toBitVec)
    stU.size = stB.size ∧ ∀ r, (getAt stU r 0).toBitVec = getAt stB r (0#64) :=
  Circuit.evalState_hom BitWordHom.u64ToBitVec sys c obsBit guessBit

/-- Every lane `j < 64` of `UInt64` bitsliced evaluation matches `Bool` evaluation. -/
public theorem Circuit.evalState_u64_getLsbD
    (sys : LinearCarrySystem) (c : Circuit)
    (obsBit guessBit : Nat → UInt64) (j : Nat) :
    let stU := c.evalState sys obsBit guessBit
    let stBool := c.evalState sys
      (fun i => (obsBit i).toBitVec.getLsbD j)
      (fun i => (guessBit i).toBitVec.getLsbD j)
    ∀ r, (getAt stU r 0).toBitVec.getLsbD j = getAt stBool r false := by
  intro _ _ r
  rw [(c.evalState_u64_toBitVec sys obsBit guessBit).2 r,
      (c.evalState_getLsbD (lane := 64) sys (fun i => (obsBit i).toBitVec)
        (fun i => (guessBit i).toBitVec) j).2 r]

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
