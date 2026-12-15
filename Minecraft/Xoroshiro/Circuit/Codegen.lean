module

public import Minecraft.Xoroshiro.Circuit.IR


@[expose] public def evalStepUInt64 (st : Array UInt64) (s : CircuitStep) : Array UInt64 :=
  let v := match s with
    | .xor _ srcs => srcs.foldl (fun acc r => acc ^^^ st.getD r 0) 0
    | .carry2 _ x y => st.getD x 0 &&& st.getD y 0
    | .carry3 _ x y cin =>
      let a := st.getD x 0; let b := st.getD y 0; let c := st.getD cin 0
      (a &&& b) ||| (c &&& (a ^^^ b))
  st.setIfInBounds s.dst v

@[expose] public def Circuit.evalUInt64Lanes (sys : ArxGf2System) (c : Circuit)
    (obs : BitVec sys.obs.length) (guesses : Array UInt64) : Array UInt64 :=
  let obsBit i : UInt64 := if obs.getLsbD i then 0xffffffffffffffff else 0
  let guessBit i : UInt64 := guesses.getD i 0
  let st0 := Array.replicate sys.nRows (0 : UInt64)
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  let st := c.steps.foldl evalStepUInt64 st2
  sys.targets.toArray.map (fun r => st.getD r 0)


public def bitslicedLaneMasks : Array UInt64 := #[
  0xaaaaaaaaaaaaaaaa, -- bit 0
  0xcccccccccccccccc, -- bit 1
  0xf0f0f0f0f0f0f0f0, -- bit 2
  0xff00ff00ff00ff00, -- bit 3
  0xffff0000ffff0000, -- bit 4
  0xffffffff00000000  -- bit 5
]

@[expose] public def extractLane64 (words : Array UInt64) (lane : Nat) : BitVec words.size :=
  Id.run do
    let mut acc : BitVec words.size := 0#words.size
    let shift := UInt64.ofNat lane
    for i in [:words.size] do
      let bit := (((words.getD i 0) >>> shift) &&& 1) == 1
      acc := writeBit acc i bit
    return acc

@[expose] public def Circuit.solveAllUInt64 {α : Type}
    (sys : ArxGf2System) (c : Circuit)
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
          if b < 6 then bitslicedLaneMasks.getD b 0
          else if ((base >>> b) &&& 1) == 1 then 0xffffffffffffffff
          else 0
        gWords := gWords.push w
      let outWords := c.evalUInt64Lanes sys obs gWords
      for lane in [:lanes] do
        let cand := extractLane64 outWords lane
        let cand' : BitVec sys.targets.length := BitVec.setWidth sys.targets.length cand
        if let some hit := accept cand' then
          results := hit :: results
    return results.reverse


@[expose] public def Circuit.emitCudaBitslicedKernel
    (sys : ArxGf2System) (c : Circuit)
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
