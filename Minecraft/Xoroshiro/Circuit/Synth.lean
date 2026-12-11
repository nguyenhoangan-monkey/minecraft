module

public import Minecraft.Xoroshiro.Circuit.IR

open CircuitIR

namespace CircuitSynth

-- ============================================================================
-- Bit-level helpers
-- ============================================================================

public def popcountAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else popcountAux fuel (x >>> 1) (acc + (x &&& 1))

@[expose] public def popcount {n : Nat} (v : BitVec n) : Nat :=
  popcountAux n v.toNat 0

def ctzAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if (x &&& 1) == 1 then acc
    else ctzAux fuel (x >>> 1) (acc + 1)

def ctzNat (maxBits x : Nat) : Nat :=
  ctzAux maxBits x 0

-- ============================================================================
-- Min-weight representative in GF(2) coset `c0 + span(basis)`
-- ============================================================================

def greedyDescent {k : Nat} (seed : BitVec k) (basis : Array (BitVec k)) : BitVec k × Nat :=
  Id.run do
    let mut cur := seed
    let mut bestW := popcount seed
    let mut improved := true
    while improved do
      improved := false
      for vec in basis do
        let cand := cur ^^^ vec
        let w := popcount cand
        if w < bestW then
          cur := cand
          bestW := w
          improved := true
    return (cur, bestW)

/-- Finds a low-weight vector in `c0 + span(basis)`.
    Uses exact Gray-code search when `basis.size ≤ exhaustiveLimit`,
    otherwise greedy 1-flip + pairwise 2-flip descent. -/
def minWeightRep {k : Nat} (c0 : BitVec k) (basis : Array (BitVec k))
    (exhaustiveLimit : Nat := 10) (pairLimit : Nat := 32) : BitVec k :=
  Id.run do
    let nullDim := basis.size
    if nullDim == 0 then
      return c0
    if nullDim ≤ exhaustiveLimit then
      let mut best := c0
      let mut bestW := popcount c0
      let mut combo := 0#k
      let mut prevGray : Nat := 0
      let limit := 1 <<< nullDim
      for g in [1:limit] do
        let gray := g ^^^ (g >>> 1)
        let flip := gray ^^^ prevGray
        let bitIdx := ctzNat nullDim flip
        combo := combo ^^^ getAt basis bitIdx (0#k)
        prevGray := gray
        let cand := c0 ^^^ combo
        let w := popcount cand
        if w < bestW then
          best := cand
          bestW := w
          if bestW == 0 then break
      return best
    else
      let (best0, bestW0) := greedyDescent c0 basis
      let mut best := best0
      let mut bestW := bestW0
      if nullDim > 1 then
        let sorted := basis.qsort (fun a b => popcount a < popcount b)
        let light := sorted.extract 0 (min pairLimit sorted.size)
        let mut improved := true
        while improved do
          improved := false
          for i in [:light.size] do
            for j in [i + 1 : light.size] do
              let cand := best ^^^ getAt light i (0#k) ^^^ getAt light j (0#k)
              let w := popcount cand
              if w < bestW then
                best := cand
                bestW := w
                improved := true
      return best

-- ============================================================================
-- Generic GF(2) dependency finder and circuit synthesizer
-- ============================================================================

/-- Finds the unknown row with the minimum-fanin GF(2) linear expression
    in terms of currently `known` rows. -/
public def findBestXorDep (sys : LinearCarrySystem) (known : Array Bool) :
    Option (Nat × List Nat) :=
  Id.run do
    let mut selectedRows : Array Nat := #[]
    let mut unselectedRows : Array Nat := #[]
    for r in [:sys.nRows] do
      if getAt known r false then
        selectedRows := selectedRows.push r
      else
        unselectedRows := unselectedRows.push r
    let k := selectedRows.size
    if k == 0 || unselectedRows.isEmpty then
      return none

    let mut work : Array (BitVec sys.nCols) := selectedRows.map sys.row
    let mut comb : Array (BitVec k) := Array.ofFn (fun (i : Fin k) => 1#k <<< i.val)
    let mut pivCols : Array Nat := #[]
    let mut row : Nat := 0

    for col in [:sys.nCols] do
      if row == k then break
      let mut pivOpt : Option Nat := none
      for r in [row:k] do
        if (getAt work r (0#sys.nCols)).getLsbD col then
          pivOpt := some r
          break
      match pivOpt with
      | none => pure ()
      | some piv =>
        if piv != row then
          work := work.swapIfInBounds row piv
          comb := comb.swapIfInBounds row piv
        let pivVec := getAt work row (0#sys.nCols)
        let pivComb := getAt comb row (0#k)
        pivCols := pivCols.push col
        for r in [:k] do
          if r != row then
            let wr := getAt work r (0#sys.nCols)
            if wr.getLsbD col then
              work := setAt work r (wr ^^^ pivVec)
              comb := setAt comb r (getAt comb r (0#k) ^^^ pivComb)
        row := row + 1

    let basis : Array (BitVec k) := comb.extract row k
    let mut bestDep : Option (Nat × Nat × List Nat) := none

    for idx in unselectedRows do
      let mut v := sys.row idx
      let mut c := 0#k
      for p in [:row] do
        let col := getAt pivCols p 0
        if v.getLsbD col then
          v := v ^^^ getAt work p (0#sys.nCols)
          c := c ^^^ getAt comb p (0#k)
      if v == 0#sys.nCols then
        let rep := minWeightRep c basis
        let w := popcount rep
        let isBetter := match bestDep with
          | none => true
          | some (_, bestW, _) => w < bestW
        if isBetter then
          let mut srcs : List Nat := []
          for j in [:k] do
            if rep.getLsbD j then
              srcs := getAt selectedRows j 0 :: srcs
          bestDep := some (idx, w, srcs.reverse)

    return bestDep.map (fun (dst, _, srcs) => (dst, srcs))

public def stepDst : Step → Nat
  | .xor dst _        => dst
  | .carry2 dst _ _   => dst
  | .carry3 dst _ _ _ => dst

public def stepSrcs : Step → List Nat
  | .xor _ srcs        => srcs
  | .carry2 _ x y      => [x, y]
  | .carry3 _ x y cin  => [x, y, cin]

/-- Synthesizes a pruned `Circuit` for any `LinearCarrySystem` given `guesses`
    (unknown bits to brute-force; `sys.obs` are automatically marked known). -/
@[expose] public def synthesizeCircuit (sys : LinearCarrySystem) (guesses : List Nat) :
    Except String Circuit :=
  Id.run do
    let mut known := Array.replicate sys.nRows false
    for r in sys.obs do
      known := setAt known r true
    for r in guesses do
      known := setAt known r true

    let mut steps : Array Step := #[]
    for _ in [:sys.nRows] do
      match findBestXorDep sys known with
      | some (dst, srcs) =>
        steps := steps.push (.xor dst srcs)
        known := setAt known dst true
      | none =>
        let mut fired := false
        for rel in sys.carries do
          match rel with
          | .carry2 dst x y =>
            if !getAt known dst false && getAt known x false && getAt known y false then
              steps := steps.push (.carry2 dst x y)
              known := setAt known dst true
              fired := true
              break
          | .carry3 dst x y cin =>
            if !getAt known dst false && getAt known x false &&
               getAt known y false && getAt known cin false then
              steps := steps.push (.carry3 dst x y cin)
              known := setAt known dst true
              fired := true
              break
        if !fired then break

    let missing := sys.targets.filter (fun r => !getAt known r false)
    if !missing.isEmpty then
      return .error s!"Incomplete derivation; missing {missing.length} target bits (first: {missing.take 8})"

    -- Backward dead-code pruning from `sys.targets`
    let mut live := Array.replicate sys.nRows false
    for r in sys.targets do
      live := setAt live r true

    let mut prunedRev : List Step := []
    for s in steps.toList.reverse do
      if getAt live (stepDst s) false then
        prunedRev := s :: prunedRev
        for src in stepSrcs s do
          live := setAt live src true

    return .ok { guesses, steps := prunedRev }

-- ============================================================================
-- Xoroshiro `From2NextLongs` system builder & SMT manifest parser
-- ============================================================================

-- ROW_ORDER indices:
-- 0:l  1:h  2:L  3:H  4:a  5:s  6:b  7:ω  8:A  9:S  10:B  11:Ω
-- COL_ORDER indices:
-- 0:l  1:h  2:a  3:b  4:A  5:B
@[expose] public def xoroshiroRegNames : Array String :=
  #["S1_lo", "S1_hi", "S2_lo", "S2_hi", "S1_ca", "S1_is",
    "S1_cb", "S1_out", "S2_ca", "S2_is", "S2_cb", "S2_out"]

@[expose] public def xoroshiroRowName (w : Nat) (r : Nat) : String :=
  s!"{getAt xoroshiroRegNames (r / w) "unk"}[{r % w}]"

@[expose] public def xoroshiroRowIdent (w : Nat) (r : Nat) : String :=
  s!"{getAt xoroshiroRegNames (r / w) "unk"}_{r % w}"

@[expose] public def xoroshiroBasis (w colBlock i : Nat) : BitVec (6 * w) :=
  1#(6 * w) <<< (colBlock * w + i)

@[expose] public def xoroshiroRowL (w a b i : Nat) : BitVec (6 * w) :=
  let la := xoroshiroBasis w 0 ((i + w - a % w) % w)
  let li := xoroshiroBasis w 0 i
  let hi := xoroshiroBasis w 1 i
  let base := la ^^^ li ^^^ hi
  if b ≤ i then
    base ^^^ xoroshiroBasis w 0 (i - b) ^^^ xoroshiroBasis w 1 (i - b)
  else
    base

@[expose] public def xoroshiroRowH (w c i : Nat) : BitVec (6 * w) :=
  let ic := (i + w - c % w) % w
  xoroshiroBasis w 0 ic ^^^ xoroshiroBasis w 1 ic

@[expose] public def xoroshiroRowS1 (w i : Nat) : BitVec (6 * w) :=
  let base := xoroshiroBasis w 0 i ^^^ xoroshiroBasis w 1 i
  if i == 0 then base else base ^^^ xoroshiroBasis w 2 (i - 1)

@[expose] public def xoroshiroRowS2 (w a b c i : Nat) : BitVec (6 * w) :=
  let base := xoroshiroRowL w a b i ^^^ xoroshiroRowH w c i
  if i == 0 then base else base ^^^ xoroshiroBasis w 4 (i - 1)

@[expose] public def xoroshiroRow (w a b c d r : Nat) : BitVec (6 * w) :=
  let reg := r / w
  let i := r % w
  match reg with
  | 0  => xoroshiroBasis w 0 i
  | 1  => xoroshiroBasis w 1 i
  | 2  => xoroshiroRowL w a b i
  | 3  => xoroshiroRowH w c i
  | 4  => xoroshiroBasis w 2 i
  | 5  => xoroshiroRowS1 w i
  | 6  => xoroshiroBasis w 3 i
  | 7  =>
    let rotIdx := (i + w - d % w) % w
    let base := xoroshiroRowS1 w rotIdx ^^^ xoroshiroBasis w 0 i
    if i == 0 then base else base ^^^ xoroshiroBasis w 3 (i - 1)
  | 8  => xoroshiroBasis w 4 i
  | 9  => xoroshiroRowS2 w a b c i
  | 10 => xoroshiroBasis w 5 i
  | 11 =>
    let rotIdx := (i + w - d % w) % w
    let base := xoroshiroRowS2 w a b c rotIdx ^^^ xoroshiroRowL w a b i
    if i == 0 then base else base ^^^ xoroshiroBasis w 5 (i - 1)
  | _  => 0#(6 * w)

@[expose] public def xoroshiroCarries (w d : Nat) : List CarryRel :=
  (List.range w).flatMap fun i =>
    let rotIdx := (i + w - d % w) % w
    if i == 0 then
      [ .carry2 (4 * w + 0) (0 * w + 0) (1 * w + 0),
        .carry2 (6 * w + 0) (5 * w + rotIdx) (0 * w + 0),
        .carry2 (8 * w + 0) (2 * w + 0) (3 * w + 0),
        .carry2 (10 * w + 0) (9 * w + rotIdx) (2 * w + 0) ]
    else
      [ .carry3 (4 * w + i) (0 * w + i) (1 * w + i) (4 * w + (i - 1)),
        .carry3 (6 * w + i) (5 * w + rotIdx) (0 * w + i) (6 * w + (i - 1)),
        .carry3 (8 * w + i) (2 * w + i) (3 * w + i) (8 * w + (i - 1)),
        .carry3 (10 * w + i) (9 * w + rotIdx) (2 * w + i) (10 * w + (i - 1)) ]

@[expose] public def xoroshiroSystem (w a b c d : Nat) : LinearCarrySystem :=
  let nRows := 12 * w
  let nCols := 6 * w
  let rows := Array.ofFn (fun (idx : Fin nRows) => xoroshiroRow w a b c d idx.val)
  let obs := (List.range w).map (fun i => 7 * w + i) ++ (List.range w).map (fun i => 11 * w + i)
  let targets := (List.range w).map (fun i => 0 * w + i) ++ (List.range w).map (fun i => 1 * w + i)
  { nRows, nCols, rows, carries := xoroshiroCarries w d, obs, targets }


public def hexNibble (ch : Char) : Except String Nat :=
  if '0' ≤ ch && ch ≤ '9' then .ok (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch && ch ≤ 'f' then .ok (ch.toNat - 'a'.toNat + 10)
  else if 'A' ≤ ch && ch ≤ 'F' then .ok (ch.toNat - 'A'.toNat + 10)
  else .error s!"Invalid hex char: '{ch}'"

/-- Parses a Python SMT `sol_hex` bitmask (MSB-first within each `w`-bit `ROW_ORDER` block)
    into the list of non-observed guess row indices for `xoroshiroSystem w ...`. -/
@[expose] public def parseXoroshiroMask (w : Nat) (hex : String) : Except String (List Nat) := do
  let slice := hex.trimAscii
  let slice := if slice.startsWith "0x" || slice.startsWith "0X" then slice.drop 2 else slice
  let clean : String := slice.copy
  let expectedNibbles := (12 * w + 3) / 4
  if clean.length != expectedNibbles then
    throw s!"Expected {expectedNibbles} hex chars for w={w}, got {clean.length}"
  let mut guessesRev : List Nat := []
  let mut k : Nat := 0
  for ch in clean.toList do
    let nib ← hexNibble ch
    for b in [:4] do
      if k < 12 * w then
        if ((nib >>> (3 - b)) &&& 1) == 1 then
          let regIdx := k / w
          let bit := w - 1 - (k % w)
          -- Skip S1_out (7) and S2_out (11), which are observed
          if regIdx != 7 && regIdx != 11 then
            guessesRev := (regIdx * w + bit) :: guessesRev
      k := k + 1
  return guessesRev.reverse

public structure BatchEntry where
  cfg      : String
  w        : Nat
  a        : Nat
  b        : Nat
  c        : Nat
  d        : Nat
  claimedK : Nat
  solHex   : String
deriving Repr

/-- Parses the two-line-per-entry SMT batch file format. -/
@[expose] public def parseBatchText (text : String) : Except String (List BatchEntry) := do
  let lines := (text.splitOn "\n").map (fun s => s.trimAscii.copy) |>.filter (fun s => !s.isEmpty)
  let rec go : List String → List BatchEntry → Except String (List BatchEntry)
    | [], acc => .ok acc.reverse
    | [_], _ => .error "Odd number of non-empty lines in batch file"
    | header :: result :: rest, acc => do
      let fname := (header.splitOn " ").headD ""
      let stem := if fname.endsWith ".npz" then (fname.dropEnd 4).copy else fname
      let toks := stem.splitOn "-"
      -- Expect: ["config", cfg, "from2next", "rand<w>", a, b, c, d]
      match toks with
      | ["config", cfg, "from2next", randW, sa, sb, sc, sd] =>
        if !randW.startsWith "rand" then
          throw s!"Unexpected header token: {randW}"
        let parseNat (s : String) : Except String Nat :=
          match s.toNat? with
          | some n => .ok n
          | none => .error s!"Expected Nat, got '{s}'"
        let w ← parseNat (randW.drop 4).copy
        let a ← parseNat sa
        let b ← parseNat sb
        let c ← parseNat sc
        let d ← parseNat sd
        let parts := (result.splitOn ";").map (fun s => s.trimAscii.copy)
        let kTokens := ((parts.getD 1 "").splitOn " ").filter (fun s => !s.isEmpty)
        let claimedK ← parseNat (kTokens.getD 1 "")
        let solHex := parts.getLastD ""
        go rest ({ cfg, w, a, b, c, d, claimedK, solHex } :: acc)
      | _ => throw s!"Unrecognized header line: {header}"
  go lines []

end CircuitSynth
