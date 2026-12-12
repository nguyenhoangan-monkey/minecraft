module

public import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR

open CircuitIR

namespace CircuitSynth

-- ============================================================================
-- Bit-level helpers
-- ============================================================================

def popcountAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else popcountAux fuel (x >>> 1) (acc + (x &&& 1))

def popcount {n : Nat} (v : BitVec n) : Nat :=
  popcountAux n v.toNat 0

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
        combo := combo ^^^ getAt basis (Nat.log2 flip) (0#k)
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
        let light := (basis.qsort (fun a b => popcount a < popcount b)).extract 0 pairLimit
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
def findBestXorDep (sys : LinearCarrySystem) (known : Array Bool) :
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
    let mut bestDep : Option (Nat × Nat × BitVec k) := none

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
          bestDep := some (idx, w, rep)

    match bestDep with
    | none => return none
    | some (dst, _, rep) =>
      let mut srcs : List Nat := []
      for j in [:k] do
        if rep.getLsbD j then
          srcs := getAt selectedRows j 0 :: srcs
      return some (dst, srcs.reverse)

def stepDst : Step → Nat
  | .xor dst _        => dst
  | .carry2 dst _ _   => dst
  | .carry3 dst _ _ _ => dst

def stepSrcs : Step → List Nat
  | .xor _ srcs        => srcs
  | .carry2 _ x y      => [x, y]
  | .carry3 _ x y cin  => [x, y, cin]

/-- Synthesizes a pruned `Circuit` for any `LinearCarrySystem` given `guesses`
    (unknown bits to brute-force; `sys.obs` are automatically marked known). -/
def synthesizeCircuit (sys : LinearCarrySystem) (guesses : List Nat) :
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
          let step : Step := match rel with
            | .carry2 d x y     => .carry2 d x y
            | .carry3 d x y cin => .carry3 d x y cin
          if !getAt known (stepDst step) false && (stepSrcs step).all (getAt known · false) then
            steps := steps.push step
            known := setAt known (stepDst step) true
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

    let mut pruned : List Step := []
    for s in steps.reverse do
      if getAt live (stepDst s) false then
        pruned := s :: pruned
        for src in stepSrcs s do
          live := setAt live src true

    return .ok { guesses, steps := pruned }

-- ============================================================================
-- Xoroshiro `From2NextLongs` system builder (w=64, a=49, b=21, c=28, d=17)
-- ============================================================================

def xoroshiroBasis (colBlock i : Nat) : BitVec 384 :=
  1#384 <<< (colBlock * 64 + i)

def xoroshiroRowL (i : Nat) : BitVec 384 :=
  let la := xoroshiroBasis 0 ((i + 15) % 64)
  let li := xoroshiroBasis 0 i
  let hi := xoroshiroBasis 1 i
  let base := la ^^^ li ^^^ hi
  if 21 ≤ i then
    base ^^^ xoroshiroBasis 0 (i - 21) ^^^ xoroshiroBasis 1 (i - 21)
  else
    base

def xoroshiroRowH (i : Nat) : BitVec 384 :=
  let ic := (i + 36) % 64
  xoroshiroBasis 0 ic ^^^ xoroshiroBasis 1 ic

def xoroshiroRowS1 (i : Nat) : BitVec 384 :=
  let base := xoroshiroBasis 0 i ^^^ xoroshiroBasis 1 i
  if i == 0 then base else base ^^^ xoroshiroBasis 2 (i - 1)

def xoroshiroRowS2 (i : Nat) : BitVec 384 :=
  let base := xoroshiroRowL i ^^^ xoroshiroRowH i
  if i == 0 then base else base ^^^ xoroshiroBasis 4 (i - 1)

def xoroshiroRow (r : Nat) : BitVec 384 :=
  let reg := r / 64
  let i := r % 64
  match reg with
  | 0  => xoroshiroBasis 0 i
  | 1  => xoroshiroBasis 1 i
  | 2  => xoroshiroRowL i
  | 3  => xoroshiroRowH i
  | 4  => xoroshiroBasis 2 i
  | 5  => xoroshiroRowS1 i
  | 6  => xoroshiroBasis 3 i
  | 7  =>
    let base := xoroshiroRowS1 ((i + 47) % 64) ^^^ xoroshiroBasis 0 i
    if i == 0 then base else base ^^^ xoroshiroBasis 3 (i - 1)
  | 8  => xoroshiroBasis 4 i
  | 9  => xoroshiroRowS2 i
  | 10 => xoroshiroBasis 5 i
  | 11 =>
    let base := xoroshiroRowS2 ((i + 47) % 64) ^^^ xoroshiroRowL i
    if i == 0 then base else base ^^^ xoroshiroBasis 5 (i - 1)
  | _  => 0#384

def xoroshiroCarries : List CarryRel :=
  (List.range 64).flatMap fun i =>
    let rotIdx := (i + 47) % 64
    if i == 0 then
      [ .carry2 (4 * 64 + 0) (0 * 64 + 0) (1 * 64 + 0),
        .carry2 (6 * 64 + 0) (5 * 64 + rotIdx) (0 * 64 + 0),
        .carry2 (8 * 64 + 0) (2 * 64 + 0) (3 * 64 + 0),
        .carry2 (10 * 64 + 0) (9 * 64 + rotIdx) (2 * 64 + 0) ]
    else
      [ .carry3 (4 * 64 + i) (0 * 64 + i) (1 * 64 + i) (4 * 64 + (i - 1)),
        .carry3 (6 * 64 + i) (5 * 64 + rotIdx) (0 * 64 + i) (6 * 64 + (i - 1)),
        .carry3 (8 * 64 + i) (2 * 64 + i) (3 * 64 + i) (8 * 64 + (i - 1)),
        .carry3 (10 * 64 + i) (9 * 64 + rotIdx) (2 * 64 + i) (10 * 64 + (i - 1)) ]

public def xoroshiroSystem : LinearCarrySystem :=
  let nRows := 768
  let nCols := 384
  let rows := Array.ofFn (fun (idx : Fin nRows) => xoroshiroRow idx.val)
  let obs := (List.range 64).map (fun i => 7 * 64 + i) ++ (List.range 64).map (fun i => 11 * 64 + i)
  let targets := List.range 128
  { nRows, nCols, rows, carries := xoroshiroCarries, obs, targets }

def hexNibble (ch : Char) : Except String Nat :=
  if '0' ≤ ch && ch ≤ '9' then .ok (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch && ch ≤ 'f' then .ok (ch.toNat - 'a'.toNat + 10)
  else if 'A' ≤ ch && ch ≤ 'F' then .ok (ch.toNat - 'A'.toNat + 10)
  else .error s!"Invalid hex char: '{ch}'"

/-- Parses a Python SMT `sol_hex` bitmask (MSB-first within each 64-bit `ROW_ORDER` block)
    into the list of non-observed guess row indices for `xoroshiroSystem`. -/
def parseXoroshiroMask (hex : String) : Except String (List Nat) := do
  let slice := hex.trimAscii
  let slice := if slice.startsWith "0x" || slice.startsWith "0X" then slice.drop 2 else slice
  let clean : String := slice.copy
  if clean.length != 192 then
    throw s!"Expected 192 hex chars, got {clean.length}"
  let mut guessesRev : List Nat := []
  let mut k : Nat := 0
  for ch in clean.toList do
    let nib ← hexNibble ch
    for b in [:4] do
      if ((nib >>> (3 - b)) &&& 1) == 1 then
        let regIdx := k / 64
        let bit := 63 - (k % 64)
        -- Skip S1_out (7) and S2_out (11), which are observed
        if regIdx != 7 && regIdx != 11 then
          guessesRev := (regIdx * 64 + bit) :: guessesRev
      k := k + 1
  return guessesRev.reverse


def rotl (x : BitVec 64) (k : Nat) : BitVec 64 := (x <<< k) ||| (x >>> (64 - k))
def carry (x y : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

abbrev regL (lo hi : BitVec 64) : BitVec 64 := let t := lo ^^^ hi; rotl lo 49 ^^^ t ^^^ (t <<< 21)
abbrev regH (lo hi : BitVec 64) : BitVec 64 := rotl (lo ^^^ hi) 28
abbrev regS (lo hi : BitVec 64) : BitVec 64 := regL lo hi + regH lo hi

public def From2NextLongs (s : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (rotl (s.1 + s.2) 17 + s.1, rotl (regS s.1 s.2) 17 + regL s.1 s.2)

public abbrev From2NextLongsReconstructor (k : Nat) :=
  BitReconstructor From2NextLongs k

def reg (lo hi : BitVec 64) : Nat → BitVec 64
  | 0  => lo
  | 1  => hi
  | 2  => regL lo hi
  | 3  => regH lo hi
  | 4  => carry lo hi
  | 5  => lo + hi
  | 6  => carry (rotl (lo + hi) 17) lo
  | 7  => rotl (lo + hi) 17 + lo
  | 8  => carry (regL lo hi) (regH lo hi)
  | 9  => regS lo hi
  | 10 => carry (rotl (regS lo hi) 17) (regL lo hi)
  | _  => rotl (regS lo hi) 17 + regL lo hi

def basisToReg : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 8 | _ => 10

def packBasis (lo hi : BitVec 64) : BitVec 384 :=
  reg lo hi 10 ++ (reg lo hi 8 ++ (reg lo hi 6 ++ (reg lo hi 4 ++ (reg lo hi 1 ++ reg lo hi 0))))

-- ============================================================================
-- Bit-level lemmas
-- ============================================================================

theorem carry_succ_eq (x y : BitVec 64) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      carry3Val (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x y false) := by
  rw [BitVec.carry_succ]; unfold Bool.atLeastTwo carry3Val
  generalize x.getLsbD i = a, y.getLsbD i = b, BitVec.carry i x y false = c
  revert a b c; decide

theorem getLsbD_carry (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (carry x y).getLsbD i = BitVec.carry (i + 1) x y false := by
  simp only [carry, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
             BitVec.getLsbD_add hi, carry_succ_eq, carry3Val]
  generalize x.getLsbD i = a, y.getLsbD i = b, BitVec.carry i x y false = c
  revert a b c; decide

theorem getLsbD_rotl (x : BitVec 64) (k i : Nat) (hi : i < 64) (hk : k < 64 := by decide) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi, decide_true, Bool.true_and]
  by_cases hlt : i < k
  · rw [show (i + (64 - k)) % 64 = 64 - k + i by omega]; simp [hlt]
  · rw [show (i + (64 - k)) % 64 = i - k by omega]
    simp [hlt, show 64 ≤ 64 - k + i by omega]

theorem gf2DotAux_one_shiftLeft {m : Nat} (k j : Nat) (v : BitVec m) (hj : j < m) :
    gf2DotAux k (1#m <<< j) v = if j < k then v.getLsbD j else false := by
  induction k with
  | zero => simp [gf2DotAux]
  | succ k ih =>
    have hbit : (1#m <<< j).getLsbD k = decide (j = k) := by
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases h : j = k
      · subst h; simp [hj, show 0 < m by omega]
      · simp [h]; omega
    simp only [gf2DotAux, ih, hbit]
    by_cases h : j = k
    · subst h; simp
    · simp [h, show j < k + 1 ↔ j < k by omega]

theorem gf2Dot_add_row {m : Nat} (basis : BitVec m) (x y : BitVec 64)
    (rx ry rc : BitVec m) (i : Nat) (hi : i < 64)
    (hx : gf2Dot rx basis = x.getLsbD i)
    (hy : gf2Dot ry basis = y.getLsbD i)
    (hc : i ≠ 0 → gf2Dot rc basis = (carry x y).getLsbD (i - 1)) :
    gf2Dot (if i == 0 then rx ^^^ ry else rx ^^^ ry ^^^ rc) basis = (x + y).getLsbD i := by
  rw [BitVec.getLsbD_add hi, ← Bool.xor_assoc]
  cases i with
  | zero => simp [gf2Dot_xor, hx, hy, BitVec.carry_zero]
  | succ j => simp [gf2Dot_xor, hx, hy, hc (Nat.succ_ne_zero j), getLsbD_carry x y j (by omega)]

-- ============================================================================
-- Row agreement between `xoroshiroSystem` and `reg`
-- ============================================================================

theorem eval_basis (lo hi : BitVec 64) (r i : Nat) (hi' : i < 64) (hr : r < 6 := by decide) :
    gf2Dot (xoroshiroBasis r i) (packBasis lo hi) = (reg lo hi (basisToReg r)).getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot, gf2DotAux_one_shiftLeft _ _ _ (by omega), ite_eq_left (by omega)]
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp only [packBasis, basisToReg, reg, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)
  | _ + 6, h => omega

theorem eval_rowL (lo hi : BitVec 64) (i : Nat) (h : i < 64) :
    gf2Dot (xoroshiroRowL i) (packBasis lo hi) = (regL lo hi).getLsbD i := by
  have hrot : (i + 15) % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold xoroshiroRowL
  by_cases hbi : 21 ≤ i
  · simp only [hbi, ite_true, gf2Dot_xor]
    rw [eval_basis lo hi 0 _ hrot, eval_basis lo hi 0 i h, eval_basis lo hi 1 i h,
        eval_basis lo hi 0 (i - 21) (by omega), eval_basis lo hi 1 (i - 21) (by omega)]
    simp only [regL, basisToReg, reg, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h,
               decide_true, Bool.true_and, show ¬ i < 21 by omega, decide_false, Bool.not_false,
               getLsbD_rotl lo 49 i h, Bool.xor_assoc] <;> rfl
  · simp only [hbi, ite_false, gf2Dot_xor]
    rw [eval_basis lo hi 0 _ hrot, eval_basis lo hi 0 i h, eval_basis lo hi 1 i h]
    simp only [regL, basisToReg, reg, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h,
               decide_true, Bool.true_and, show i < 21 by omega, Bool.not_true, Bool.false_and,
               Bool.xor_false, getLsbD_rotl lo 49 i h, Bool.xor_assoc] <;> rfl

theorem eval_rowH (lo hi : BitVec 64) (i : Nat) (h : i < 64) :
    gf2Dot (xoroshiroRowH i) (packBasis lo hi) = (regH lo hi).getLsbD i := by
  unfold xoroshiroRowH
  rw [gf2Dot_xor, eval_basis lo hi 0 _ (Nat.mod_lt _ (by decide)),
      eval_basis lo hi 1 _ (Nat.mod_lt _ (by decide))]
  simp only [regH, basisToReg, reg, getLsbD_rotl (lo ^^^ hi) 28 i h, BitVec.getLsbD_xor] <;> rfl

theorem eval_rowS1 (lo hi : BitVec 64) (i : Nat) (h : i < 64) :
    gf2Dot (xoroshiroRowS1 i) (packBasis lo hi) = (lo + hi).getLsbD i := by
  unfold xoroshiroRowS1
  exact gf2Dot_add_row _ lo hi _ _ _ i h
    (eval_basis lo hi 0 i h) (eval_basis lo hi 1 i h)
    (fun _ => eval_basis lo hi 2 (i - 1) (by omega))

theorem eval_rowS2 (lo hi : BitVec 64) (i : Nat) (h : i < 64) :
    gf2Dot (xoroshiroRowS2 i) (packBasis lo hi) = (regS lo hi).getLsbD i := by
  unfold xoroshiroRowS2
  exact gf2Dot_add_row _ (regL lo hi) (regH lo hi) _ _ _ i h
    (eval_rowL lo hi i h) (eval_rowH lo hi i h)
    (fun _ => eval_basis lo hi 4 (i - 1) (by omega))

theorem evalRow_reg (lo hi : BitVec 64) (r i : Nat) (h : i < 64)
    (hr : r < 12 := by decide) :
    xoroshiroSystem.evalRow (packBasis lo hi) (r * 64 + i) = (reg lo hi r).getLsbD i := by
  have hlt : r * 64 + i < 768 := by omega
  have hrow : xoroshiroSystem.evalRow (packBasis lo hi) (r * 64 + i) =
      gf2Dot (xoroshiroRow (r * 64 + i)) (packBasis lo hi) := by
    simp [LinearCarrySystem.evalRow, LinearCarrySystem.row, getAt, xoroshiroSystem, hlt]
  have hdiv : (r * 64 + i) / 64 = r := by omega
  have hmod : (r * 64 + i) % 64 = i := by omega
  rw [hrow]
  simp only [xoroshiroRow, hdiv, hmod]
  match r, hr with
  | 0, _  => exact eval_basis lo hi 0 i h
  | 1, _  => exact eval_basis lo hi 1 i h
  | 2, _  => exact eval_rowL lo hi i h
  | 3, _  => exact eval_rowH lo hi i h
  | 4, _  => exact eval_basis lo hi 2 i h
  | 5, _  => exact eval_rowS1 lo hi i h
  | 6, _  => exact eval_basis lo hi 3 i h
  | 8, _  => exact eval_basis lo hi 4 i h
  | 9, _  => exact eval_rowS2 lo hi i h
  | 10, _ => exact eval_basis lo hi 5 i h
  | 7, _  =>
    exact gf2Dot_add_row _ (rotl (lo + hi) 17) lo _ _ _ i h
      (by rw [getLsbD_rotl _ 17 i h]; exact eval_rowS1 lo hi _ (Nat.mod_lt _ (by decide)))
      (eval_basis lo hi 0 i h)
      (fun _ => eval_basis lo hi 3 (i - 1) (by omega))
  | 11, _ =>
    exact gf2Dot_add_row _ (rotl (regS lo hi) 17) (regL lo hi) _ _ _ i h
      (by rw [getLsbD_rotl _ 17 i h]; exact eval_rowS2 lo hi _ (Nat.mod_lt _ (by decide)))
      (eval_rowL lo hi i h)
      (fun _ => eval_basis lo hi 5 (i - 1) (by omega))
  | _ + 12, h => omega

theorem evalRow_rot17 (lo hi : BitVec 64) (r i : Nat) (h : i < 64)
    (hr : r < 12 := by decide) :
    xoroshiroSystem.evalRow (packBasis lo hi) (r * 64 + (i + 47) % 64) =
      (rotl (reg lo hi r) 17).getLsbD i := by
  rw [getLsbD_rotl _ 17 i h]
  exact evalRow_reg lo hi r _ (Nat.mod_lt _ (by decide)) hr

theorem carry2_holds {lo hi x y : BitVec 64} {rc rx ry : Nat}
    (hx : xoroshiroSystem.evalRow (packBasis lo hi) rx = x.getLsbD 0)
    (hy : xoroshiroSystem.evalRow (packBasis lo hi) ry = y.getLsbD 0)
    (hc : xoroshiroSystem.evalRow (packBasis lo hi) rc = (carry x y).getLsbD 0) :
    (CarryRel.carry2 rc rx ry).holds (xoroshiroSystem.evalRow (packBasis lo hi)) := by
  simp only [CarryRel.holds, hx, hy, hc, getLsbD_carry x y 0 (by decide),
             carry_succ_eq, BitVec.carry_zero, carry2Val, carry3Val]
  simp

theorem carry3_holds {lo hi x y : BitVec 64} (i : Nat)
    (hi' : i < 64) (hpos : 0 < i) {rc rx ry rcin : Nat}
    (hx : xoroshiroSystem.evalRow (packBasis lo hi) rx = x.getLsbD i)
    (hy : xoroshiroSystem.evalRow (packBasis lo hi) ry = y.getLsbD i)
    (hc : xoroshiroSystem.evalRow (packBasis lo hi) rc = (carry x y).getLsbD i)
    (hcin : xoroshiroSystem.evalRow (packBasis lo hi) rcin = (carry x y).getLsbD (i - 1)) :
    (CarryRel.carry3 rc rx ry rcin).holds (xoroshiroSystem.evalRow (packBasis lo hi)) := by
  simp only [CarryRel.holds, hx, hy, hc, hcin]
  rw [getLsbD_carry x y i hi', getLsbD_carry x y (i - 1) (by omega),
      Nat.sub_add_cancel hpos, carry_succ_eq]

-- ============================================================================
-- Model & public entry points
-- ============================================================================

def xoroshiroModel : SystemModel xoroshiroSystem From2NextLongs where
  basisOf    := fun (lo, hi) => packBasis lo hi
  extractObs := fun y => BitVec.cast (by simp [xoroshiroSystem]) (y.2 ++ y.1)
  packTarget := fun v => (BitVec.extractLsb' 0 64 v, BitVec.extractLsb' 64 64 v)
  carries_ok := by
    intro ⟨lo, hi⟩ rel hrel
    dsimp only [xoroshiroSystem, xoroshiroCarries] at hrel
    have ⟨i, hi', hmem⟩ := List.mem_flatMap.mp hrel
    rw [List.mem_range] at hi'
    by_cases h0 : i = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact carry2_holds (evalRow_reg lo hi 0 0 hi') (evalRow_reg lo hi 1 0 hi')
          (evalRow_reg lo hi 4 0 hi')
      · exact carry2_holds (evalRow_rot17 lo hi 5 0 hi') (evalRow_reg lo hi 0 0 hi')
          (evalRow_reg lo hi 6 0 hi')
      · exact carry2_holds (evalRow_reg lo hi 2 0 hi') (evalRow_reg lo hi 3 0 hi')
          (evalRow_reg lo hi 8 0 hi')
      · exact carry2_holds (evalRow_rot17 lo hi 9 0 hi') (evalRow_reg lo hi 2 0 hi')
          (evalRow_reg lo hi 10 0 hi')
    · have hpos : 0 < i := by omega
      simp only [beq_iff_eq, h0, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact carry3_holds i hi' hpos (evalRow_reg lo hi 0 i hi') (evalRow_reg lo hi 1 i hi')
          (evalRow_reg lo hi 4 i hi') (evalRow_reg lo hi 4 (i - 1) (by omega))
      · exact carry3_holds i hi' hpos (evalRow_rot17 lo hi 5 i hi') (evalRow_reg lo hi 0 i hi')
          (evalRow_reg lo hi 6 i hi') (evalRow_reg lo hi 6 (i - 1) (by omega))
      · exact carry3_holds i hi' hpos (evalRow_reg lo hi 2 i hi') (evalRow_reg lo hi 3 i hi')
          (evalRow_reg lo hi 8 i hi') (evalRow_reg lo hi 8 (i - 1) (by omega))
      · exact carry3_holds i hi' hpos (evalRow_rot17 lo hi 9 i hi') (evalRow_reg lo hi 2 i hi')
          (evalRow_reg lo hi 10 i hi') (evalRow_reg lo hi 10 (i - 1) (by omega))
  obs_ok := by
    intro ⟨lo, hi⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hjw : j < 128 := by simpa [xoroshiroSystem] using hj
    dsimp only
    rw [getLsbD_packTrace _ _ j hj, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : j < 64
    · simp only [hlt, ite_true]
      have hidx : xoroshiroSystem.obs[j] = 7 * 64 + j := by
        simp [xoroshiroSystem, List.getElem_append_left, hlt]
      exact ((congrArg _ hidx).trans (evalRow_reg lo hi 7 j hlt)).symm
    · simp only [hlt, ite_false]
      have hidx : xoroshiroSystem.obs[j] = 11 * 64 + (j - 64) := by
        simp [xoroshiroSystem, List.getElem_append_right, show 64 ≤ j by omega]
      exact ((congrArg _ hidx).trans (evalRow_reg lo hi 11 (j - 64) (by omega))).symm
  target_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    apply Prod.ext <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi')
    · rw [BitVec.getLsbD_extractLsb']
      simp only [hi', decide_true, Bool.true_and, Nat.zero_add]
      have hlen : i < xoroshiroSystem.targets.length := by simp [xoroshiroSystem]; omega
      have hidx : xoroshiroSystem.targets[i] = 0 * 64 + i := by simp [xoroshiroSystem]
      rw [getLsbD_packTrace _ _ i hlen]
      exact (congrArg _ hidx).trans (evalRow_reg lo hi 0 i hi')
    · rw [BitVec.getLsbD_extractLsb']
      simp only [hi', decide_true, Bool.true_and]
      have hlen : 64 + i < xoroshiroSystem.targets.length := by simp [xoroshiroSystem]; omega
      have hidx : xoroshiroSystem.targets[64 + i] = 1 * 64 + i := by simp [xoroshiroSystem]
      rw [getLsbD_packTrace _ _ (64 + i) hlen]
      exact (congrArg _ hidx).trans (evalRow_reg lo hi 1 i hi')

public def mkXoroshiroSolution (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) :
    From2NextLongsReconstructor circ.guesses.length :=
  xoroshiroModel.mkReconstructor circ h

public def fromMask (hex : String) :
    Except String (Σ k, From2NextLongsReconstructor k) := do
  let gs ← parseXoroshiroMask hex
  let circ ← synthesizeCircuit xoroshiroSystem gs
  if h : circ.check xoroshiroSystem = true then
    .ok ⟨circ.guesses.length, mkXoroshiroSolution circ h⟩
  else
    .error "synthesized circuit failed self-check"

end CircuitSynth
