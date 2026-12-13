module

public import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR

-- ============================================================================
-- 64-bit word-level bit helpers
-- ============================================================================

@[inline] def popcountUInt64 (x : UInt64) : Nat :=
  let x := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((x * 0x0101010101010101) >>> 56).toNat

@[inline] def ctzUInt64 (x : UInt64) : Nat := Id.run do
  let mut n : Nat := 0
  let mut v := x
  if (v &&& 0xFFFFFFFF) == 0 then n := n + 32; v := v >>> 32
  if (v &&& 0xFFFF) == 0     then n := n + 16; v := v >>> 16
  if (v &&& 0xFF) == 0       then n := n + 8;  v := v >>> 8
  if (v &&& 0xF) == 0        then n := n + 4;  v := v >>> 4
  if (v &&& 0x3) == 0        then n := n + 2;  v := v >>> 2
  if (v &&& 0x1) == 0        then n := n + 1
  return n

def popcountNat (x : Nat) : Nat := Id.run do
  let mut x := x
  let mut acc : Nat := 0
  while x != 0 do
    acc := acc + popcountUInt64 (UInt64.ofNat x)
    x := x >>> 64
  return acc

def ctzNat (x : Nat) : Nat := Id.run do
  let mut x := x
  let mut shift : Nat := 0
  while x != 0 do
    let lo := UInt64.ofNat x
    if lo != 0 then
      return shift + ctzUInt64 lo
    x := x >>> 64
    shift := shift + 64
  return 0

def bitsOfNat (x : Nat) : List Nat := Id.run do
  let mut x := x
  let mut shift : Nat := 0
  let mut acc : List Nat := []
  while x != 0 do
    let mut lo := UInt64.ofNat x
    while lo != 0 do
      let bit := ctzUInt64 lo
      acc := (shift + bit) :: acc
      lo := lo &&& (lo - 1)
    x := x >>> 64
    shift := shift + 64
  return acc.reverse

-- ============================================================================
-- Low-weight representative in GF(2) coset `c0 + span(basis)`
-- ============================================================================

def insertLight (light : Array (Nat × Nat)) (vec w : Nat) : Array (Nat × Nat) := Id.run do
  if h : light.size == 32 then
    if w >= (light[31]'(by simp_all)).1 then
      return light
  let mut arr := if light.size < 32 then light.push (w, vec) else light.setIfInBounds 31 (w, vec)
  let mut i := arr.size - 1
  while i > 0 do
    let prev := arr.getD (i - 1) (0, 0)
    if w < prev.1 then
      arr := arr.setIfInBounds i prev
      arr := arr.setIfInBounds (i - 1) (w, vec)
      i := i - 1
    else
      break
  return arr

def exactMinWeight (c0 : Nat) (basis : Array Nat) (limit : Nat := basis.size) : Nat × Nat := Id.run do
  let mut best := c0
  let mut bestW := popcountNat c0
  if limit == 0 || bestW <= 1 then return (best, bestW)
  let weights := basis.map popcountNat
  let mut cand := c0
  let mut candW := bestW
  let mut prevGray : Nat := 0
  for g in [1 : 1 <<< limit] do
    let gray := g ^^^ (g >>> 1)
    let k := ctzUInt64 (UInt64.ofNat (gray ^^^ prevGray))
    let v := basis.getD k 0
    candW := candW + weights.getD k 0 - 2 * popcountNat (cand &&& v)
    cand := cand ^^^ v
    prevGray := gray
    if candW < bestW then
      best := cand
      bestW := candW
      if bestW <= 1 then break
  return (best, bestW)

def greedyDescent (init initW : Nat) (basis : Array Nat) (light : Array (Nat × Nat)) :
    Nat × Nat := Id.run do
  let mut best := init
  let mut bestW := initW
  if bestW <= 1 then return (best, bestW)
  let mut improved := true
  while improved do
    improved := false
    for vec in basis do
      let overlap := popcountNat (best &&& vec)
      if overlap > 0 then
        let wv := popcountNat vec
        if 2 * overlap > wv then
          best := best ^^^ vec
          bestW := bestW + wv - 2 * overlap
          improved := true
          if bestW <= 1 then return (best, bestW)
  if light.size > 1 then
    improved := true
    while improved do
      improved := false
      for i in [:light.size] do
        let li := (light.getD i (0, 0)).2
        let mut bi := best ^^^ li
        let mut biW := popcountNat bi
        for j in [i + 1 : light.size] do
          let (lw, lj) := light.getD j (0, 0)
          let w := biW + lw - 2 * popcountNat (bi &&& lj)
          if w < bestW then
            best := bi ^^^ lj
            bestW := w
            bi := best ^^^ li
            biW := popcountNat bi
            improved := true
            if bestW <= 1 then return (best, bestW)
  return (best, bestW)

def minWeightRep (c0 : Nat) (basis : Array Nat) (light : Array (Nat × Nat)) : Nat × Nat :=
  if basis.size <= 10 then
    exactMinWeight c0 basis
  else
    greedyDescent c0 (popcountNat c0) basis light

def refineRep (curRep curW newNull : Nat) (basis : Array Nat)
    (light : Array (Nat × Nat)) : Nat × Nat := Id.run do
  if curW <= 1 then return (curRep, curW)
  let nullDim := basis.size
  if nullDim <= 10 then
    let (cand, w) := exactMinWeight (curRep ^^^ newNull) basis (nullDim - 1)
    if w < curW then return (cand, w) else return (curRep, curW)
  else
    let mut best := curRep
    let mut bestW := curW
    let shifted := curRep ^^^ newNull
    let w1 := popcountNat shifted
    if w1 < bestW then
      best := shifted
      bestW := w1
    for (lw, lvec) in light do
      if lvec != newNull then
        let w := w1 + lw - 2 * popcountNat (shifted &&& lvec)
        if w < bestW then
          best := shifted ^^^ lvec
          bestW := w
    if bestW < curW then
      return greedyDescent best bestW basis light
    return (best, bestW)

-- ============================================================================
-- Incremental GF(2) circuit synthesizer
-- ============================================================================

def reduceAgainstPivots (pivCols pivWork pivComb : Array Nat) (vec comb : Nat) : Nat × Nat := Id.run do
  let mut vec := vec
  let mut comb := comb
  for p in [:pivCols.size] do
    if vec.testBit (pivCols.getD p 0) then
      vec := vec ^^^ pivWork.getD p 0
      comb := comb ^^^ pivComb.getD p 0
  return (vec, comb)

structure DepRow where
  row : Nat
  rep : Nat
  weight : Nat
deriving Inhabited

structure Echelon where
  known : Array Bool
  pivCols : Array Nat
  pivWork : Array Nat
  pivComb : Array Nat
  nullBasis : Array Nat
  light : Array (Nat × Nat)

def Echelon.empty (nRows : Nat) : Echelon where
  known := Array.replicate nRows false
  pivCols := #[]
  pivWork := #[]
  pivComb := #[]
  nullBasis := #[]
  light := #[]

def Echelon.noteKnown (ech : Echelon) (r : Nat) : Echelon :=
  { ech with known := ech.known.setIfInBounds r true }

def Echelon.addNull (ech : Echelon) (vec : Nat) : Echelon :=
  { ech with
    nullBasis := ech.nullBasis.push vec
    light := insertLight ech.light vec (popcountNat vec) }

def Echelon.absorbRow (ech : Echelon) (sys : LinearCarrySystem) (r : Nat) : Echelon := Id.run do
  if !(r < sys.nRows && !ech.known.getD r false) then
    return ech
  let ech := ech.noteKnown r
  let (v, c) := reduceAgainstPivots ech.pivCols ech.pivWork ech.pivComb (sys.row r).toNat (1 <<< r)
  if v == 0 then
    return ech.addNull c
  else
    return { ech with
      pivCols := ech.pivCols.push (ctzNat v)
      pivWork := ech.pivWork.push v
      pivComb := ech.pivComb.push c }

-- Build initial sequential-pivot echelon basis from `obs` and `guesses`
def buildInitialEchelon (sys : LinearCarrySystem) (guesses : List Nat) : Echelon := Id.run do
  let mut ech := Echelon.empty sys.nRows
  for r in sys.obs ++ guesses do
    ech := ech.absorbRow sys r
  return ech

structure Residual where
  remWork : Array Nat
  remComb : Array Nat
  unknowns : Array Nat
  depRows : Array DepRow

-- Reduce every unknown row once against the initial pivots
def reduceUnknowns (sys : LinearCarrySystem) (ech : Echelon) : Residual := Id.run do
  let mut remWork := Array.replicate sys.nRows 0
  let mut remComb := Array.replicate sys.nRows 0
  let mut unknowns : Array Nat := #[]
  let mut depRows : Array DepRow := #[]
  for r in [:sys.nRows] do
    if !ech.known.getD r false then
      let (v, c) := reduceAgainstPivots ech.pivCols ech.pivWork ech.pivComb (sys.row r).toNat 0
      if v == 0 then
        let (rep, w) := minWeightRep c ech.nullBasis ech.light
        depRows := depRows.push { row := r, rep, weight := w }
      else
        remWork := remWork.setIfInBounds r v
        remComb := remComb.setIfInBounds r c
        unknowns := unknowns.push r
  return { remWork, remComb, unknowns, depRows }

def pickLightestDep (depRows : Array DepRow) : Nat × DepRow := Id.run do
  let mut bestIdx : Nat := 0
  let mut best := depRows.getD 0 default
  for i in [1 : depRows.size] do
    let e := depRows.getD i default
    if e.weight < best.weight || (e.weight == best.weight && e.row < best.row) then
      bestIdx := i
      best := e
  return (bestIdx, best)

def removeDep (depRows : Array DepRow) (idx : Nat) : Array DepRow :=
  let lastIdx := depRows.size - 1
  let depRows :=
    if idx != lastIdx then depRows.setIfInBounds idx (depRows.getD lastIdx default) else depRows
  depRows.pop

def refineDepRows (depRows : Array DepRow) (newNull : Nat)
    (nullBasis : Array Nat) (light : Array (Nat × Nat)) : Array DepRow := Id.run do
  let mut depRows := depRows
  for i in [:depRows.size] do
    let dep := depRows.getD i default
    let (rep, w) := refineRep dep.rep dep.weight newNull nullBasis light
    if w < dep.weight then
      depRows := depRows.setIfInBounds i { dep with rep, weight := w }
  return depRows

def commitXorDep (ech : Echelon) (depRows : Array DepRow) (dep : DepRow) :
    Echelon × Array DepRow × Step :=
  let step : Step := .xor dep.row (bitsOfNat dep.rep)
  let ech := ech.noteKnown dep.row
  -- Sparse nullspace generator `rep ^^^ (1 <<< dst)` (weight `w + 1`)
  let newNull := dep.rep ^^^ (1 <<< dep.row)
  let nullBasis := ech.nullBasis.push newNull
  let light := insertLight ech.light newNull (dep.weight + 1)
  let ech := { ech with nullBasis, light }
  (ech, refineDepRows depRows newNull nullBasis light, step)

inductive CarryFate where
  | discard
  | ready (step : Step) (dst : Nat)
  | blocked

def carryFate (known : Array Bool) : CarryRel → CarryFate
  | .carry2 d x y =>
    if known.getD d false then .discard
    else if known.getD x false && known.getD y false then .ready (.carry2 d x y) d
    else .blocked
  | .carry3 d x y cin =>
    if known.getD d false then .discard
    else if known.getD x false && known.getD y false && known.getD cin false then
      .ready (.carry3 d x y cin) d
    else .blocked

def fireFirstCarry (known : Array Bool) (carries : Array CarryRel) :
    Option (Step × Nat) × Array CarryRel := Id.run do
  let mut fired : Option (Step × Nat) := none
  let mut kept : Array CarryRel := #[]
  for rel in carries do
    match fired with
    | some _ => kept := kept.push rel
    | none =>
      match carryFate known rel with
      | .discard => pure ()
      | .ready step dst => fired := some (step, dst)
      | .blocked => kept := kept.push rel
  return (fired, kept)

def eliminateColumn (ech : Echelon) (rem : Residual) (dst pivV pivC : Nat) :
    Echelon × Residual := Id.run do
  if pivV == 0 then
    return (ech.addNull pivC, rem)
  let col := ctzNat pivV
  let mut depRows := rem.depRows
  let mut remWork := rem.remWork
  let mut remComb := rem.remComb
  let mut unknowns : Array Nat := #[]
  for u in rem.unknowns do
    if u != dst then
      let v := remWork.getD u 0
      if v.testBit col then
        let v' := v ^^^ pivV
        let c' := remComb.getD u 0 ^^^ pivC
        if v' == 0 then
          let (rep, w) := minWeightRep c' ech.nullBasis ech.light
          depRows := depRows.push { row := u, rep, weight := w }
        else
          remWork := remWork.setIfInBounds u v'
          remComb := remComb.setIfInBounds u c'
          unknowns := unknowns.push u
      else
        unknowns := unknowns.push u
  return (ech, { remWork, remComb, unknowns, depRows })

def commitCarry (ech : Echelon) (rem : Residual) (dst : Nat) : Echelon × Residual :=
  let ech := ech.noteKnown dst
  let pivV := rem.remWork.getD dst 0
  let pivC := rem.remComb.getD dst 0 ^^^ (1 <<< dst)
  eliminateColumn ech rem dst pivV pivC

def deriveStep (ech : Echelon) (rem : Residual) (carries : Array CarryRel) :
    Option (Echelon × Residual × Array CarryRel × Step) := Id.run do
  if !rem.depRows.isEmpty then
    let (idx, dep) := pickLightestDep rem.depRows
    let (ech, depRows, step) := commitXorDep ech (removeDep rem.depRows idx) dep
    return some (ech, { rem with depRows }, carries, step)
  let (fired, carries) := fireFirstCarry ech.known carries
  match fired with
  | none => return none
  | some (step, dst) =>
    let (ech, rem) := commitCarry ech rem dst
    return some (ech, rem, carries, step)

def deriveSteps (initEch : Echelon) (initRem : Residual) (initCarries : Array CarryRel)
    (nRows : Nat) : Echelon × Array Step := Id.run do
  let mut ech := initEch
  let mut rem := initRem
  let mut carries := initCarries
  let mut steps : Array Step := #[]
  for _ in [:nRows] do
    match deriveStep ech rem carries with
    | none => break
    | some (ech', rem', carries', step) =>
      ech := ech'
      rem := rem'
      carries := carries'
      steps := steps.push step
  return (ech, steps)

-- Backward dead-code pruning from `sys.targets`
def pruneDeadSteps (nRows : Nat) (targets : List Nat) (steps : Array Step) : List Step := Id.run do
  let mut live := Array.replicate nRows false
  for r in targets do
    live := live.setIfInBounds r true
  let mut pruned : List Step := []
  for s in steps.reverse do
    if live.getD s.dst false then
      pruned := s :: pruned
      for src in s.inputs do
        live := live.setIfInBounds src true
  return pruned

public def synthesizeCircuit (sys : LinearCarrySystem) (guesses : List Nat) :
    Except String Circuit := Id.run do
  let ech := buildInitialEchelon sys guesses
  let rem := reduceUnknowns sys ech
  let (ech, steps) := deriveSteps ech rem sys.carries.toArray sys.nRows
  let missing := sys.targets.filter (fun r => !ech.known.getD r false)
  if !missing.isEmpty then
    return .error s!"Incomplete derivation; missing {missing.length} target bits (first: {missing.take 8})"
  return .ok { guesses, steps := pruneDeadSteps sys.nRows sys.targets steps }

-- ============================================================================
-- Xoroshiro `Xoroshiro` system builder (w=64, a=49, b=21, c=28, d=17)
-- ============================================================================

def basisRow (b i : Nat) : BitVec 384 := 1#384 <<< (b * 64 + i)
def xorRow (f g : Nat → BitVec 384) (i : Nat) : BitVec 384 := f i ^^^ g i
def rotlRow (f : Nat → BitVec 384) (k i : Nat) : BitVec 384 := f ((i + (64 - k)) % 64)
def shlRow (f : Nat → BitVec 384) (k i : Nat) : BitVec 384 := if k ≤ i then f (i - k) else 0#384
def addRow (fx fy fc : Nat → BitVec 384) (i : Nat) : BitVec 384 :=
  fx i ^^^ fy i ^^^ (if i == 0 then 0#384 else fc (i - 1))

abbrev rowLo := basisRow 0
abbrev rowHi := basisRow 1
abbrev rowT  := xorRow rowLo rowHi
abbrev rowL  := xorRow (xorRow (rotlRow rowLo 49) rowT) (shlRow rowT 21)
abbrev rowH  := rotlRow rowT 28
abbrev rowC0 := basisRow 2
abbrev rowS1 := addRow rowLo rowHi rowC0
abbrev rowC1 := basisRow 3
abbrev rowO1 := addRow (rotlRow rowS1 17) rowLo rowC1
abbrev rowC2 := basisRow 4
abbrev rowS2 := addRow rowL rowH rowC2
abbrev rowC3 := basisRow 5
abbrev rowO2 := addRow (rotlRow rowS2 17) rowL rowC3

public def regRow : Nat → Nat → BitVec 384
  | 0  => rowLo | 1  => rowHi | 2  => rowL  | 3  => rowH
  | 4  => rowC0 | 5  => rowS1 | 6  => rowC1 | 7  => rowO1
  | 8  => rowC2 | 9  => rowS2 | 10 => rowC3 | _  => rowO2

@[expose] public def carryChain (rc rx ry : Nat) (rotX : Bool := false) : List CarryRel :=
  let idxX (i : Nat) := rx * 64 + cond rotX ((i + 47) % 64) i
  .carry2 (rc * 64 + 0) (idxX 0) (ry * 64 + 0) ::
    (List.range 63).map fun k =>
      .carry3 (rc * 64 + (k + 1)) (idxX (k + 1)) (ry * 64 + (k + 1)) (rc * 64 + k)

@[expose] public def regIndices (r : Nat) : List Nat := List.range' (r * 64) 64

@[expose] public def xoroshiroSystem : LinearCarrySystem :=
  { nRows   := 768
    nCols   := 384
    rows    := Array.ofFn fun (idx : Fin 768) => regRow (idx.val / 64) (idx.val % 64)
    carries := carryChain 4 0 1 ++ carryChain 6 5 0 true ++
               carryChain 8 2 3 ++ carryChain 10 9 2 true
    obs     := regIndices 7 ++ regIndices 11
    targets := regIndices 0 ++ regIndices 1 }

public def carry (x y : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

public abbrev regL (lo hi : BitVec 64) : BitVec 64 := let t := lo ^^^ hi; rotl lo 49 ^^^ t ^^^ (t <<< 21)
public abbrev regH (lo hi : BitVec 64) : BitVec 64 := rotl (lo ^^^ hi) 28
public abbrev regS (lo hi : BitVec 64) : BitVec 64 := regL lo hi + regH lo hi

@[expose] public def Xoroshiro (s : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (rotl (s.1 + s.2) 17 + s.1, rotl (regS s.1 s.2) 17 + regL s.1 s.2)

public def reg (lo hi : BitVec 64) : Nat → BitVec 64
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

public def packBasis (lo hi : BitVec 64) : BitVec 384 :=
  reg lo hi 10 ++ (reg lo hi 8 ++ (reg lo hi 6 ++ (reg lo hi 4 ++ (reg lo hi 1 ++ reg lo hi 0))))

-- ============================================================================
-- Bit-level & combinator representation lemmas
-- ============================================================================

theorem carry_succ_eq (x y : BitVec 64) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      carry3Val (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x y false) := by
  simp only [BitVec.carry_succ, Bool.atLeastTwo, carry3Val]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

theorem getLsbD_carry (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (carry x y).getLsbD i = BitVec.carry (i + 1) x y false := by
  simp only [carry, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
             BitVec.getLsbD_add hi, carry_succ_eq, carry3Val]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

theorem getLsbD_rotl (x : BitVec 64) (k i : Nat) (hi : i < 64) (hk : k < 64 := by decide) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi, decide_true, Bool.true_and]
  by_cases hlt : i < k
  · rw [show (i + (64 - k)) % 64 = 64 - k + i by omega]; simp [hlt]
  · rw [show (i + (64 - k)) % 64 = i - k by omega]
    simp [hlt, show 64 ≤ 64 - k + i by omega]


theorem gf2Dot_unit {n : Nat} (v : BitVec n) (idx : Nat) (h : idx < n) :
    gf2Dot (1#n <<< idx) v = v.getLsbD idx := by
  have haux : ∀ k ≤ n, gf2DotAux k (1#n <<< idx) v = if idx < k then v.getLsbD idx else false := by
    intro k
    induction k with
    | zero => intro _; simp [gf2DotAux]
    | succ k ih =>
      intro hk
      have hbit : (1#n <<< idx).getLsbD k = decide (idx = k) := by
        rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        by_cases h' : idx = k
        · subst h'; simp; omega
        · simp [h']; omega
      simp only [gf2DotAux, ih (by omega), hbit]
      by_cases h' : idx = k
      · subst h'; simp
      · simp [h', show idx < k + 1 ↔ idx < k by omega]
  rw [gf2Dot, haux n (Nat.le_refl _), ite_eq_left h]

abbrev Represents (B : BitVec 384) (f : Nat → BitVec 384) (x : BitVec 64) : Prop :=
  ∀ i < 64, gf2Dot (f i) B = x.getLsbD i

theorem Represents.xor {B : BitVec 384} {f g : Nat → BitVec 384} {x y : BitVec 64}
    (hf : Represents B f x) (hg : Represents B g y) :
    Represents B (xorRow f g) (x ^^^ y) := fun i hi => by
  rw [xorRow, gf2Dot_xor, hf i hi, hg i hi, BitVec.getLsbD_xor]

theorem Represents.rotl {B : BitVec 384} {f : Nat → BitVec 384} {x : BitVec 64}
    (hf : Represents B f x) (k : Nat) (hk : k < 64 := by decide) :
    Represents B (rotlRow f k) (rotl x k) := fun i hi => by
  rw [rotlRow, getLsbD_rotl x k i hi hk, hf _ (Nat.mod_lt _ (by decide))]

theorem Represents.shl {B : BitVec 384} {f : Nat → BitVec 384} {x : BitVec 64}
    (hf : Represents B f x) (k : Nat) :
    Represents B (shlRow f k) (x <<< k) := fun i hi => by
  simp only [shlRow, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  split
  · rw [hf (i - k) (by omega)]; simp [show ¬ i < k by omega]
  · rw [gf2Dot_zero]; simp [show i < k by omega]

theorem Represents.add {B : BitVec 384} {fx fy fc : Nat → BitVec 384} {x y : BitVec 64}
    (hx : Represents B fx x) (hy : Represents B fy y) (hc : Represents B fc (carry x y)) :
    Represents B (addRow fx fy fc) (x + y) := fun i hi => by
  rw [addRow, gf2Dot_xor, gf2Dot_xor, hx i hi, hy i hi, BitVec.getLsbD_add hi]
  cases i with
  | zero => simp [gf2Dot_zero, BitVec.carry_zero]
  | succ k =>
    simp only [beq_iff_eq, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hc k (by omega), getLsbD_carry x y k (by omega)]
    cases x.getLsbD (k + 1) <;> cases y.getLsbD (k + 1) <;>
      cases BitVec.carry (k + 1) x y false <;> rfl

theorem represents_basis (lo hi : BitVec 64) (b : Nat) (hb : b < 6 := by decide) :
    Represents (packBasis lo hi) (basisRow b)
      (reg lo hi (match b with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 8 | _ => 10)) := by
  intro j hj
  rw [basisRow, gf2Dot_unit _ _ (by omega)]
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp only [packBasis, reg, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)
  | _ + 6, h => omega

theorem represents_reg (lo hi : BitVec 64) :
    ∀ r < 12, Represents (packBasis lo hi) (regRow r) (reg lo hi r) := by
  have h0  := represents_basis lo hi 0
  have h1  := represents_basis lo hi 1
  have hT  := h0.xor h1
  have h2  := ((h0.rotl 49).xor hT).xor (hT.shl 21)
  have h3  := hT.rotl 28
  have h4  := represents_basis lo hi 2
  have h5  := h0.add h1 h4
  have h6  := represents_basis lo hi 3
  have h7  := (h5.rotl 17).add h0 h6
  have h8  := represents_basis lo hi 4
  have h9  := h2.add h3 h8
  have h10 := represents_basis lo hi 5
  have h11 := (h9.rotl 17).add h2 h10
  intro r hr
  match r, hr with
  | 0, _  => exact h0  | 1, _  => exact h1  | 2, _  => exact h2  | 3, _  => exact h3
  | 4, _  => exact h4  | 5, _  => exact h5  | 6, _  => exact h6  | 7, _  => exact h7
  | 8, _  => exact h8  | 9, _  => exact h9  | 10, _ => exact h10 | 11, _ => exact h11
  | _ + 12, h => omega

public theorem evalRow_reg (lo hi : BitVec 64) (r i : Nat) (hi64 : i < 64)
    (hr : r < 12 := by decide) :
    xoroshiroSystem.evalRow (packBasis lo hi) (r * 64 + i) = (reg lo hi r).getLsbD i := by
  have hlt : r * 64 + i < 768 := by omega
  have hsize : xoroshiroSystem.rows.size = 768 := by
    simp only [xoroshiroSystem, Array.size_ofFn]
  rw [show xoroshiroSystem.evalRow (packBasis lo hi) (r * 64 + i) =
      gf2Dot (xoroshiroSystem.rows[r * 64 + i]'(by omega)) (packBasis lo hi) by
    simp [LinearCarrySystem.evalRow, LinearCarrySystem.row, getAt, hsize, hlt]]
  simp only [xoroshiroSystem, Array.getElem_ofFn,
             show (r * 64 + i) / 64 = r by omega,
             show (r * 64 + i) % 64 = i by omega]
  exact represents_reg lo hi r hr i hi64

public theorem carryChain_ok (lo hi : BitVec 64) (rc rx ry : Nat) (rotX : Bool)
    (hcarry : reg lo hi rc =
      carry (cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)) (reg lo hi ry))
    {rel : CarryRel} (hrel : rel ∈ carryChain rc rx ry rotX)
    (hrc : rc < 12 := by decide) (hrx : rx < 12 := by decide) (hry : ry < 12 := by decide) :
    rel.holds (xoroshiroSystem.evalRow (packBasis lo hi)) := by
  let x := cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)
  let y := reg lo hi ry
  have hx (i : Nat) (hi64 : i < 64) :
      xoroshiroSystem.evalRow (packBasis lo hi) (rx * 64 + cond rotX ((i + 47) % 64) i) =
        x.getLsbD i := by
    cases rotX
    · exact evalRow_reg lo hi rx i hi64 hrx
    · rw [show x = rotl (reg lo hi rx) 17 from rfl, getLsbD_rotl _ 17 i hi64]
      exact evalRow_reg lo hi rx _ (Nat.mod_lt _ (by decide)) hrx
  simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at hrel
  rcases hrel with rfl | ⟨k, hk, rfl⟩
  · simp only [CarryRel.holds, carry2Val]
    rw [hx 0 (by decide), evalRow_reg lo hi ry 0 (by decide) hry,
        evalRow_reg lo hi rc 0 (by decide) hrc, hcarry,
        getLsbD_carry x y 0 (by decide), carry_succ_eq, BitVec.carry_zero]
    simp [carry3Val, y]
  · simp only [CarryRel.holds]
    rw [hx (k + 1) (by omega), evalRow_reg lo hi ry (k + 1) (by omega) hry,
        evalRow_reg lo hi rc (k + 1) (by omega) hrc, evalRow_reg lo hi rc k (by omega) hrc,
        hcarry, getLsbD_carry x y (k + 1) (by omega), getLsbD_carry x y k (by omega),
        carry_succ_eq]

-- ============================================================================
-- Model & public entry points
-- ============================================================================

theorem packTrace_regIndices (lo hi : BitVec 64) (a b : Nat)
    (ha : a < 12 := by decide) (hb : b < 12 := by decide) :
    packTrace (xoroshiroSystem.evalRow (packBasis lo hi)) (regIndices a ++ regIndices b) =
      (reg lo hi b ++ reg lo hi a).cast (by simp [regIndices]) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj128 : j < 128 := by simpa [regIndices] using hj
  rw [getLsbD_packTrace _ _ j hj, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : j < 64
  · simp only [hlt, ite_true]
    rw [show (regIndices a ++ regIndices b)[j] = a * 64 + j by
      simp [regIndices, List.getElem_append_left, hlt]]
    exact evalRow_reg lo hi a j hlt ha
  · simp only [hlt, ite_false]
    rw [show (regIndices a ++ regIndices b)[j] = b * 64 + (j - 64) by
      simp [regIndices, List.getElem_append_right, show 64 ≤ j by omega]]
    exact evalRow_reg lo hi b (j - 64) (by omega) hb

public theorem Xoroshiro_eq_reg (lo hi : BitVec 64) :
    Xoroshiro (lo, hi) = (reg lo hi 7, reg lo hi 11) := by
  simp only [Xoroshiro, reg]

@[expose] public def xoroshiroModel : SystemModel xoroshiroSystem Xoroshiro where
  basisOf    := fun (lo, hi) => packBasis lo hi
  extractObs := fun y => BitVec.cast (by simp [xoroshiroSystem, regIndices]) (y.2 ++ y.1)
  packTarget := fun v => (BitVec.extractLsb' 0 64 v, BitVec.extractLsb' 64 64 v)
  carries_ok := by
    intro ⟨lo, hi⟩ rel hrel
    simp only [xoroshiroSystem, List.mem_append, or_assoc] at hrel
    rcases hrel with h | h | h | h
    · exact carryChain_ok lo hi 4 0 1 false rfl h
    · exact carryChain_ok lo hi 6 5 0 true rfl h
    · exact carryChain_ok lo hi 8 2 3 false rfl h
    · exact carryChain_ok lo hi 10 9 2 true rfl h
  obs_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    rw [Xoroshiro_eq_reg]
    exact (packTrace_regIndices lo hi 7 11).symm
  target_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    have htargets : packTrace (xoroshiroSystem.evalRow (packBasis lo hi)) xoroshiroSystem.targets =
        (reg lo hi 1 ++ reg lo hi 0).cast (by simp [xoroshiroSystem, regIndices]) :=
      packTrace_regIndices lo hi 0 1
    rw [htargets, BitVec.extractLsb'_cast, BitVec.extractLsb'_cast,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    rfl

@[expose] public def mkXoroshiroSolution (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) :
    BitReconstructor Xoroshiro circ.guesses.length :=
  xoroshiroModel.mkReconstructor circ h


public def guessesFromMask (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

public def synthCircuitFromMask (mask : BitVec 768) : Except String Circuit :=
  synthesizeCircuit xoroshiroSystem (guessesFromMask mask)
