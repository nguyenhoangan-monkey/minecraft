module

public import Minecraft.Computability.CircuitIR


@[inline] def popcount64 (x : UInt64) : Nat :=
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
    acc := acc + popcount64 (UInt64.ofNat x)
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

def lightestCosetRep (c0 : Nat) (basis : Array Nat) (light : Array (Nat × Nat)) : Nat × Nat :=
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


def reduceByPivots (pivCols pivWork pivComb : Array Nat) (vec comb : Nat) : Nat × Nat := Id.run do
  let mut vec := vec
  let mut comb := comb
  for p in [:pivCols.size] do
    if vec.testBit (pivCols.getD p 0) then
      vec := vec ^^^ pivWork.getD p 0
      comb := comb ^^^ pivComb.getD p 0
  return (vec, comb)

def toFinList (n : Nat) (xs : List Nat) : List (Fin n) :=
  xs.filterMap fun x => if h : x < n then some ⟨x, h⟩ else none

structure DepRow (nRows : Nat) where
  row : Fin nRows
  rep : Nat
  weight : Nat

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

def Echelon.absorbRow {nRows nCols : Nat} (ech : Echelon)
    (sys : ArxGf2System nRows nCols) (r : Fin nRows) : Echelon := Id.run do
  if ech.known.getD r.val false then
    return ech
  let ech := ech.noteKnown r.val
  let (v, c) := reduceByPivots ech.pivCols ech.pivWork ech.pivComb (sys.row r).toNat (1 <<< r.val)
  if v == 0 then
    return ech.addNull c
  else
    return { ech with
      pivCols := ech.pivCols.push (ctzNat v)
      pivWork := ech.pivWork.push v
      pivComb := ech.pivComb.push c }

def echelonOfObsAndGuesses {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) (guesses : List (Fin nRows)) : Echelon := Id.run do
  let mut ech := Echelon.empty nRows
  for r in sys.obs ++ guesses do
    ech := ech.absorbRow sys r
  return ech

structure Residual (nRows : Nat) where
  remWork : Array Nat
  remComb : Array Nat
  unknowns : Array (Fin nRows)
  depRows : Array (DepRow nRows)

def residualAgainstInitialPivots {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) (ech : Echelon) : Residual nRows := Id.run do
  let mut remWork := Array.replicate nRows 0
  let mut remComb := Array.replicate nRows 0
  let mut unknowns : Array (Fin nRows) := #[]
  let mut depRows : Array (DepRow nRows) := #[]
  for i in [:nRows] do
    if h : i < nRows then
      let r : Fin nRows := ⟨i, h⟩
      if !ech.known.getD i false then
        let (v, c) := reduceByPivots ech.pivCols ech.pivWork ech.pivComb (sys.row r).toNat 0
        if v == 0 then
          let (rep, w) := lightestCosetRep c ech.nullBasis ech.light
          depRows := depRows.push { row := r, rep, weight := w }
        else
          remWork := remWork.setIfInBounds i v
          remComb := remComb.setIfInBounds i c
          unknowns := unknowns.push r
  return { remWork, remComb, unknowns, depRows }

def pickLightestDep {nRows : Nat} (depRows : Array (DepRow nRows)) :
    Option (Nat × DepRow nRows) := Id.run do
  let some first := depRows[0]? | return none
  let mut bestIdx : Nat := 0
  let mut best := first
  for i in [1 : depRows.size] do
    if let some e := depRows[i]? then
      if e.weight < best.weight || (e.weight == best.weight && e.row.val < best.row.val) then
        bestIdx := i
        best := e
  return some (bestIdx, best)

def removeDep {α : Type} (depRows : Array α) (idx : Nat) : Array α :=
  (depRows.swapIfInBounds idx (depRows.size - 1)).pop

def refineDepRows {nRows : Nat} (depRows : Array (DepRow nRows)) (newNull : Nat)
    (nullBasis : Array Nat) (light : Array (Nat × Nat)) : Array (DepRow nRows) :=
  depRows.map fun dep =>
    let (rep, w) := refineRep dep.rep dep.weight newNull nullBasis light
    if w < dep.weight then { dep with rep, weight := w } else dep

def commitXorDep {nRows : Nat} (ech : Echelon) (depRows : Array (DepRow nRows))
    (dep : DepRow nRows) : Echelon × Array (DepRow nRows) × CircuitStep nRows :=
  let step : CircuitStep nRows := .xor dep.row (toFinList nRows (bitsOfNat dep.rep))
  let ech := ech.noteKnown dep.row.val
  -- Sparse nullspace generator `rep ^^^ (1 <<< dst)` (weight `w + 1`)
  let newNull := dep.rep ^^^ (1 <<< dep.row.val)
  let nullBasis := ech.nullBasis.push newNull
  let light := insertLight ech.light newNull (dep.weight + 1)
  let ech := { ech with nullBasis, light }
  (ech, refineDepRows depRows newNull nullBasis light, step)

inductive CarryFate (nRows : Nat) where
  | discard
  | ready (step : CircuitStep nRows) (dst : Nat)
  | blocked

def carryFate {nRows : Nat} (known : Array Bool) : CarryRel nRows → CarryFate nRows
  | .carry2 d x y =>
    if known.getD d.val false then .discard
    else if known.getD x.val false && known.getD y.val false then .ready (.carry2 d x y) d.val
    else .blocked
  | .carry3 d x y cin =>
    if known.getD d.val false then .discard
    else if known.getD x.val false && known.getD y.val false && known.getD cin.val false then
      .ready (.carry3 d x y cin) d.val
    else .blocked

def fireFirstCarry {nRows : Nat} (known : Array Bool) (carries : Array (CarryRel nRows)) :
    Option (CircuitStep nRows × Nat) × Array (CarryRel nRows) := Id.run do
  let mut fired : Option (CircuitStep nRows × Nat) := none
  let mut kept : Array (CarryRel nRows) := #[]
  for rel in carries do
    match fired with
    | some _ => kept := kept.push rel
    | none =>
      match carryFate known rel with
      | .discard => pure ()
      | .ready step dst => fired := some (step, dst)
      | .blocked => kept := kept.push rel
  return (fired, kept)

def eliminateColumn {nRows : Nat} (ech : Echelon) (rem : Residual nRows)
    (dst pivV pivC : Nat) : Echelon × Residual nRows := Id.run do
  if pivV == 0 then
    return (ech.addNull pivC, rem)
  let col := ctzNat pivV
  let mut depRows := rem.depRows
  let mut remWork := rem.remWork
  let mut remComb := rem.remComb
  let mut unknowns : Array (Fin nRows) := #[]
  for u in rem.unknowns do
    if u.val != dst then
      let v := remWork.getD u.val 0
      if v.testBit col then
        let v' := v ^^^ pivV
        let c' := remComb.getD u.val 0 ^^^ pivC
        if v' == 0 then
          let (rep, w) := lightestCosetRep c' ech.nullBasis ech.light
          depRows := depRows.push { row := u, rep, weight := w }
        else
          remWork := remWork.setIfInBounds u.val v'
          remComb := remComb.setIfInBounds u.val c'
          unknowns := unknowns.push u
      else
        unknowns := unknowns.push u
  return (ech, { remWork, remComb, unknowns, depRows })

def commitCarry {nRows : Nat} (ech : Echelon) (rem : Residual nRows) (dst : Nat) :
    Echelon × Residual nRows :=
  let ech := ech.noteKnown dst
  let pivV := rem.remWork.getD dst 0
  let pivC := rem.remComb.getD dst 0 ^^^ (1 <<< dst)
  eliminateColumn ech rem dst pivV pivC

def deriveStep {nRows : Nat} (ech : Echelon) (rem : Residual nRows)
    (carries : Array (CarryRel nRows)) :
    Option (Echelon × Residual nRows × Array (CarryRel nRows) × CircuitStep nRows) := Id.run do
  if let some (idx, dep) := pickLightestDep rem.depRows then
    let (ech, depRows, step) := commitXorDep ech (removeDep rem.depRows idx) dep
    return some (ech, { rem with depRows }, carries, step)
  let (fired, carries) := fireFirstCarry ech.known carries
  match fired with
  | none => return none
  | some (step, dst) =>
    let (ech, rem) := commitCarry ech rem dst
    return some (ech, rem, carries, step)

def deriveSteps {nRows : Nat} (initEch : Echelon) (initRem : Residual nRows)
    (initCarries : Array (CarryRel nRows)) : Echelon × Array (CircuitStep nRows) := Id.run do
  let mut ech := initEch
  let mut rem := initRem
  let mut carries := initCarries
  let mut steps : Array (CircuitStep nRows) := #[]
  for _ in [:nRows] do
    match deriveStep ech rem carries with
    | none => break
    | some (ech', rem', carries', step) =>
      ech := ech'
      rem := rem'
      carries := carries'
      steps := steps.push step
  return (ech, steps)

def pruneBackwardFromTargets {nRows : Nat} (targets : List (Fin nRows))
    (steps : Array (CircuitStep nRows)) : List (CircuitStep nRows) := Id.run do
  let mut live := Array.replicate nRows false
  for r in targets do
    live := live.setIfInBounds r.val true
  let mut pruned : List (CircuitStep nRows) := []
  for s in steps.reverse do
    if live.getD s.dst.val false then
      pruned := s :: pruned
      for src in s.inputs do
        live := live.setIfInBounds src.val true
  return pruned


public def synthesizeCircuit {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) (guesses : List (Fin nRows)) :
    Except String (Circuit nRows) := Id.run do
  let ech := echelonOfObsAndGuesses sys guesses
  let rem := residualAgainstInitialPivots sys ech
  let (ech, steps) := deriveSteps ech rem sys.carries.toArray
  let missing := sys.targets.filter (fun r => !ech.known.getD r.val false)
  if !missing.isEmpty then
    return .error s!"Incomplete derivation; missing {missing.length} target bits (first: {missing.take 8})"
  return .ok { guesses, steps := pruneBackwardFromTargets sys.targets steps }
