module

public import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR

namespace CircuitIR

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

/-- Keeps up to 32 lightest `(weight, vec)` nullspace vectors sorted ascending by weight. -/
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
  let mut cand := c0
  let mut prevGray : Nat := 0
  for g in [1 : 1 <<< limit] do
    let gray := g ^^^ (g >>> 1)
    cand := cand ^^^ basis.getD (ctzUInt64 (UInt64.ofNat (gray ^^^ prevGray))) 0
    prevGray := gray
    let w := popcountNat cand
    if w < bestW then
      best := cand
      bestW := w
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
      let cand := best ^^^ vec
      let w := popcountNat cand
      if w < bestW then
        best := cand
        bestW := w
        improved := true
        if bestW <= 1 then return (best, bestW)
  if light.size > 1 then
    improved := true
    while improved do
      improved := false
      for i in [:light.size] do
        let li := (light.getD i (0, 0)).2
        let mut bi := best ^^^ li
        for j in [i + 1 : light.size] do
          let cand := bi ^^^ (light.getD j (0, 0)).2
          let w := popcountNat cand
          if w < bestW then
            best := cand
            bestW := w
            bi := best ^^^ li
            improved := true
            if bestW <= 1 then return (best, bestW)
  return (best, bestW)

def minWeightRep (c0 : Nat) (basis : Array Nat) (light : Array (Nat × Nat)) : Nat × Nat :=
  if basis.size <= 10 then
    exactMinWeight c0 basis
  else
    greedyDescent c0 (popcountNat c0) basis light

/-- Incrementally refines an already-minimized `(curRep, curW)` after appending `newNull`. -/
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
    for (_, lvec) in light do
      if lvec != newNull then
        let cand := shifted ^^^ lvec
        let w := popcountNat cand
        if w < bestW then
          best := cand
          bestW := w
    if bestW < curW then
      return greedyDescent best bestW basis light
    return (best, bestW)

-- ============================================================================
-- Incremental GF(2) circuit synthesizer
-- ============================================================================

/-- Synthesizes a pruned `Circuit` for any `LinearCarrySystem` given `guesses`
    (unknown bits to brute-force; `sys.obs` are automatically marked known). -/
public def synthesizeCircuit (sys : LinearCarrySystem) (guesses : List Nat) :
    Except String Circuit := Id.run do
  let nRows := sys.nRows
  let mut known := Array.replicate nRows false
  let mut pivCols : Array Nat := #[]
  let mut pivWork : Array Nat := #[]
  let mut pivComb : Array Nat := #[]
  let mut nullBasis : Array Nat := #[]
  let mut light : Array (Nat × Nat) := #[]

  -- Build initial sequential-pivot echelon basis from `obs` and `guesses`
  for r in sys.obs ++ guesses do
    if r < nRows && !known.getD r false then
      known := known.setIfInBounds r true
      let mut v := (sys.row r).toNat
      let mut c := 1 <<< r
      for p in [:pivCols.size] do
        if v.testBit (pivCols.getD p 0) then
          v := v ^^^ pivWork.getD p 0
          c := c ^^^ pivComb.getD p 0
      if v == 0 then
        nullBasis := nullBasis.push c
        light := insertLight light c (popcountNat c)
      else
        pivCols := pivCols.push (ctzNat v)
        pivWork := pivWork.push v
        pivComb := pivComb.push c

  -- Reduce every unknown row once against the initial pivots
  let mut remWork := Array.replicate nRows 0
  let mut remComb := Array.replicate nRows 0
  let mut unknowns : Array Nat := #[]
  let mut depRows : Array (Nat × Nat × Nat) := #[]

  for r in [:nRows] do
    if !known.getD r false then
      let mut v := (sys.row r).toNat
      let mut c : Nat := 0
      for p in [:pivCols.size] do
        if v.testBit (pivCols.getD p 0) then
          v := v ^^^ pivWork.getD p 0
          c := c ^^^ pivComb.getD p 0
      if v == 0 then
        let (rep, w) := minWeightRep c nullBasis light
        depRows := depRows.push (r, rep, w)
      else
        remWork := remWork.setIfInBounds r v
        remComb := remComb.setIfInBounds r c
        unknowns := unknowns.push r

  let mut carries : Array CarryRel := sys.carries.toArray
  let mut steps : Array Step := #[]

  for _ in [:nRows] do
    if !depRows.isEmpty then
      let mut bestIdx : Nat := 0
      let mut bestEntry := depRows.getD 0 (0, 0, 0)
      for i in [1 : depRows.size] do
        let e := depRows.getD i (0, 0, 0)
        if e.2.2 < bestEntry.2.2 || (e.2.2 == bestEntry.2.2 && e.1 < bestEntry.1) then
          bestIdx := i
          bestEntry := e
      let (dst, rep, w) := bestEntry
      let lastIdx := depRows.size - 1
      if bestIdx != lastIdx then
        depRows := depRows.setIfInBounds bestIdx (depRows.getD lastIdx (0, 0, 0))
      depRows := depRows.pop

      steps := steps.push (.xor dst (bitsOfNat rep))
      known := known.setIfInBounds dst true

      -- Sparse nullspace generator `rep ^^^ (1 <<< dst)` (weight `w + 1`)
      let newNull := rep ^^^ (1 <<< dst)
      nullBasis := nullBasis.push newNull
      light := insertLight light newNull (w + 1)

      for i in [:depRows.size] do
        let (u, curRep, curW) := depRows.getD i (0, 0, 0)
        let (rep', w') := refineRep curRep curW newNull nullBasis light
        if w' < curW then
          depRows := depRows.setIfInBounds i (u, rep', w')
    else
      let mut fired : Option (Step × Nat) := none
      let mut nextCarries : Array CarryRel := #[]
      for rel in carries do
        match fired with
        | some _ => nextCarries := nextCarries.push rel
        | none =>
          match rel with
          | .carry2 d x y =>
            if known.getD d false then
              pure ()
            else if known.getD x false && known.getD y false then
              fired := some (.carry2 d x y, d)
            else
              nextCarries := nextCarries.push rel
          | .carry3 d x y cin =>
            if known.getD d false then
              pure ()
            else if known.getD x false && known.getD y false && known.getD cin false then
              fired := some (.carry3 d x y cin, d)
            else
              nextCarries := nextCarries.push rel
      carries := nextCarries
      match fired with
      | none => break
      | some (step, dst) =>
        steps := steps.push step
        known := known.setIfInBounds dst true
        let pivV := remWork.getD dst 0
        let pivC := remComb.getD dst 0 ^^^ (1 <<< dst)
        if pivV == 0 then
          nullBasis := nullBasis.push pivC
          light := insertLight light pivC (popcountNat pivC)
        else
          let col := ctzNat pivV
          let mut nextUnknowns : Array Nat := #[]
          for u in unknowns do
            if u != dst then
              let v := remWork.getD u 0
              if v.testBit col then
                let v' := v ^^^ pivV
                let c' := remComb.getD u 0 ^^^ pivC
                if v' == 0 then
                  let (rep, w) := minWeightRep c' nullBasis light
                  depRows := depRows.push (u, rep, w)
                else
                  remWork := remWork.setIfInBounds u v'
                  remComb := remComb.setIfInBounds u c'
                  nextUnknowns := nextUnknowns.push u
              else
                nextUnknowns := nextUnknowns.push u
          unknowns := nextUnknowns

  let missing := sys.targets.filter (fun r => !known.getD r false)
  if !missing.isEmpty then
    return .error s!"Incomplete derivation; missing {missing.length} target bits (first: {missing.take 8})"

  -- Backward dead-code pruning from `sys.targets`
  let mut live := Array.replicate nRows false
  for r in sys.targets do
    live := live.setIfInBounds r true

  let mut pruned : List Step := []
  for s in steps.reverse do
    match s with
    | .xor d xs =>
      if live.getD d false then
        pruned := s :: pruned
        for src in xs do
          live := live.setIfInBounds src true
    | .carry2 d x y =>
      if live.getD d false then
        pruned := s :: pruned
        live := live.setIfInBounds x true
        live := live.setIfInBounds y true
    | .carry3 d x y c =>
      if live.getD d false then
        pruned := s :: pruned
        live := live.setIfInBounds x true
        live := live.setIfInBounds y true
        live := live.setIfInBounds c true

  return .ok { guesses, steps := pruned }

-- ============================================================================
-- Xoroshiro `From2NextLongs` system builder (w=64, a=49, b=21, c=28, d=17)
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

public def carryChain (rc rx ry : Nat) (rotX : Bool := false) : List CarryRel :=
  let idxX (i : Nat) := rx * 64 + cond rotX ((i + 47) % 64) i
  .carry2 (rc * 64 + 0) (idxX 0) (ry * 64 + 0) ::
    (List.range 63).map fun k =>
      .carry3 (rc * 64 + (k + 1)) (idxX (k + 1)) (ry * 64 + (k + 1)) (rc * 64 + k)

@[expose] public def xoroshiroSystem : LinearCarrySystem :=
  { nRows   := 768
    nCols   := 384
    rows    := Array.ofFn fun (idx : Fin 768) => regRow (idx.val / 64) (idx.val % 64)
    carries := carryChain 4 0 1 ++ carryChain 6 5 0 true ++
               carryChain 8 2 3 ++ carryChain 10 9 2 true
    obs     := List.range' 448 64 ++ List.range' 704 64
    targets := List.range 128 }

@[expose] public def rotl (x : BitVec 64) (k : Nat) : BitVec 64 := (x <<< k) ||| (x >>> (64 - k))
public def carry (x y : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

public abbrev regL (lo hi : BitVec 64) : BitVec 64 := let t := lo ^^^ hi; rotl lo 49 ^^^ t ^^^ (t <<< 21)
public abbrev regH (lo hi : BitVec 64) : BitVec 64 := rotl (lo ^^^ hi) 28
public abbrev regS (lo hi : BitVec 64) : BitVec 64 := regL lo hi + regH lo hi

@[expose] public def From2NextLongs (s : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (rotl (s.1 + s.2) 17 + s.1, rotl (regS s.1 s.2) 17 + regL s.1 s.2)

public abbrev From2NextLongsReconstructor (k : Nat) :=
  BitReconstructor From2NextLongs k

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

theorem evalRow_reg (lo hi : BitVec 64) (r i : Nat) (hi' : i < 64)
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
  exact represents_reg lo hi r hr i hi'

public theorem carryChain_ok (lo hi : BitVec 64) (rc rx ry : Nat) (rotX : Bool)
    (hrc : rc < 12) (hrx : rx < 12) (hry : ry < 12)
    (hcarry : reg lo hi rc =
      carry (cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)) (reg lo hi ry))
    {rel : CarryRel} (hrel : rel ∈ carryChain rc rx ry rotX) :
    rel.holds (xoroshiroSystem.evalRow (packBasis lo hi)) := by
  let x := cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)
  let y := reg lo hi ry
  have hx (i : Nat) (hi' : i < 64) :
      xoroshiroSystem.evalRow (packBasis lo hi) (rx * 64 + cond rotX ((i + 47) % 64) i) =
        x.getLsbD i := by
    cases rotX
    · exact evalRow_reg lo hi rx i hi' hrx
    · rw [show x = rotl (reg lo hi rx) 17 from rfl, getLsbD_rotl _ 17 i hi']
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

@[expose] public def xoroshiroModel : SystemModel xoroshiroSystem From2NextLongs where
  basisOf    := fun (lo, hi) => packBasis lo hi
  extractObs := fun y => BitVec.cast (by simp [xoroshiroSystem]) (y.2 ++ y.1)
  packTarget := fun v => (BitVec.extractLsb' 0 64 v, BitVec.extractLsb' 64 64 v)
  carries_ok := by
    intro ⟨lo, hi⟩ rel hrel
    simp only [xoroshiroSystem, List.mem_append] at hrel
    rcases hrel with ((h | h) | h) | h
    · exact carryChain_ok lo hi 4 0 1 false (by decide) (by decide) (by decide) rfl h
    · exact carryChain_ok lo hi 6 5 0 true  (by decide) (by decide) (by decide) rfl h
    · exact carryChain_ok lo hi 8 2 3 false (by decide) (by decide) (by decide) rfl h
    · exact carryChain_ok lo hi 10 9 2 true (by decide) (by decide) (by decide) rfl h
  obs_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hjw : j < 128 := by simpa [xoroshiroSystem] using hj
    rw [getLsbD_packTrace _ _ j hj, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : j < 64
    · simp only [hlt, ite_true]
      rw [show xoroshiroSystem.obs[j] = 7 * 64 + j by
        simp [xoroshiroSystem, List.getElem_append_left, hlt]]
      exact (evalRow_reg lo hi 7 j hlt).symm
    · simp only [hlt, ite_false]
      rw [show xoroshiroSystem.obs[j] = 11 * 64 + (j - 64) by
        simp [xoroshiroSystem, List.getElem_append_right, show 64 ≤ j by omega]]
      exact (evalRow_reg lo hi 11 (j - 64) (by omega)).symm
  target_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    apply Prod.ext <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi')
    · have hlen : i < xoroshiroSystem.targets.length := by simp [xoroshiroSystem]; omega
      simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
                 getLsbD_packTrace _ _ i hlen]
      rw [show xoroshiroSystem.targets[i] = 0 * 64 + i by simp [xoroshiroSystem]]
      exact evalRow_reg lo hi 0 i hi'
    · have hlen : 64 + i < xoroshiroSystem.targets.length := by simp [xoroshiroSystem]; omega
      simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
                 getLsbD_packTrace _ _ (64 + i) hlen]
      rw [show xoroshiroSystem.targets[64 + i] = 1 * 64 + i by simp [xoroshiroSystem]]
      exact evalRow_reg lo hi 1 i hi'

@[expose] public def mkXoroshiroSolution (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) :
    From2NextLongsReconstructor circ.guesses.length :=
  xoroshiroModel.mkReconstructor circ h


-- compile time, usually fails, need to simplify further
public def fromMask (mask : BitVec 768) :
    Except String (Σ k, From2NextLongsReconstructor k) := do
  let gs := (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)
  let circ ← synthesizeCircuit xoroshiroSystem gs
  if h : circ.check xoroshiroSystem = true then
    .ok ⟨circ.guesses.length, mkXoroshiroSolution circ h⟩
  else
    .error "synthesized circuit failed self-check"

end CircuitIR
