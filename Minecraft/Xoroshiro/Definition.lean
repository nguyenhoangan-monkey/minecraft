module

public import Mathlib.Data.FinEnum

public import Minecraft.Computability.Unranker
public import Minecraft.Reference
import Mathlib.Tactic.Lemma
import Minecraft.Xoroshiro.CircuitSynth

public abbrev SeedPair  := u64 × u64
public abbrev TwoOutputs := u64 × u64
public abbrev ThreeOutputs := u64 × u64 × u64
public abbrev FourOutputs := u64 × u64 × u64 × u64

-- A 2-input to 2-output map is bijective, so every output pair has an input.
-- A third output guessed with no knowledge of the RNG is right with probability 1/2^64.
-- An efficient 2^40 search is right with probability 1/2^40, which does not separate
-- 2^39 from 2^40 - 1. A fourth output resolves that to one case, probability 1/2^64.


public def next64DoubleThenOne (s : SeedPair) : ThreeOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    return (out1, out2, out3)
  ).run' s

public def next64DoubleThenTwo (s : SeedPair) : FourOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    let out4 ← next64
    return (out1, out2, out3, out4)
  ).run' s

public abbrev firstTwoOfThree (o : ThreeOutputs) : TwoOutputs := (o.1, o.2.1)
public abbrev firstTwoOfFour (o : FourOutputs) : TwoOutputs := (o.1, o.2.1)

public theorem next64Triple_proj (s : SeedPair) :
    firstTwoOfThree (next64DoubleThenOne s) = From2NextLongs s := by rfl

public theorem next64Quadruple_proj (s : SeedPair) :
    firstTwoOfFour (next64DoubleThenTwo s) = From2NextLongs s := by rfl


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

public def xoroshiroWordRows : Nat → Nat → BitVec 384
  | 0  => rowLo | 1  => rowHi | 2  => rowL  | 3  => rowH
  | 4  => rowC0 | 5  => rowS1 | 6  => rowC1 | 7  => rowO1
  | 8  => rowC2 | 9  => rowS2 | 10 => rowC3 | _  => rowO2

@[expose] public def carryChain (rc rx ry : Nat) (rotX : Bool := false) : List CarryRel :=
  let idxX (i : Nat) := rx * 64 + cond rotX ((i + 47) % 64) i
  .carry2 (rc * 64 + 0) (idxX 0) (ry * 64 + 0) ::
    (List.range 63).map fun k =>
      .carry3 (rc * 64 + (k + 1)) (idxX (k + 1)) (ry * 64 + (k + 1)) (rc * 64 + k)

@[expose] public def regIndices (r : Nat) : List Nat := List.range' (r * 64) 64

@[expose] public def xoroshiroSystem : ArxGf2System :=
  { nRows   := 768
    nCols   := 384
    rows    := Array.ofFn fun (idx : Fin 768) => xoroshiroWordRows (idx.val / 64) (idx.val % 64)
    carries := carryChain 4 0 1 ++ carryChain 6 5 0 true ++
               carryChain 8 2 3 ++ carryChain 10 9 2 true
    obs     := regIndices 7 ++ regIndices 11
    targets := regIndices 0 ++ regIndices 1 }

public def carry (x y : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

abbrev regL (lo hi : BitVec 64) : BitVec 64 := let t := lo ^^^ hi; rotl lo 49 ^^^ t ^^^ (t <<< 21)
abbrev regH (lo hi : BitVec 64) : BitVec 64 := rotl (lo ^^^ hi) 28
abbrev regS (lo hi : BitVec 64) : BitVec 64 := regL lo hi + regH lo hi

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


theorem carrySucc_eq_carry3 (x y : BitVec 64) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      majCarry (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x y false) := by
  simp only [BitVec.carry_succ, Bool.atLeastTwo, majCarry]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

theorem getLsbD_carry (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (carry x y).getLsbD i = BitVec.carry (i + 1) x y false := by
  simp only [carry, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
             BitVec.getLsbD_add hi, carrySucc_eq_carry3, majCarry]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

theorem getLsbD_rotl (x : BitVec 64) (k i : Nat) (hi : i < 64) (hk : k < 64 := by decide) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi, decide_true, Bool.true_and]
  by_cases hlt : i < k
  · rw [show (i + (64 - k)) % 64 = 64 - k + i by omega]; simp [hlt]
  · rw [show (i + (64 - k)) % 64 = i - k by omega]
    simp [hlt, show 64 ≤ 64 - k + i by omega]

abbrev Represents (B : BitVec 384) (f : Nat → BitVec 384) (x : BitVec 64) : Prop :=
  ∀ i < 64, gf2InnerProduct (f i) B = x.getLsbD i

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
  rcases b with _ | _ | _ | _ | _ | _ | b <;> try omega
  all_goals
    simp only [packBasis, reg, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)

theorem represents_reg (lo hi : BitVec 64) :
    ∀ r < 12, Represents (packBasis lo hi) (xoroshiroWordRows r) (reg lo hi r) := by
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
      gf2InnerProduct (xoroshiroSystem.rows[r * 64 + i]'(by omega)) (packBasis lo hi) by
    simp [ArxGf2System.evalRow, ArxGf2System.row, Array.getD, hsize, hlt]]
  simp only [xoroshiroSystem, Array.getElem_ofFn,
             show (r * 64 + i) / 64 = r by omega,
             show (r * 64 + i) % 64 = i by omega]
  exact represents_reg lo hi r hr i hi64

theorem carryChain_ok (lo hi : BitVec 64) (rc rx ry : Nat) (rotX : Bool)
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
  · simp only [CarryRel.holds]
    rw [hx 0 (by decide), evalRow_reg lo hi ry 0 (by decide) hry,
        evalRow_reg lo hi rc 0 (by decide) hrc, hcarry,
        getLsbD_carry x y 0 (by decide), carrySucc_eq_carry3, BitVec.carry_zero]
    simp [majCarry, y]
  · simp only [CarryRel.holds]
    rw [hx (k + 1) (by omega), evalRow_reg lo hi ry (k + 1) (by omega) hry,
        evalRow_reg lo hi rc (k + 1) (by omega) hrc, evalRow_reg lo hi rc k (by omega) hrc,
        hcarry, getLsbD_carry x y (k + 1) (by omega), getLsbD_carry x y k (by omega),
        carrySucc_eq_carry3]


theorem packTrace_twoRegs (lo hi : BitVec 64) (a b : Nat)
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

public theorem From2NextLongs_eq_reg (lo hi : BitVec 64) :
    From2NextLongs (lo, hi) = (reg lo hi 7, reg lo hi 11) := by
  simp only [From2NextLongs, reg, regS, regL, regH, BitVec.xor_comm hi lo]

@[expose] public def xoroshiroModel : prngToBitReconstructor xoroshiroSystem From2NextLongs where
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
    rw [From2NextLongs_eq_reg]
    exact (packTrace_twoRegs lo hi 7 11).symm
  target_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    have htargets : packTrace (xoroshiroSystem.evalRow (packBasis lo hi)) xoroshiroSystem.targets =
        (reg lo hi 1 ++ reg lo hi 0).cast (by simp [xoroshiroSystem, regIndices]) :=
      packTrace_twoRegs lo hi 0 1
    rw [htargets, BitVec.extractLsb'_cast, BitVec.extractLsb'_cast,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    rfl

public abbrev mkXoroshiroSolution (circ : Circuit)
    (h : circ.check xoroshiroSystem = true) :
    bitVecReconstructor From2NextLongs circ.guesses.length :=
  xoroshiroModel.mkReconstructor circ h


public abbrev Mask := BitVec 768

@[expose] public def guessesFromMask (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

public def synthCircuitFromMask (mask : BitVec 768) : Except String Circuit :=
  synthesizeCircuit xoroshiroSystem (guessesFromMask mask)


-- Civilian hypothesis: seed recovery in strictly fewer than 2^40 guesses.
public abbrev DecoderXoro :=
  perGuessCostClass SeedPair TwoOutputs

public abbrev UnrankerXoro := UnrankerClass TwoOutputs

public abbrev AstXoro : DecoderXoro := ast xoroshiroSystem xoroshiroModel

public abbrev PrunedXoro (UFast : UnrankerXoro) : DecoderXoro :=
  PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast

public abbrev VerifiedUnrankerXoro {k : Nat} (witness : SeedPair → BitVec k) (N : Nat) :=
  VerifiedUnranker From2NextLongs witness N

public abbrev ConcreteUFastXoro (maxGates : Nat) : UnrankerXoro :=
  ConcreteUFast TwoOutputs maxGates


open Cslib.Crypto.PRG
open scoped NNReal

lemma fintypeCard_u64 : Fintype.card u64 = 2 ^ 64 := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]

public theorem card_In2 : Fintype.card SeedPair = 2 ^ 128 := by
  simp only [SeedPair, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out3 : Fintype.card ThreeOutputs = 2 ^ 192 := by
  simp only [ThreeOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out4 : Fintype.card FourOutputs = 2 ^ 256 := by
  simp only [FourOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public abbrev next64TripleGen : Generator SeedPair ThreeOutputs := ⟨next64DoubleThenOne⟩
public abbrev next64QuadrupleGen : Generator SeedPair FourOutputs := ⟨next64DoubleThenTwo⟩
