module

public import Mathlib.Data.FinEnum

public import Minecraft.Computability.Unranker
public import Minecraft.Reference
import Mathlib.Tactic.Lemma
import Minecraft.Xoroshiro.CircuitSynth

variable {nRows nCols : Nat}

public abbrev SeedPair  := u64 × u64
public abbrev TwoOutputs := u64 × u64

/-- Two outputs are read as `first ++ second`: the second output supplies the low 64 bits. -/
public instance : RawBits TwoOutputs 128 := ⟨fun out => out.1 ++ out.2⟩
public abbrev ThreeOutputs := u64 × u64 × u64
public abbrev FourOutputs := u64 × u64 × u64 × u64

-- A 2-input to 2-output map is bijective, so every output pair has an input.
-- A third output guessed with no knowledge of the RNG is right with probability 1/2^64.
-- An efficient 2^40 search is right with probability 1/2^40, which does not separate
-- 2^39 from 2^40 - 1. A fourth output resolves that to one case, probability 1/2^64.


@[expose] public def next64DoubleThenOne (s : SeedPair) : ThreeOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    return (out1, out2, out3)
  ).run' s

@[expose] public def next64DoubleThenTwo (s : SeedPair) : FourOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    let out4 ← next64
    return (out1, out2, out3, out4)
  ).run' s

public abbrev firstTwoOfThree (o : ThreeOutputs) : TwoOutputs := (o.1, o.2.1)
public abbrev firstTwoOfFour (o : FourOutputs) : TwoOutputs := (o.1, o.2.1)


public inductive Reg
  | lo | hi | L | H | c0 | s1 | c1 | o1 | c2 | s2 | c3 | o2

@[expose] public def Reg.idx : Reg → Nat
  | .lo => 0 | .hi => 1 | .L => 2 | .H => 3 | .c0 => 4 | .s1 => 5
  | .c1 => 6 | .o1 => 7 | .c2 => 8 | .s2 => 9 | .c3 => 10 | .o2 => 11

public def Reg.ofIdx : Nat → Reg
  | 0 => .lo | 1 => .hi | 2 => .L | 3 => .H | 4 => .c0 | 5 => .s1
  | 6 => .c1 | 7 => .o1 | 8 => .c2 | 9 => .s2 | 10 => .c3 | _ => .o2

lemma Reg.ofIdx_idx (r : Reg) : Reg.ofIdx r.idx = r := by cases r <;> rfl

public theorem Reg.idx_lt (r : Reg) : r.idx < 12 := by cases r <;> decide

@[expose] public def Reg.wire (r : Reg) (i : Fin 64) : Fin 768 :=
  ⟨r.idx * 64 + i.val, by have := r.idx_lt; have := i.isLt; omega⟩

public def carry (x y : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

public def reg (lo hi : BitVec 64) (r : Reg) : BitVec 64 :=
  let t := lo ^^^ hi
  let L := rotl lo 49 ^^^ t ^^^ (t <<< 21)
  let H := rotl t 28
  match r with
  | .lo => lo | .hi => hi | .L => L | .H => H
  | .c0 => carry lo hi                  | .s1 => lo + hi
  | .c1 => carry (rotl (lo + hi) 17) lo | .o1 => rotl (lo + hi) 17 + lo
  | .c2 => carry L H                    | .s2 => L + H
  | .c3 => carry (rotl (L + H) 17) L    | .o2 => rotl (L + H) 17 + L

def basisReg : Fin 6 → Reg
  | 0 => .lo | 1 => .hi | 2 => .c0 | 3 => .c1 | 4 => .c2 | 5 => .c3

public def packBasis (lo hi : BitVec 64) : BitVec 384 :=
  reg lo hi .c3 ++ (reg lo hi .c2 ++ (reg lo hi .c1 ++ (reg lo hi .c0 ++
    (reg lo hi .hi ++ reg lo hi .lo))))

def basisRow (b i : Nat) : BitVec 384 := 1#384 <<< (b * 64 + i)
def xorRow (f g : Nat → BitVec 384) (i : Nat) : BitVec 384 := f i ^^^ g i
def rotlRow (f : Nat → BitVec 384) (k i : Nat) : BitVec 384 := f ((i + (64 - k)) % 64)
def shlRow (f : Nat → BitVec 384) (k i : Nat) : BitVec 384 := if k ≤ i then f (i - k) else 0#384
def addRow (fx fy fc : Nat → BitVec 384) (i : Nat) : BitVec 384 :=
  fx i ^^^ fy i ^^^ (if i == 0 then 0#384 else fc (i - 1))

public def xoroshiroWordRows (r : Reg) : Nat → BitVec 384 :=
  let lo := basisRow 0
  let hi := basisRow 1
  let c0 := basisRow 2
  let c1 := basisRow 3
  let c2 := basisRow 4
  let c3 := basisRow 5
  let t := xorRow lo hi
  let L := xorRow (xorRow (rotlRow lo 49) t) (shlRow t 21)
  let H := rotlRow t 28
  let s1 := addRow lo hi c0
  let s2 := addRow L H c2
  match r with
  | .lo => lo | .hi => hi | .L => L | .H => H
  | .c0 => c0 | .s1 => s1 | .c1 => c1 | .o1 => addRow (rotlRow s1 17) lo c1
  | .c2 => c2 | .s2 => s2 | .c3 => c3 | .o2 => addRow (rotlRow s2 17) L c3

@[expose] public def carryChain (rc rx ry : Reg) (rotX : Bool := false) : List (CarryRel 768) :=
  let idxX (i : Fin 64) : Fin 768 :=
    rx.wire ⟨cond rotX ((i.val + 47) % 64) i.val, by have := i.isLt; cases rotX <;> simp [cond]; omega⟩
  .carry2 (rc.wire 0) (idxX 0) (ry.wire 0) ::
    (List.finRange 63).map fun k =>
      let k1 : Fin 64 := ⟨k.val + 1, by omega⟩
      let k0 : Fin 64 := ⟨k.val, by omega⟩
      .carry3 (rc.wire k1) (idxX k1) (ry.wire k1) (rc.wire k0)

@[expose] public def regIndices (r : Reg) : List (Fin 768) :=
  (List.finRange 64).map r.wire

theorem length_regIndices (r : Reg) : (regIndices r).length = 64 := by
  rw [regIndices, List.length_map, List.length_finRange]

@[expose] public def xoroshiroSystem : ArxGf2System 768 384 where
  rows    := Vector.ofFn fun (idx : Fin 768) =>
    xoroshiroWordRows (Reg.ofIdx (idx.val / 64)) (idx.val % 64)
  carries := carryChain .c0 .lo .hi ++ carryChain .c1 .s1 .lo true ++
             carryChain .c2 .L .H ++ carryChain .c3 .s2 .L true
  obs     := regIndices .o1 ++ regIndices .o2
  targets := regIndices .lo ++ regIndices .hi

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

theorem getLsbD_carry_zero (x y : BitVec 64) :
    (carry x y).getLsbD 0 = (x.getLsbD 0 && y.getLsbD 0) := by
  rw [getLsbD_carry x y 0 (by decide), carrySucc_eq_carry3, BitVec.carry_zero]
  simp [majCarry]

theorem getLsbD_carry_succ (x y : BitVec 64) (k : Nat) (hk : k + 1 < 64) :
    (carry x y).getLsbD (k + 1) =
      majCarry (x.getLsbD (k + 1)) (y.getLsbD (k + 1)) ((carry x y).getLsbD k) := by
  rw [getLsbD_carry x y (k + 1) hk, getLsbD_carry x y k (by omega), carrySucc_eq_carry3]

theorem getLsbD_rotl (x : BitVec 64) (k i : Nat) (hi : i < 64) (hk : k < 64 := by decide) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  have hrot : rotl x k = x.rotateLeft k := by
    rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hk]; rfl
  rw [hrot, BitVec.getLsbD_rotateLeft_of_le hk]
  by_cases hlt : i < k
  · simp [hlt, show (i + (64 - k)) % 64 = 64 - k + i by omega]
  · simp [hlt, hi, show (i + (64 - k)) % 64 = i - k by omega]

def Represents (B : BitVec 384) (f : Nat → BitVec 384) (x : BitVec 64) : Prop :=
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
  · rw [hf (i - k) (by omega)]
    simp [show ¬ i < k by omega]
  · rw [gf2Dot_zero]
    simp [show i < k by omega]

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

theorem represents_basis (lo hi : BitVec 64) (b : Fin 6) :
    Represents (packBasis lo hi) (basisRow b) (reg lo hi (basisReg b)) := by
  intro j hj
  rw [basisRow]
  change gf2InnerProduct (BitVec.twoPow 384 (b.val * 64 + j)) _ = _
  rw [gf2Dot_unit _ ⟨b.val * 64 + j, by omega⟩]
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [packBasis, basisReg, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)

public theorem evalRow_reg (lo hi : BitVec 64) (r : Reg) (i : Fin 64) :
    xoroshiroSystem.evalRow (packBasis lo hi) (r.wire i) = (reg lo hi r).getLsbD i.val := by
  have hrep : Represents (packBasis lo hi) (xoroshiroWordRows r) (reg lo hi r) := by
    have hlo := represents_basis lo hi 0
    have hhi := represents_basis lo hi 1
    have ht  := hlo.xor hhi
    have hL  := ((hlo.rotl 49).xor ht).xor (ht.shl 21)
    have hH  := ht.rotl 28
    have hs1 := hlo.add hhi (represents_basis lo hi 2)
    have hs2 := hL.add hH (represents_basis lo hi 4)
    cases r with
    | lo => exact hlo
    | hi => exact hhi
    | L  => exact hL
    | H  => exact hH
    | c0 => exact represents_basis lo hi 2
    | s1 => exact hs1
    | c1 => exact represents_basis lo hi 3
    | o1 => exact (hs1.rotl 17).add hlo (represents_basis lo hi 3)
    | c2 => exact represents_basis lo hi 4
    | s2 => exact hs2
    | c3 => exact represents_basis lo hi 5
    | o2 => exact (hs2.rotl 17).add hL (represents_basis lo hi 5)
  have hdiv : (r.wire i).val / 64 = r.idx := by have := i.isLt; simp [Reg.wire]; omega
  have hmod : (r.wire i).val % 64 = i.val := by have := i.isLt; simp [Reg.wire];
  have hrow : xoroshiroSystem.row (r.wire i) = xoroshiroWordRows r i.val := by
    change (Vector.ofFn fun (idx : Fin 768) =>
      xoroshiroWordRows (Reg.ofIdx (idx.val / 64)) (idx.val % 64))[(r.wire i).val]'((r.wire i).isLt) = _
    rw [Vector.getElem_ofFn]
    dsimp only
    rw [hdiv, hmod, Reg.ofIdx_idx]
  rw [ArxGf2System.evalRow, hrow]
  exact hrep i.val i.isLt


theorem carryChain_ok (lo hi : BitVec 64) (rc rx ry : Reg) (rotX : Bool)
    (hcarry : reg lo hi rc =
      carry (cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)) (reg lo hi ry))
    {rel : CarryRel 768} (hrel : rel ∈ carryChain rc rx ry rotX) :
    rel.holds (xoroshiroSystem.evalRow (packBasis lo hi)) := by
  let x := cond rotX (rotl (reg lo hi rx) 17) (reg lo hi rx)
  let y := reg lo hi ry
  have hx (i : Fin 64) :
      xoroshiroSystem.evalRow (packBasis lo hi)
        (rx.wire ⟨cond rotX ((i.val + 47) % 64) i.val,
          by have := i.isLt; cases rotX <;> simp [cond]; omega⟩) =
        x.getLsbD i.val := by
    cases rotX
    · exact evalRow_reg lo hi rx i
    · exact (evalRow_reg lo hi rx _).trans (getLsbD_rotl _ 17 i.val i.isLt).symm
  have hy (i : Fin 64) :
      xoroshiroSystem.evalRow (packBasis lo hi) (ry.wire i) = y.getLsbD i.val :=
    evalRow_reg lo hi ry i
  have hc (i : Fin 64) :
      xoroshiroSystem.evalRow (packBasis lo hi) (rc.wire i) = (carry x y).getLsbD i.val := by
    rw [evalRow_reg lo hi rc i, hcarry]
  simp only [carryChain, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hrel
  rcases hrel with rfl | ⟨k, rfl⟩
  · dsimp only [CarryRel.holds]
    rw [hc 0, hx 0, hy 0]
    exact getLsbD_carry_zero x y
  · dsimp only [CarryRel.holds]
    rw [hc ⟨k.val + 1, by omega⟩, hc ⟨k.val, by omega⟩,
      hx ⟨k.val + 1, by omega⟩, hy ⟨k.val + 1, by omega⟩]
    exact getLsbD_carry_succ x y k.val (by omega)

public theorem length_xoroshiro_obs : xoroshiroSystem.obs.length = 128 := by
  change (regIndices .o1 ++ regIndices .o2).length = 128
  simp [length_regIndices]

public theorem length_xoroshiro_targets : xoroshiroSystem.targets.length = 128 := by
  change (regIndices .lo ++ regIndices .hi).length = 128
  simp [length_regIndices]

theorem packTrace_twoRegs (lo hi : BitVec 64) (a b : Reg) :
    packTrace (xoroshiroSystem.evalRow (packBasis lo hi)) (regIndices a ++ regIndices b) =
      (reg lo hi b ++ reg lo hi a).cast
        (by rw [List.length_append, length_regIndices, length_regIndices]) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj128 : j < 128 := by
    rw [List.length_append, length_regIndices, length_regIndices] at hj
    exact hj
  rw [getLsbD_packTrace _ _ j hj, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : j < 64
  · simp only [hlt, ite_true]
    rw [show (regIndices a ++ regIndices b)[j] = a.wire ⟨j, hlt⟩ by
      simp [regIndices, List.getElem_append_left, hlt]]
    exact evalRow_reg lo hi a ⟨j, hlt⟩
  · simp only [hlt, ite_false]
    rw [show (regIndices a ++ regIndices b)[j] = b.wire ⟨j - 64, by omega⟩ by
      simp [regIndices, List.getElem_append_right, show 64 ≤ j by omega]]
    exact evalRow_reg lo hi b ⟨j - 64, by omega⟩

public theorem From2NextLongs_eq_reg (lo hi : BitVec 64) :
    From2NextLongs (lo, hi) = (reg lo hi .o1, reg lo hi .o2) := by
  simp only [From2NextLongs, reg, BitVec.xor_comm hi lo]

@[expose] public def xoroshiroModel : prngToBitReconstructor xoroshiroSystem From2NextLongs where
  basisOf    := fun (lo, hi) => packBasis lo hi
  extractObs := fun y =>
    BitVec.cast (Eq.symm length_xoroshiro_obs) (y.2 ++ y.1)
  packTarget := fun v => (BitVec.extractLsb' 0 64 v, BitVec.extractLsb' 64 64 v)
  carries_ok := by
    intro ⟨lo, hi⟩ rel hrel
    change rel ∈ carryChain .c0 .lo .hi ++ carryChain .c1 .s1 .lo true ++
      carryChain .c2 .L .H ++ carryChain .c3 .s2 .L true at hrel
    rw [List.mem_append, List.mem_append, List.mem_append] at hrel
    rcases hrel with ((h | h) | h) | h
    · exact carryChain_ok lo hi .c0 .lo .hi false rfl h
    · exact carryChain_ok lo hi .c1 .s1 .lo true rfl h
    · exact carryChain_ok lo hi .c2 .L .H false rfl h
    · exact carryChain_ok lo hi .c3 .s2 .L true rfl h
  obs_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    rw [From2NextLongs_eq_reg]
    exact (packTrace_twoRegs lo hi .o1 .o2).symm
  target_ok := by
    intro ⟨lo, hi⟩
    dsimp only
    have htargets : packTrace (xoroshiroSystem.evalRow (packBasis lo hi)) xoroshiroSystem.targets =
        (reg lo hi .hi ++ reg lo hi .lo).cast (Eq.symm length_xoroshiro_targets) :=
      packTrace_twoRegs lo hi .lo .hi
    rw [htargets, BitVec.extractLsb'_cast, BitVec.extractLsb'_cast,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    rfl


public abbrev makeXoroSolution (circ : Circuit 768)
    (h : circ.check xoroshiroSystem = true) :
    GuessInversion From2NextLongs (BitVec circ.guesses.length) :=
  xoroshiroModel.make circ h


@[expose] public def guessesFromMask (mask : BitVec 768) : List (Fin 768) :=
  (List.finRange 768).filter fun r =>
    let reg := r.val / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r.val % 64)

-- shorten a lot of names
public def synthCircuitFromMask (mask : BitVec 768) : Except String (Circuit 768) :=
  synthesizeCircuit xoroshiroSystem (guessesFromMask mask)

public abbrev DecoderXoro :=
  perGuessCostClass SeedPair TwoOutputs

public abbrev UnrankerXoro :=
  UnrankerClass TwoOutputs

public abbrev AstXoro : DecoderXoro :=
  ast xoroshiroSystem xoroshiroModel

public abbrev PrunedXoro (UFast : UnrankerXoro) : DecoderXoro :=
  PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast

public abbrev VerifiedUnrankerXoro {k : Nat} (witness : SeedPair → BitVec k) (N : Nat) :=
  VerifiedUnranker From2NextLongs witness N

public abbrev ConcreteUFastXoro (maxGates : Nat) : UnrankerXoro :=
  ConcreteUFast TwoOutputs maxGates


lemma fintypeCard_u64 : Fintype.card u64 = 2 ^ 64 := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]

public theorem card_In2 : Fintype.card SeedPair = 2 ^ 128 := by
  simp only [SeedPair, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out3 : Fintype.card ThreeOutputs = 2 ^ 192 := by
  simp only [ThreeOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out4 : Fintype.card FourOutputs = 2 ^ 256 := by
  simp only [FourOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

open Cslib.Crypto.PRG
public abbrev next64TripleGen : Generator SeedPair ThreeOutputs :=
  ⟨next64DoubleThenOne⟩

public abbrev next64QuadrupleGen : Generator SeedPair FourOutputs :=
  ⟨next64DoubleThenTwo⟩
