module

import Xoroshiro.WorldToDecoration

def ctz64 (x : u64) : Nat :=
  (List.range 64).find? (fun i => x.getLsbD i) |>.getD 64

def fixedLsbCount (chunkX chunkZ : u64) : Nat :=
  min 64 (5 + min (ctz64 chunkX) (ctz64 chunkZ))

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

def scramblerHi32 (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  ((rotl (lo + hi) 17 + lo) >>> 32).truncate 32

def approxHi32Odd (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  let u := (lo >>> 15).truncate 32 + (hi >>> 15).truncate 32
  let v := (lo >>> 32).truncate 32
  (u + v) ||| 1

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

def blockSeed (H : BitVec 34) (L' : BitVec 30) : u64 :=
  let hLow := H.zeroExtend 64 &&& 0x3fffffff#64
  (H.zeroExtend 64 <<< 30) ||| (L'.zeroExtend 64 ^^^ hLow)

def secondDerivBit (chunkX chunkZ w : u64) (i j k : Nat) : Bool :=
  let f := fun x => (decorationSeed x chunkX chunkZ).getLsbD k
  let ei := 1#64 <<< i
  let ej := 1#64 <<< j
  Bool.xor (Bool.xor (f w) (f (w ^^^ ei))) (Bool.xor (f (w ^^^ ej)) (f (w ^^^ ei ^^^ ej)))

def bitwiseSeparable (chunkX chunkZ : u64) (k : Nat) (maskI maskJ : u64) : Prop :=
  ∃ g1 g2 : u64 → Bool, ∀ w : u64,
    (decorationSeed w chunkX chunkZ).getLsbD k =
      Bool.xor (g1 (w &&& maskI)) (g2 (w &&& maskJ))


theorem fixed_lsb_sound (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- Every valid worldSeed agrees with target ^^^ (16 * chunkX + 16 * chunkZ) on all fixedLsbCount bits
    ∀ i, i < fixedLsbCount chunkX chunkZ →
      worldSeed.getLsbD i = (target ^^^ (16 * chunkX + 16 * chunkZ)).getLsbD i := by
  sorry


theorem fixed_lsb_sharp (chunkX chunkZ : u64)
    (hv : fixedLsbCount chunkX chunkZ < 64) (bit : Bool) :
    -- Treating a and b as unconstrained odd words, the next bit v = fixedLsbCount can take either value
    ∃ a b : u64, a.getLsbD 0 = true ∧ b.getLsbD 0 = true ∧
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD (fixedLsbCount chunkX chunkZ) = bit := by
  sorry


theorem low32_projection (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- Bits 4..35 of target ^^^ worldSeed depend exclusively on Calls 2 and 4
    let st1 := stepState (xSetSeed worldSeed)
    let st3 := stepState (stepState st1)
    let a32 := scramblerHi32 st1 ||| 1
    let b32 := scramblerHi32 st3 ||| 1
    chunkX.truncate 32 * a32 + chunkZ.truncate 32 * b32 =
      ((target ^^^ worldSeed) >>> 4).truncate 32 := by
  sorry


theorem approx_scrambler_bound (st : u64 × u64) :
    -- Dropping carries across bit 15 of (lo + hi) and bit 32 of rotl(lo + hi, 17) + lo perturbs by 0 or 2 (mod 2^32)
    let d := (scramblerHi32 st ||| 1) - approxHi32Odd st
    d = 0 ∨ d = 2 := by
  sorry


theorem asymmetric_call2_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- When ctz64 chunkZ > ctz64 chunkX, Call 2 alone filters candidates mod 2^(min 32 (ctz64 chunkZ))
    let st1 := stepState (xSetSeed worldSeed)
    let a32 := scramblerHi32 st1 ||| 1
    ∀ i, i < min 32 (ctz64 chunkZ) →
      (chunkX.truncate 32 * a32).getLsbD i =
        (((target ^^^ worldSeed) >>> 4).truncate 32).getLsbD i := by
  sorry


theorem no_golden_chaining (w1 w2 : u64)
    (h : (w2 ^^^ kSilver) = (w1 ^^^ kSilver) + kGolden) :
    -- Consecutive SplitMix states s and s + kGolden correspond to worldSeeds of opposite parity
    w1.getLsbD 0 ≠ w2.getLsbD 0 := by
  sorry


theorem mix64_stage1_affine (H : BitVec 34) (L' delta : BitVec 30)
    (hNoOverflow : L'.toNat + delta.toNat < 2 ^ 30) :
    -- For fixed upper 34 bits H, Stage 1 of mix64 (blockSeed H L') is strictly affine in L'
    mix64Stage1 (blockSeed H (L' + delta)) =
      mix64Stage1 (blockSeed H L') + delta.zeroExtend 64 * kMix1 := by
  sorry


theorem block_preserves_lsb (H : BitVec 34) (L' : BitVec 30) (i : Nat) (hi : i < 30) :
    -- For i < 30, fixing bit i of worldSeed fixes bit i of L' (stepping L' by 2^r enumerates block H cleanly)
    (blockSeed H L' ^^^ kSilver).getLsbD i =
      Bool.xor (Bool.xor (L'.getLsbD i) (H.getLsbD i)) (kSilver.getLsbD i) := by
  sorry


theorem separable_implies_zero_deriv (chunkX chunkZ maskI maskJ : u64) (k i j : Nat)
    (hi : maskI.getLsbD i = true) (hi' : maskJ.getLsbD i = false)
    (hj : maskJ.getLsbD j = true) (hj' : maskI.getLsbD j = false)
    (hSep : bitwiseSeparable chunkX chunkZ k maskI maskJ) :
    -- Any non-trivial bitwise MitM split forces secondDerivBit = false for every cross-pair (i, j)
    ∀ w : u64, secondDerivBit chunkX chunkZ w i j k = false := by
  sorry


theorem no_bitwise_mitm_1_1 :
    -- On (chunkX, chunkZ) = (1, 1), no output bit k (5 ≤ k < 64) has a vanishing 2nd-order derivative on free bits i < j
    ∀ k, 5 ≤ k → k < 64 →
    ∀ i j, 5 ≤ i → i < j → j < 64 →
      ∃ w : u64, secondDerivBit 1 1 w i j k = true := by
  sorry
