module

import Xoroshiro.WorldToDecoration

def ctz64 (x : u64) : Nat :=
  (List.range 64).find? (fun i => x.getLsbD i) |>.getD 64

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

def stage1Pair (worldSeed : u64) : u64 × u64 :=
  let s := worldSeed ^^^ kSilver
  (mix64Stage1 s, mix64Stage1 (s + kGolden))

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

def blockSeed (H : BitVec 34) (L' : BitVec 30) : u64 :=
  let hLow := H.zeroExtend 64 &&& 0x3fffffff#64
  (H.zeroExtend 64 <<< 30) ||| (L'.zeroExtend 64 ^^^ hLow)

def cosetLow5 (target chunkX chunkZ : u64) (H : BitVec 34) : BitVec 5 :=
  (((target ^^^ (16 * chunkX + 16 * chunkZ)) ^^^ kSilver) ^^^ H.zeroExtend 64).truncate 5

def cosetSeed (target chunkX chunkZ : u64) (H : BitVec 34) (q : BitVec 25) : u64 :=
  let L' : BitVec 30 :=
    (q.zeroExtend 30 <<< 5) ||| (cosetLow5 target chunkX chunkZ H).zeroExtend 30
  blockSeed H L' ^^^ kSilver

def kGoldenGuardZeroMask : u64 := 0x00108020#64

def kGoldenGuardOneMask : u64 := 0x01000400#64

def kGoldenFreeRunMask : u64 := 0x3e217bc0#64


theorem xsetseed_stage1_dual_decoupling (w₀ u v : u64)
    (hDisj : u &&& v = 0)
    (hUlo : u &&& 31 = 0) (hVlo : v &&& 31 = 0)
    (hUhi : u >>> 30 = 0) (hVhi : v >>> 30 = 0)
    (hS0 : (w₀ ^^^ kSilver) &&& (u ||| v) = 0)
    (hG0 : ((w₀ ^^^ kSilver) + kGolden) &&& (u ||| v) = 0) :
    -- Exact Z/(2^64) second-order decoupling on BOTH Stage-1 branches simultaneously
    -- (disjoint sub-bit-30 masks introduce zero carries in s₀ + kGolden and keep >>> 30 invariant)
    let p00 := stage1Pair w₀
    let p10 := stage1Pair (w₀ ^^^ u)
    let p01 := stage1Pair (w₀ ^^^ v)
    let p11 := stage1Pair (w₀ ^^^ u ^^^ v)
    p11.1 = p10.1 + p01.1 - p00.1 ∧
    p11.2 = p10.2 + p01.2 - p00.2 := by
  sorry


theorem xsetseed_stage1_dual_gray_step (w : u64) (i : Nat) (hi : i < 30)
    (hIso : (((w ^^^ kSilver) &&& ~~~(1#64 <<< i)) + kGolden).getLsbD i = false) :
    -- Flipping any carry-isolated bit i < 30 updates BOTH Stage-1 branches by ± (kMix1 <<< i)
    let s := w ^^^ kSilver
    let t := s + kGolden
    let p := stage1Pair w
    let p' := stage1Pair (w ^^^ (1#64 <<< i))
    p'.1 = (if (s ^^^ (s >>> 30)).getLsbD i then p.1 - (kMix1 <<< i) else p.1 + (kMix1 <<< i)) ∧
    p'.2 = (if (t ^^^ (t >>> 30)).getLsbD i then p.2 - (kMix1 <<< i) else p.2 + (kMix1 <<< i)) := by
  sorry


theorem kgolden_carry_isolated_runs (s₀ : u64)
    (hZeroGuards : s₀ &&& kGoldenGuardZeroMask = 0)
    (hOneGuards : s₀ &&& kGoldenGuardOneMask = kGoldenGuardOneMask)
    (hFreeZero : s₀ &&& kGoldenFreeRunMask = 0) :
    -- Zero-run guards {5, 15, 20} and one-run guards {10, 24} isolate all 15 free bits (32,768-seed Gray blocks)
    (s₀ + kGolden) &&& kGoldenFreeRunMask = 0 := by
  sorry


theorem xoroshiro_call24_approx_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- Bits 4..35 depend only on Calls 2 and 4; carry-free scrambler bounds odd-forced error to {0, 2} (mod 2^32)
    let st1 := stepState (xSetSeed worldSeed)
    let st3 := stepState (stepState st1)
    let X32 := chunkX.truncate 32
    let Z32 := chunkZ.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 -
      (X32 * approxHi32Odd st1 + Z32 * approxHi32Odd st3)
    res = 0 ∨ res = 2 * X32 ∨ res = 2 * Z32 ∨ res = 2 * X32 + 2 * Z32 := by
  sorry


theorem xoroshiro_asymmetric_call2_approx_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- When ctz64 chunkZ > 0, Call 4 drops out mod 2^(min 32 (ctz64 chunkZ)), filtering to 2 residues via Call 2 alone
    let st1 := stepState (xSetSeed worldSeed)
    let X32 := chunkX.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 - X32 * approxHi32Odd st1
    let k := min 32 (ctz64 chunkZ)
    (∀ i, i < k → res.getLsbD i = false) ∨
    (∀ i, i < k → res.getLsbD i = (2 * X32).getLsbD i) := by
  sorry


theorem coset_stage1_affine_cancellation (target chunkX chunkZ : u64) :
    -- (H, q) ∈ BitVec 34 × BitVec 25 bijects onto the 2^59 valid-LSB coset
    (∀ w : u64,
      w &&& 31 = (target ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31 ↔
      ∃ H q, cosetSeed target chunkX chunkZ H q = w) ∧
    Function.Injective (fun p : BitVec 34 × BitVec 25 =>
      cosetSeed target chunkX chunkZ p.1 p.2) ∧
    -- Stepping q ↦ q + dq advances mix64Stage1(s) strictly affinely by +(dq <<< 5) * kMix1 (zero Stage-1 multiply)
    (∀ (H : BitVec 34) (q dq : BitVec 25),
      q.toNat + dq.toNat < 2 ^ 25 →
      mix64Stage1 (cosetSeed target chunkX chunkZ H (q + dq) ^^^ kSilver) =
      mix64Stage1 (cosetSeed target chunkX chunkZ H q ^^^ kSilver) +
      (dq.zeroExtend 64 <<< 5) * kMix1) := by
  sorry


theorem exact_2adic_coordinate_partition (chunkX chunkZ : u64)
    (hEven : min (ctz64 chunkX) (ctz64 chunkZ) ≥ 1) :
    -- For even coordinates, (w >>> 5) mod 2^k is uniquely determined in O(1), pruning (1 - 2^(-k)) of the 2^59 space
    let k := min (min (ctz64 chunkX) (ctz64 chunkZ)) 59
    let m := 2 ^ k
    m ≥ 2 ∧
    (∀ w : u64,
      let D := decorationSeed w chunkX chunkZ
      (w >>> 5).toNat % m =
        ((D ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5).toNat % m) := by
  sorry
