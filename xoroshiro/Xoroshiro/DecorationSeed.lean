module

import Mathlib.Data.BitVec
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


import Xoroshiro.WorldToDecoration

/--
0. Shared invariants and helper functions
-/
abbrev trailingZeros (x : u64) : Nat :=
  x.ctz.toNat

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1


/--
1. Second-Order Differential Decoupling (Differential MitM)

Outside Literature: Aoki & Sasaki (CRYPTO 2009) and Sasaki & Aoki (EUROCRYPT 2009)
introduced splice-and-cut meet-in-the-middle (MitM) preimage attacks with indirect
partial matching for Davies–Meyer compression functions F(world) ⊕ world = D. Knellwolf &
Khovratovich (2012) reformulated MitM differentially: find two d-dimensional input
spaces U, V whose differences do not interact on an r-bit matching projection P,
allowing 2^(2d) candidates to be tested at the cost of 2^d evaluations.

Mechanism in decorationSeed: Fix odd (X, Z) and a 2^(2d) affine coset w₀ ⊕ U ⊕ V
inside the 59-bit valid space (U, V disjoint above bit 4). If a non-trivial
F₂-linear projection P : u64 → BitVec r (r ≥ d) has vanishing mixed second-order
difference Δ_u Δ_v P = 0 on decorationSeed, then

  P(f(w₀ ⊕ u ⊕ v)) = P(f(w₀ ⊕ u)) ⊕ P(f(w₀ ⊕ v)) ⊕ P(f(w₀))

rearranges directly into a MitM table lookup:

  P(f(w₀ ⊕ u)) = P(D) ⊕ P(f(w₀)) ⊕ P(f(w₀ ⊕ v))

Evaluating the LHS for all 2^d values of u and the RHS for all 2^d values of v
filters out all non-matching pairs deterministically. When P(f(w₀ ⊕ ·)) is
injective in u, at most one u matches each v, testing 2^(2d) seeds in O(2^d)
evaluations and cutting total exact search to O(2^(59 - d)) (strictly faster than
2^59 for d ≥ 2).

*Relaxation of differential_mitm*
Dual-Branch Stage-1 Second-Order Decoupling & Carry-Isolated `kGolden` Gray Code

Instead of demanding vanishing Δ_u Δ_v across the full `decorationSeed` map, we relax
to exact Z/(2^64) second-order decoupling on BOTH Stage-1 branches of `xSetSeed`
(`mix64Stage1 s` and `mix64Stage1 (s + kGolden)`) simultaneously.

Key mechanism:
- Whenever `s0` and `s0 + kGolden` are both zero on disjoint sub-bit-30 masks `u, v`,
  flipping any subset `m ⊆ u ||| v` introduces zero carries in `s0 + kGolden` and leaves
  `>>> 30` invariant in both branches.
- Because `a ^^^ (u ^^^ v) = (a ^^^ u) + (a ^^^ v) - a (mod 2^64)` for disjoint `u, v`,
  multiplying by `kMix1` preserves exact additive decoupling on BOTH `lo` and `hi`.
- Exploiting both the zero-runs (bits 5..9, 15..16, 20..21) and one-runs (bits 10..14,
  24..29) of `kGolden = 0x9e3779b97f4a7c15` yields up to 15 carry-isolated free bits
  (32,768-seed Gray-code blocks) where BOTH Stage-1 64-bit multiplies drop to single
  `± (kMix1 <<< i)` additions per step.
-/
def stage1Pair (worldSeed : u64) : u64 × u64 :=
  let s := worldSeed ^^^ kSilver
  (mix64Stage1 s, mix64Stage1 (s + kGolden))

theorem xsetseed_stage1_dual_decoupling (w₀ u v : u64)
    (hDisj : u &&& v = 0)
    (hUlo : u &&& 31 = 0) (hVlo : v &&& 31 = 0)
    (hUhi : u >>> 30 = 0) (hVhi : v >>> 30 = 0)
    (hS0 : (w₀ ^^^ kSilver) &&& (u ||| v) = 0)
    (hG0 : ((w₀ ^^^ kSilver) + kGolden) &&& (u ||| v) = 0) :
    let p00 := stage1Pair w₀
    let p10 := stage1Pair (w₀ ^^^ u)
    let p01 := stage1Pair (w₀ ^^^ v)
    let p11 := stage1Pair (w₀ ^^^ u ^^^ v)
    p11.1 = p10.1 + p01.1 - p00.1 ∧
    p11.2 = p10.2 + p01.2 - p00.2 := by
  sorry

/-- Single-bit Gray-code step corollary for the GPU inner loop: flipping any
carry-isolated bit `i < 30` updates BOTH Stage-1 branches by a single `± (kMix1 <<< i)`. -/
theorem xsetseed_stage1_dual_gray_step (world : u64) (i : Nat) (hi : i < 30)
    (hIso : (((world ^^^ kSilver) &&& ~~~(1#64 <<< i)) + kGolden).getLsbD i = false) :
    let s := world ^^^ kSilver
    let t := s + kGolden
    let p := stage1Pair world
    let p' := stage1Pair (world ^^^ (1#64 <<< i))
    p'.1 = (if (s ^^^ (s >>> 30)).getLsbD i then p.1 - (kMix1 <<< i) else p.1 + (kMix1 <<< i)) ∧
    p'.2 = (if (t ^^^ (t >>> 30)).getLsbD i then p.2 - (kMix1 <<< i) else p.2 + (kMix1 <<< i)) := by
  sorry

/-- Concrete witness on `kGolden = 0x9e3779b97f4a7c15`:
- Zero-run guards `{5, 15, 20}` (`0x00108020`) force carry-out 0 into `{6..9, 16, 21}`.
- One-run guards `{10, 24}` (`0x01000400`) force carry-out 1 into `{11..14, 25..29}`.
All 15 free bits (`0x3e217bc0`) are simultaneously carry-isolated in `s₀ + kGolden`. -/
def kGoldenGuardZeroMask : u64 := 0x00108020#64
def kGoldenGuardOneMask  : u64 := 0x01000400#64
def kGoldenFreeRunMask   : u64 := 0x3e217bc0#64

theorem kgolden_carry_isolated_runs (s₀ : u64)
    (hZeroGuards : s₀ &&& kGoldenGuardZeroMask = 0)
    (hOneGuards  : s₀ &&& kGoldenGuardOneMask = kGoldenGuardOneMask)
    (hFreeZero   : s₀ &&& kGoldenFreeRunMask = 0) :
    (s₀ + kGolden) &&& kGoldenFreeRunMask = 0 := by
  sorry


/--
2. Coset Stage-1 Affine Parameterization & Operator Strength Reduction

Outside Literature: Stafford (2011) derived the Mix13 64-bit bijective finalizer
(improving on Appleby's MurmurHash3 xorshift-multiply mixer) that Steele, Lea &
Flood (OOPSLA 2014) adopted as `mix64` in SplitMix64. In compiler optimization,
Allen, Cocke & Kennedy (1981) and Cooper, Simpson & Vick (ACM TOPLAS 2001)
formalized operator strength reduction (OSR), replacing iterated multiplications of
loop induction variables by additive recurrences once non-linear dependencies are
hoisted into loop-invariant region constants.

Mechanism in decorationSeed: In Stage 1 of `xSetSeed`, `mix64Stage1(s) =
(s ^^^ (s >>> 30)) * kMix1` folds bits `30..63` of `s = world ^^^ kSilver` into bits
`0..29`, blocking direct strength reduction over sequential seeds. Holding the upper
34 bits `H ∈ BitVec 34` as a region constant and reparameterizing the lower 30 bits
via `L' = L ^^^ (H &&& 0x3fffffff)` cancels `s ^^^ (s >>> 30)` identically into
`(H <<< 30) ||| L'`. Pinning the low 5 bits of `L'` to `cosetLow5` yields an exact
bijection `(H, q) ∈ BitVec 34 × BitVec 25` onto the entire 2^59 valid-LSB coset,
such that stepping `q ↦ q + dq` without 25-bit overflow advances `mix64Stage1(s)`
strictly affinely over Z/(2^64):

  mix64Stage1(s(H, q + dq)) = mix64Stage1(s(H, q)) + (dq <<< 5) * kMix1

This eliminates the Stage-1 64-bit multiplication on the `lo` branch across 100% of
candidates with zero guard-bit branching.
-/
def blockSeed (H : BitVec 34) (L' : BitVec 30) : u64 :=
  let hLow := H.zeroExtend 64 &&& 0x3fffffff#64
  (H.zeroExtend 64 <<< 30) ||| (L'.zeroExtend 64 ^^^ hLow)

def cosetLow5 (target chunkX chunkZ : u64) (H : BitVec 34) : BitVec 5 :=
  (((target ^^^ (16 * chunkX + 16 * chunkZ)) ^^^ kSilver) ^^^ H.zeroExtend 64).truncate 5

def cosetSeed (target chunkX chunkZ : u64) (H : BitVec 34) (q : BitVec 25) : u64 :=
  let L' : BitVec 30 :=
    (q.zeroExtend 30 <<< 5) ||| (cosetLow5 target chunkX chunkZ H).zeroExtend 30
  blockSeed H L' ^^^ kSilver

theorem coset_stage1_affine_cancellation (target chunkX chunkZ : u64) :
    (∀ world : u64,
      world &&& 31 = (target ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31 ↔
      ∃ H q, cosetSeed target chunkX chunkZ H q = world) ∧
    Function.Injective (fun p : BitVec 34 × BitVec 25 =>
      cosetSeed target chunkX chunkZ p.1 p.2) ∧
    (∀ (H : BitVec 34) (q dq : BitVec 25),
      q.toNat + dq.toNat < 2 ^ 25 →
      mix64Stage1 (cosetSeed target chunkX chunkZ H (q + dq) ^^^ kSilver) =
      mix64Stage1 (cosetSeed target chunkX chunkZ H q ^^^ kSilver) +
      (dq.zeroExtend 64 <<< 5) * kMix1) := by
  sorry


/-
# 2-adic theorem to reduce seed space
If I can represent chunk x-coordinate as 2^x and y-coordinate as 2^y,
there is min(x, y) bits of information that is leaked from the world seed
that we can directly access.

The expected information gained is (counting each bit revealed once each term):
x%2=0 + x%4=0 + x%8=0 + x%16=0 + ...
1/4   + 1/16  + 1/64  + 1/256  + ... = 1/3 bit

Reduction of roughly 20.63%, leaving 79.37% of 2^59 searchspace.

This property is best used strategicly to reduce search space, i.e. go to a chunk
that has both coords a multiple of 16 or 32.
-/

-- all binary numbers that ends with a zero is even
def isEven (bits : u64) : Prop :=
  trailingZeros bits >= 1

-- condition to use theorem: both chunk coordinates must be even
def bothChunksEven (chunkX chunkZ : u64) : Prop :=
  isEven chunkX ∧ isEven chunkZ

/--
**theorem 1: isolate the RNG**

prng.xSetSeed(worldSeed);
int64_t a = prng.nextLongJ() | 1LL;
int64_t b = prng.nextLongJ() | 1LL;
int64_t decorationSeed = (16 * chunkX * a + 16 * chunkZ * b) ^ worldSeed;

you can see that the rng values are a and b, which is forced to be an odd number.
Minecraft compute decorationSeed -> worldSeed, however, here we are trying to
do worldSeed -> decorationSeed. The must beautiful thing about this proof is
that *literally any rng here doesn't matter*, and instead we can derive the
bound reduction purely from how this decorationseed is transformed. so, study the
function above carefully.
-/

-- First, we want to gut the RNG. to do so, we can prove that every single
-- decoration seed can be represented by a tuple of a and b. The main reason
-- is that we want Lean to be aware of these functions and simplify them.
-- this is also why I don't use mathlib's Odd since Lean's proof assistant
-- cannot see the "inside" of what's happening.

-- This also reveals the internal state of the 2-adic number. See more below

-- remove x | 1LL;
theorem odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  rw [Nat.odd_iff]
  apply of_decide_eq_true
  rw [← Nat.testBit_zero, BitVec.toNat_or, Nat.testBit_or]
  simp

-- remove the state monad that represent prng.nextLongJ()
theorem remove_monad {σ : Type} (f : StateM σ u64) (s : σ) :
    ∃ x1 x2 : u64,
      (do let a := (← f) ||| 1; let b := (← f) ||| 1; return (a, b)).run' s
        = (x1 ||| 1, x2 ||| 1) :=
  ⟨(f s).1, (f (f s).2).1, rfl⟩

-- remove the decorationSeed wrapper
theorem remove_rng (world chunkX chunkZ : u64) :
    ∃ a b : u64, Odd a.toNat ∧ Odd b.toNat ∧
      decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world := by
  obtain ⟨x1, x2, h⟩ := remove_monad nextLongJ (xSetSeed world)
  exact ⟨x1 ||| 1, x2 ||| 1, odd_or_one x1, odd_or_one x2, by unfold decorationSeed; rw [h]⟩

-- Lean is dumb so we need to do this to make the downstream proofs visible
-- Every `u64` with at least `k` trailing zeros is divisible by `2 ^ k`
theorem u64_divisible_by_pow2_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ trailingZeros x) : 2 ^ k ∣ x.toNat := by
  rw [Nat.dvd_iff_mod_eq_zero]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit,
    Bool.and_eq_false_imp, decide_eq_true_eq]
  exact fun hi => BitVec.getLsbD_false_of_lt_ctz (by rw [trailingZeros] at hk; omega)

/--
**theorem 2: define 2-adic algebra for u64**

This section define 2-adic algebra with some of our custom rules
since roughly speaking that's the only algebra where we can deal
both integer arithmetic (+, -, *) and bitwise operations (^^^, &&&, |||)
as if they are one kind of operation (T-functions), where it shift
the information up.

One of the invariants that we care about is the
*1-Lipschitz (congruence-preservation) property*.

Basically, this property said that all numbers in the 2-adic system that go
through operations in decorationSeed will preserve its shared factor of 2^k.
Sound familiar... it's also the reason why if chunkX and chunkZ share 2^k,
then we can reduce the search space by 2^k.

Why then earlier we strip away the odd factor? this is because any 2-adic
number can be broken apart to two parts: the 2^k, and everything "before":

00001001010101010010101011000000000
0000100101010101001010101|000000000
100101010101001010101 with 1 in the middle, and 9 zeros
2-adic: 100101010101001010101 with 9 zeros

notice how we omitted the 1! the 1 acts as a barrier. thus, we can thus
define all 2-adic numbers as the odd multiplier and exponent.
-/

abbrev TwoAdic (x : u64) (k : Nat) : Prop :=
  k ≤ 59 ∧ 2 ^ k ∣ x.toNat

-- Stripping an odd factor from 16 * x * a
theorem strip_odd (x a : u64) {k : Nat}
    (hx : TwoAdic x k) (ha : Odd a.toNat) :
    (16 * x * a).setWidth (k + 5) = (16 * x).setWidth (k + 5) := by
  rcases hx with ⟨hk, q, hq⟩
  rcases ha with ⟨r, hr⟩

  -- Lift `a.toNat = 2 * r + 1` from `Nat` into a `BitVec 64` equality
  -- Supply `a.toNat < 2 ^ 64` so `omega` knows `2 * r + 1` does not overflow
  have ha' : a = 2 * BitVec.ofNat 64 r + 1 := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    simp [BitVec.toNat_add, BitVec.toNat_mul]
    omega

  -- Prove `32 * x` vanishes on the low `k + 5` bits because `2 ^ k ∣ x.toNat`
  have h32 : (32 * x).setWidth (k + 5) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_mul, hq,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k + 5 ≤ 64))]
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨q, by rw [Nat.pow_add]; ring⟩

  -- Ensure target width `k + 5` does not exceed 64 bits
  -- so `setWidth` distributes over `+` and `*`
  have hle : k + 5 ≤ 64 := by omega
  rw [ha', show 16 * x * (2 * BitVec.ofNat 64 r + 1) =
      32 * x * BitVec.ofNat 64 r + 16 * x by ring,
    BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle, h32]
  simp

theorem two_adic_truncate (chunkX chunkZ a b : u64) {k : Nat}
    (hx : TwoAdic chunkX k) (hz : TwoAdic chunkZ k)
    (ha : Odd a.toNat) (hb : Odd b.toNat) :
    (16 * chunkX * a + 16 * chunkZ * b).setWidth (k + 5) =
      (16 * chunkX + 16 * chunkZ).setWidth (k + 5) := by

  -- Extract `k ≤ 59` from `hx.1` to prove `k + 5 ≤ 64` for `BitVec.setWidth_add`
  have hle : k + 5 ≤ 64 := by have := hx.1; omega
  rw [BitVec.setWidth_add _ _ hle, BitVec.setWidth_add _ _ hle,
    strip_odd chunkX a hx ha, strip_odd chunkZ b hz hb]

/--
**theorem 3: recover the truncated bits**
Whenever chunkX and chunkZ are both divisible by 2^k, you can directly recover
k bits of world (bits 5 through k + 4) from the public decorationSeed (D) and
mask = 16 * chunkX + 16 * chunkZ.

The theory behind it is... once again 2-adic analysis and T-functions.
-/
theorem lipschitz_bit_recovery (world chunkX chunkZ : u64) {k : Nat}
    (hx : TwoAdic chunkX k) (hz : TwoAdic chunkZ k) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ mask) >>> 5).toNat % 2 ^ k := by

  let D := decorationSeed world chunkX chunkZ
  let mask := 16 * chunkX + 16 * chunkZ

  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ

  have htruncate := two_adic_truncate chunkX chunkZ a b hx hz ha hb

  -- Linearize `decorationSeed` on the low `k + 5` bits
  have hlinearize :
    D.setWidth (k + 5) = mask.setWidth (k + 5) ^^^ world.setWidth (k + 5) := by
    simp only [D, mask, hD, BitVec.setWidth_xor, htruncate]

  -- Cancel `16 * chunkX + 16 * chunkZ` via XOR self-inverse on the low `k + 5` bits
  have hlow :
    (D ^^^ mask).setWidth (k + 5) = world.setWidth (k + 5) := by
    rw [BitVec.setWidth_xor, hlinearize, BitVec.xor_comm _ (world.setWidth _),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

  -- Drop the bottom 5 bits via `>>> 5` to recover `(world >>> 5).toNat % 2 ^ k`
  have hdiv := congrArg (fun v => v.toNat / 2 ^ 5) hlow

  simpa only [D, mask, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm


/--
**theorem 4: final theorem**
the two helper functions help it a bit more obvious what's happening
-/
-- oh god please Lean could just just be intelligent and...
theorem twoAdic_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ min (trailingZeros x) 59) : TwoAdic x k :=
  ⟨by omega, u64_divisible_by_pow2_of_ctz (by omega)⟩

-- How many bits can we reduce? the formula is written:
-- If chunkX and chunkZ share a factor of 2^k, then we can reduce
-- the search space by 2^k. As an example, if the two coordinates are even, then we
-- can reduce the search space by a factor of 2, bringing it down to 2^58.
-- However, if only one of them are even, it doesn't count.
def reducedBits (chunkX chunkZ : u64) : Nat :=
  trailingZeros chunkX
  |> min (trailingZeros chunkZ)
  |> min 59

-- **the theorem**
-- *If `chunkX` is divisible by `2^x` and `chunkZ` is divisible by `2^y`*
-- *(with `min(x, y) ≥ 1`), then `D ^^^ (16 * chunkX + 16 * chunkZ)` leaks*
-- *`min(x, y) + 5` low bits of `world`; shifting right by 5 isolates those*
-- *`min(x, y)` coordinate-dependent bits (bits `5 .. 4 + min(x, y)`).*
abbrev Exact2AdicCoordinatePartition (chunkX chunkZ : u64) : Prop :=
  let k := reducedBits chunkX chunkZ
  let m := 2 ^ k
  m ≥ 2 ∧
    ∀ world : u64,
      let D := decorationSeed world chunkX chunkZ
      let offset := 16 * chunkX + 16 * chunkZ
      (world >>> 5).toNat % m = ((D ^^^ offset) >>> 5).toNat % m

-- **the proof**
theorem exact_2adic_coordinate_partition
    (chunkX chunkZ : u64)
    (hEvenX : isEven chunkX)
    (hEvenZ : isEven chunkZ) :
    Exact2AdicCoordinatePartition chunkX chunkZ := by
  unfold Exact2AdicCoordinatePartition
  set k := reducedBits chunkX chunkZ with hk
  dsimp only [isEven, reducedBits] at *
  constructor
  · have hkGeOne : 1 ≤ k := by omega
    have hPow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkGeOne
    simpa using hPow
  · intro world
    refine lipschitz_bit_recovery world chunkX chunkZ ?_ ?_
    · exact twoAdic_of_ctz (by omega)
    · exact twoAdic_of_ctz (by omega)

/--
4. xSetSeed → Xoroshiro128++ Split-Call Biclique (Single-Chunk Structural Shortcut)

Outside Literature: Bogdanov, Khovratovich & Rechberger (ASIACRYPT 2011) introduced
independent bicliques and matching with precomputations to accelerate full-space
preimage search on Davies–Meyer functions with success probability 1. Blackman &
Vigna (2018 / ACM TOMS 2021) showed that Xoroshiro128++'s state update is a pure
128 × 128 F₂-linear engine X₁₂₈ with nonlinearity isolated to the ++ scrambler,
while Steele, Lea & Flood (OOPSLA 2014) defined SplitMix64 (mix64) as a 64-bit
bijection.

Mechanism in decorationSeed: xSetSeed embeds the 64-bit seed onto a 1-dimensional
curve C = {(mix64(s), mix64(s + kGolden))} ⊂ u64², and Xoroshiro128++ evaluates
four linearly related states (S, L S, L² S, L³ S) to form a (Calls 1–2) and b
(Calls 3–4). If there exist disjoint d-dimensional subspaces U, V (with V
supported strictly above bit 3 + k) such that modulo 2^k (k ≥ d + 1), a decouples
from v while b decouples from u, then for every odd (X, Z) simultaneously, the
outer equation splits modulo 2^(4+k):

  (D ⊕ (w₀ ⊕ u)) - 16 X · a(w₀ ⊕ u) ≡ 16 Z · b(w₀ ⊕ v) (mod 2^(4+k))

Because Z is odd (invertible mod 2^k), injectivity of b(w₀ ⊕ v) mod 2^k guarantees
at most one matching v per u, cutting exact all-solutions search to O(2^(59 - d))
with zero coordinate dependence.

*Relaxation of xsetseed_xoroshiro_split_biclique*
Call-2/4 Approximate 32-Bit Projection & Asymmetric Call-2 Early-Exit Filter

Instead of demanding a global `u/v` split across `xSetSeed` for all odd `(X, Z)`, we
exploit two exact splits inside `Xoroshiro128++`:
1. Bits `4..35` of `target ^^^ worldSeed` depend exclusively on Calls 2 and 4 (`st1`,
   `st3`), dropping Calls 1 and 3 from the inner loop. Dropping carries across bit 15 of
   `lo + hi` and bit 32 of `rotl(lo + hi, 17) + lo` confines each odd-forced scrambler
   error to `{0, 2} (mod 2^32)`, turning the 32-bit filter into a 4-constant comparison
   against `{0, 2X, 2Z, 2X + 2Z}`.
2. Whenever `trailingZeros chunkZ > 0`, Call 4 (`b32`) drops out completely modulo
   `2^(min 32 (trailingZeros chunkZ))`, letting Call 2 (`approxHi32Odd st1`) filter to 2 residues
   before advancing to `st2` and `st3`.
-/
def scramblerHi32 (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  ((rotl (lo + hi) 17 + lo) >>> 32).truncate 32

def approxHi32Odd (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  let u := (lo >>> 15).truncate 32 + (hi >>> 15).truncate 32
  let v := (lo >>> 32).truncate 32
  (u + v) ||| 1

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

theorem approx_scrambler_bound (st : u64 × u64) :
    -- Dropping carries across bit 15 of (lo + hi) and bit 32 of rotl(lo + hi, 17) + lo perturbs by 0 or 2 (mod 2^32)
    let d := (scramblerHi32 st ||| 1) - approxHi32Odd st
    d = 0 ∨ d = 2 := by
  sorry

theorem xoroshiro_call24_approx_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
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
    let st1 := stepState (xSetSeed worldSeed)
    let X32 := chunkX.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 - X32 * approxHi32Odd st1
    let k := min 32 (trailingZeros chunkZ)
    (∀ i, i < k → res.getLsbD i = false) ∨
    (∀ i, i < k → res.getLsbD i = (2 * X32).getLsbD i) := by
  sorry
