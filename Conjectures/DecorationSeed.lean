module

import Mathlib.Data.BitVec
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public import Minecraft.Reference

/--
0. Shared invariants and helper functions
-/
def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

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

def fixedLsbCount (chunkX chunkZ : u64) : Nat :=
  min 64 (5 + min (chunkX.ctz.toNat) (chunkZ.ctz.toNat))

def blockSeed (H : BitVec 34) (L' : BitVec 30) : u64 :=
  let hLow := H.zeroExtend 64 &&& 0x3fffffff#64
  (H.zeroExtend 64 <<< 30) ||| (L'.zeroExtend 64 ^^^ hLow)


theorem fixed_lsb_sound (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- Every valid worldSeed agrees with target ^^^ (16 * chunkX + 16 * chunkZ) on all fixedLsbCount bits
    ∀ i, i < fixedLsbCount chunkX chunkZ →
      worldSeed.getLsbD i = (target ^^^ (16 * chunkX + 16 * chunkZ)).getLsbD i := by
  sorry

theorem block_preserves_lsb (H : BitVec 34) (L' : BitVec 30) (i : Nat) (hi : i < 30) :
    -- For i < 30, fixing bit i of worldSeed fixes bit i of L' (stepping L' by 2^r enumerates block H cleanly)
    (blockSeed H L' ^^^ kSilver).getLsbD i =
      Bool.xor (Bool.xor (L'.getLsbD i) (H.getLsbD i)) (kSilver.getLsbD i) := by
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

theorem mix64_stage1_affine (H : BitVec 34) (L' delta : BitVec 30)
    (hNoOverflow : L'.toNat + delta.toNat < 2 ^ 30) :
    -- For fixed upper 34 bits H, Stage 1 of mix64 (blockSeed H L') is strictly affine in L'
    mix64Stage1 (blockSeed H (L' + delta)) =
      mix64Stage1 (blockSeed H L') + delta.zeroExtend 64 * kMix1 := by
  sorry


theorem asymmetric_call2_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    -- When ctz64 chunkZ > ctz64 chunkX, Call 2 alone filters candidates mod 2^(min 32 (ctz64 chunkZ))
    let st1 := stepState (xSetSeed worldSeed)
    let a32 := scramblerHi32 st1 ||| 1
    ∀ i, i < min 32 chunkZ.ctz.toNat →
      (chunkX.truncate 32 * a32).getLsbD i =
        (((target ^^^ worldSeed) >>> 4).truncate 32).getLsbD i := by
  sorry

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


/--
3. xSetSeed → From2NextLongs Split-Call Biclique (Single-Chunk Structural Shortcut)

Outside Literature: Bogdanov, Khovratovich & Rechberger (ASIACRYPT 2011) introduced
independent bicliques and matching with precomputations to accelerate full-space
preimage search on Davies–Meyer functions with success probability 1. Blackman &
Vigna (2018 / ACM TOMS 2021) showed that From2NextLongs's state update is a pure
128 × 128 F₂-linear engine X₁₂₈ with nonlinearity isolated to the ++ scrambler,
while Steele, Lea & Flood (OOPSLA 2014) defined SplitMix64 (mix64) as a 64-bit
bijection.

Mechanism in decorationSeed: xSetSeed embeds the 64-bit seed onto a 1-dimensional
curve C = {(mix64(s), mix64(s + kGolden))} ⊂ u64², and From2NextLongs evaluates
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
exploit two exact splits inside `From2NextLongs`:
1. Bits `4..35` of `target ^^^ worldSeed` depend exclusively on Calls 2 and 4 (`st1`,
   `st3`), dropping Calls 1 and 3 from the inner loop. Dropping carries across bit 15 of
   `lo + hi` and bit 32 of `rotl(lo + hi, 17) + lo` confines each odd-forced scrambler
   error to `{0, 2} (mod 2^32)`, turning the 32-bit filter into a 4-constant comparison
   against `{0, 2X, 2Z, 2X + 2Z}`.
2. Whenever `chunkZ.ctz.toNat > 0`, Call 4 (`b32`) drops out completely modulo
   `2^(min 32 chunkZ.ctz.toNat)`, letting Call 2 (`approxHi32Odd st1`) filter to 2 residues
   before advancing to `st2` and `st3`.
-/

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
    let k := min 32 chunkZ.ctz.toNat
    (∀ i, i < k → res.getLsbD i = false) ∨
    (∀ i, i < k → res.getLsbD i = (2 * X32).getLsbD i) := by
  sorry
