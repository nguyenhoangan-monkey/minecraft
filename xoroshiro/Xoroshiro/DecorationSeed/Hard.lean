module

import Xoroshiro.WorldToDecoration

def popcount (x : u64) : Nat :=
  (List.range 64).foldl (fun acc i => acc + if ((x >>> i) &&& 1) == 1 then 1 else 0) 0

def parity32 (x : BitVec 32) : Bool :=
  (List.range 32).foldl (fun acc i => Bool.xor acc (x.getLsbD i)) false

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

def stage2Input (x : u64) : u64 :=
  let x1 := mix64Stage1 x
  x1 ^^^ (x1 >>> 27)

def mix64Stage2 (x1 : u64) : u64 :=
  let x2 := (x1 ^^^ (x1 >>> 27)) * kMix2
  x2 ^^^ (x2 >>> 31)

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

def exactHi32Odd (st : u64 × u64) : BitVec 32 :=
  (((rotl (st.1 + st.2) 17 + st.1) >>> 32).truncate 32) ||| 1

def stage2ToHi32 (x1_lo x1_hi : u64) : BitVec 32 :=
  exactHi32Odd (stepState (mix64Stage2 x1_lo, mix64Stage2 x1_hi))


/-!
## Refined Conjecture 4:
## Dual-Branch Majority-Sparse Stage-2 Step on a Linear Slice
- **Loopholes closed:** `∃ s₀, L s₀ = val` with `L` F₂-linear and independent of bits `0..4`
  guarantees the slice `S = { s | L s = val }` has size `≥ 2^(59 - t) ≥ 2^35` inside *every*
  5-bit valid coset. Exact `≥ 50%` density inside every coset is enforced via a coset-preserving
  injection `pair` from bad seeds to good seeds in `S`.
- **Not trivially true:** The known 4-guard baseline `Δ = (1 <<< 59) ||| (1 <<< 29)` gives
  `Δx1 = ± (0x19 <<< 59)` and satisfies `popcount ≤ 4` on only `25%` per branch (`6.25%` on
  both branches simultaneously) — 8× below the `50%` threshold.
- **Not provably false:** Unlike worst-case `∀ s ∈ S, popcount ≤ 4` (killed by rare long carry
  chains), any mirrored step `Δ = (c <<< 35) ||| (c <<< 5)` (`0 < c < 2^25`) preserves bits
  `0..4` and cancels cleanly in `s ^^^ (s >>> 30)` to yield `Δx0 = c <<< 35`. Whenever
  `c * kMix1 (mod 2^29)` hits a weight-1 value `± 2^a` or a 27-shift-canceling pair
  `± (2^a + 2^(a + 27))`, the `popcount ≤ 4` hit rate reaches `75%` per branch (`56.25% > 50%`
  simultaneously). Pinning the signs of `x0` and `kGolden` carries within `t ≤ 24` linear
  constraints puts the expected number of dual-branch solutions at `O(1)`.
-/

-- **Potential rainbow table???**
def goodStage2Step (Δ s : u64) : Bool :=
  popcount (stage2Input (s ^^^ Δ) ^^^ stage2Input s) ≤ 4 &&
  popcount (stage2Input ((s ^^^ Δ) + kGolden) ^^^ stage2Input (s + kGolden)) ≤ 4

def conjecture_dual_branch_sparse_stage2_step : Prop :=
  ∃ (t : Nat) (L : u64 → BitVec t) (val : BitVec t) (Δ : u64) (pair : u64 → u64),
    t ≤ 24 ∧
    Δ ≠ 0 ∧ Δ &&& 31 = 0 ∧
    (∀ x y, L (x ^^^ y) = L x ^^^ L y) ∧
    (∀ x, x &&& ~~~31 = 0 → L x = 0) ∧
    (∃ s₀ : u64, L s₀ = val) ∧
    -- ≥ 50% of the slice satisfies `goodStage2Step Δ` inside EVERY 5-bit valid coset
    (∀ s, L s = val → goodStage2Step Δ s = false →
      L (pair s) = val ∧
      (pair s) &&& 31 = s &&& 31 ∧
      goodStage2Step Δ (pair s) = true) ∧
    (∀ s₁ s₂, L s₁ = val → L s₂ = val →
      goodStage2Step Δ s₁ = false → goodStage2Step Δ s₂ = false →
      pair s₁ = pair s₂ → s₁ = s₂)


/-!
## Refined Conjecture 5:
## Trail-Enumeration Bit Puncturing Bias Across `mix64Stage2 + stepState + ++`
- **Loopholes closed:**
  1. Quantifies over *independent* `(x1_lo, x1_hi) : u64 × u64`, eliminating the `mix64Stage1⁻¹`
     single-branch inversion loophole.
  2. Fixes the surrogate to explicit zero-puncturing `stage2ToHi32 (x1_lo &&& mLo) (x1_hi &&& mHi)`
     erasing `≥ 12` bits (`popcount (~~~mLo) + popcount (~~~mHi) ≥ 12`), eliminating both the
     unrestricted-oracle `f32` loophole and the `2^(-k/2)` majority-vote baseline.
  3. Requires `Γ &&& ~~~1#32 ≠ 0`, excluding the trivially constant bit 0 from `||| 1`.
  4. Encodes `|cor| ≥ 2^(-8)` exactly without Mathlib via a `Fin 257 → Fin 255` injection
     (`257 * |Bad| ≤ 255 * |Good| ↔ |Good| / 2^128 ≥ 257 / 512 ↔ |cor| ≥ 2^(-8)`).
- **Not trivially true:** A random oracle under `k = 12` zero-puncturing achieves correlation
  `2^(-12)` (16× below `2^(-8)`). Even hand-crafted diagonal puncturing on `{9, 36, 63}` and
  `{8, 35, 62}` across both branches (exploiting the exact `Δy_lo = Δy_hi = 2^63` cancellation
  where `Δh = 0` and exact error lies in a 10-element set) yields only `~2^(-11)`.
- **Not obviously false:** `stage2ToHi32` spans only ~1.5 ARX rounds (`kMix2` + `>>> 31` +
  `stepState` + `++`). Puncturing the top 6 bits of both branches (`x1_lo[58..63]`, `x1_hi[58..63]`)
  hits the diagonal `Δy_lo = Δy_hi` on `2^(-6)` of all inputs (`64×` above random), keeping
  `z_lo[0..30]`/`z_hi[0..30]` untouched and canceling `Δh[0..5]` and `Δh[31]` deterministically.
  Whether a multi-bit linear mask `Γ` retains `≥ 2^(-2)` correlation conditioned on that `2^(-6)`
  diagonal slice (giving total `|cor| ≥ 2^(-8)`) cannot be resolved without MILP / GPU Walsh search.
-/

def puncturedAgree (sign : Bool) (Γ : BitVec 32) (mLo mHi : u64) (p : u64 × u64) : Bool :=
  let exact  := parity32 (Γ &&& stage2ToHi32 p.1 p.2)
  let approx := parity32 (Γ &&& stage2ToHi32 (p.1 &&& mLo) (p.2 &&& mHi))
  (exact == approx) == sign


def kSilverLiningDelta : u64 := (1#64 <<< 59) ||| (1#64 <<< 29)

/--
On every seed with `s[24..28] ≠ 0` (automatic on `kGoldenGuardOneMask` blocks) and
`s[57..58] ≠ 0` (75% of all `H` blocks), pairing `w` with `w ^^^ kSilverLiningDelta`:
1. Preserves bits `0..4` of `w` (stays inside the valid 59-bit coset).
2. Changes BOTH `mix64Stage1` branches by only `± (kMix1 <<< 59)` (zero Stage-1 multiplies).
3. Keeps bits `0..31` of `stage2Input` 100% invariant on BOTH `lo` and `hi`, collapsing
   each 64-bit `kMix2` multiplication to a single 32-bit multiply (`IMAD`) on the paired seed.
-/
theorem dual_branch_stage2_low32_invariance (w : u64)
    (h29 : ((w ^^^ kSilver) &&& 0x1f000000#64) ≠ 0)
    (h59 : ((w ^^^ kSilver) &&& 0x0600000000000000#64) ≠ 0) :
    let s    := w ^^^ kSilver
    let s'   := (w ^^^ kSilverLiningDelta) ^^^ kSilver
    let yLo  := stage2Input s
    let yLo' := stage2Input s'
    let yHi  := stage2Input (s + kGolden)
    let yHi' := stage2Input (s' + kGolden)
    yLo'.truncate 32 = yLo.truncate 32 ∧
    yHi'.truncate 32 = yHi.truncate 32 ∧
    (yLo' * kMix2) = (yLo * kMix2) +
      ((((yLo' >>> 32).truncate 32 - (yLo >>> 32).truncate 32) * BitVec.ofNat 32 kMix2).zeroExtend 64 <<< 32) ∧
    (yHi' * kMix2) = (yHi * kMix2) +
      ((((yHi' >>> 32).truncate 32 - (yHi >>> 32).truncate 32) * BitVec.ofNat 32 kMix2).zeroExtend 64 <<< 32) := by
  sorry
