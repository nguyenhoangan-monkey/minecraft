module

public import Minecraft.Reference
-- `strip_odd`, `eq_zero_of_pow_dvd`, `pow_dvd_mod_pow`: odd multipliers keep bit `j` (phase 2)
import Minecraft.Decoration.SeedSpace
-- `Odd`, `Nat.odd_iff`: oddness of `kMix1`, `kMix2` (phases 2, 3)
import Mathlib.Algebra.Ring.Parity
-- `2 ^ j ∣ δ.toNat → 2 ^ j ∣ (δ * k).toNat` (phase 2)
import Mathlib.Algebra.GroupWithZero.Divisibility
-- `Nat.ModEq.mul_right`, `Nat.ModEq.add_right`: `AgreeBelow n x y` as
-- `x.toNat ≡ y.toNat [MOD 2 ^ n]`, so the T-function lemmas are one line each (phase 2)
import Mathlib.Data.Nat.ModEq
-- `CommRing (BitVec w)`: `ring` proves `x * k = y * k + (x - y) * k` (phase 2)
import Mathlib.Data.BitVec
-- `Nat.le_induction`: extend `AgreeBelow j` one bit at a time up to 64 (phase 5)
import Mathlib.Data.Nat.Init
-- `ring` on the `toNat` side, as in `strip_odd`
import Mathlib.Tactic.Ring.RingNF

/-!
# The 27-bit lag inside `mix64`

`mix64` is five bijections stacked on top of each other:

  mix64 = L₃₁ ∘ M_{k₂} ∘ L₂₇ ∘ M_{k₁} ∘ L₃₀

* `L_r x = x ^^^ (x >>> r)` (`xsr r`) is linear over 𝔽₂ and only moves information
  *down* (from high bits to low bits). For `r ∈ {27, 30, 31}` it has the short inverse
  `y ^^^ (y >>> r) ^^^ (y >>> 2r)` (`xsrInv r`), because `y >>> 3r = 0`.
* `M_k x = k * x` with `k` odd only moves information *up*: bit `j` of `k * x` depends
  on `x[0..j]`, and `x[j]` enters it linearly.

So once we change coordinates to `u := L₃₀ s` and peel the last layer off with
`L₃₁⁻¹`, the only downward flow left is the single shift by 27 in the middle. That
gives, for every `r ≤ 36`,

  core(u)[r] = g_r(u[0..r+26]) ⊕ u[r+27]                     (`core_getLsbD_eq`)

where `core u := (L₂₇ (u * k₁)) * k₂ = L₃₁⁻¹ (mix64 (L₃₀⁻¹ u))`. Everything in this file
is a consequence of that one triangular identity.

## Plan of attack

The proofs are all `sorry` for now. The order below is the intended order of work:
each phase only uses the phases before it.

1. **Linear toolkit** (`xsr_getLsbD`, `xsrInv_getLsbD`, `xsrInv_xsr`, `xsr_xsrInv`,
   `xsrInv_xor`). No multiplication appears, so these are bit-by-bit facts.
   `BitVec.getLsbD_ushiftRight` needs no bound, and `BitVec.getLsbD_of_ge` turns every
   index `≥ 64` into `false`, so the bit formulas hold for every `i` with no case split.
   The inverse lemmas are then `ext i` + those rewrites + a closed Boolean tautology
   (bind it with `have : ∀ a b c : Bool, ... := by decide`). Fallback if the generic
   statement is painful: prove it for `r = 27, 30, 31` with `bv_decide`, which is allowed
   because there is no multiplication.

2. **Carry toolkit** (`getLsbD_add_of_dvd`, `agreeBelow_mul`, `getLsbD_mul_odd_xor`,
   `agreeBelow_add`, `getLsbD_add_xor`). One arithmetic lemma does all the work:
   if `2 ^ j ∣ δ.toNat`, adding `δ` cannot carry into bit `j`, so
   `(y + δ)[j] = y[j] ⊕ δ[j]` and the low `j` bits are untouched.
   - Multiplication: write `x = y + δ` with `δ := x - y`. `AgreeBelow j x y` gives
     `2 ^ j ∣ δ.toNat`; then `x * k = y * k + δ * k`, and `δ * k` is still divisible by
     `2 ^ j` (`pow_dvd_mod_pow`) with `(δ * k)[j] = δ[j]` because `k` is odd, which is
     `strip_odd` from `SeedSpace` read at bit `j`. The split `x * k = y * k + δ * k` is
     `ring`, using Mathlib's `CommRing (BitVec w)`. `strip_odd` needs `j < 64`; for
     `j ≥ 64` every bit involved is `false` (`BitVec.getLsbD_of_ge`).
   - Addition of a constant: `x + c = (y + c) + δ`, same lemma.
   Work in `toNat % 2 ^ n` (as `SeedSpace` does) and convert back to `AgreeBelow` with one
   bridge lemma `AgreeBelow n x y ↔ x.toNat ≡ y.toNat [MOD 2 ^ n]` (via
   `Nat.testBit_mod_two_pow` and `Nat.eq_of_testBit_eq` from core). Then `agreeBelow_mul`
   and `agreeBelow_add` are `Nat.ModEq.mul_right` / `Nat.ModEq.add_right`. Don't push
   carries through `getLsbD` by hand. If the `toNat` route gets messy, core's
   `BitVec.getLsbD_add` with `BitVec.carry` is the other way in.

3. **Triangular core** (`core_getLsbD_xor_of_agreeBelow`). Take `u, v` agreeing below
   `r + 27`, with `r ≤ 36`:
   - `s₂ := u * k₁` and `s₂' := v * k₁` agree below `r + 27`, and differ at bit `r + 27`
     exactly when `u` and `v` do (phase 2, `k₁` odd).
   - `s₃ := L₂₇ s₂`: bit `i` is `s₂[i] ⊕ s₂[i+27]`. For `i < r` both indices are below
     `r + 27`, so `s₃, s₃'` agree below `r`; at `i = r` they differ by `u[r+27] ⊕ v[r+27]`.
   - `s₄ := s₃ * k₂`: phase 2 again (`k₂` odd) keeps that difference at bit `r`.
   Oddness of `kMix1` and `kMix2` is `by decide`. The cone lemma and the explicit
   `g_r` form follow by choosing `v` well (see their docstrings).

4. **Distinguishers** (`core_xor_twoPow63`, `mix64_differential`, `core_agreeBelow`).
   Direct corollaries of phase 3 plus a `bv_decide` on the linear input difference.

5. **Solvers** (`mix64_xor_self_*`, `mul16_mix64_xor_self_*`, `golden_pair_filter`).
   Each bit equation is phase 1 (expand the linear layers bit by bit and drop indices
   `≥ 64`) plus `xsrInv 31 (mix64 s) = core (xsr 30 s)`. Each uniqueness theorem is an
   induction on `j` that extends `AgreeBelow j` to `AgreeBelow (j + 1)` using the bit
   equation whose highest unknown is `u[j]`; the `core` term in that equation only sees
   bits below `j` by the cone lemma (`Nat.le_induction` from the guessed width). At
   `j = 64` invert `xsr 30`.

Never feed `core` or `mix64` to `bv_decide`: the two 64-bit multiplications make that
hopeless. All multiplication goes through phase 2.

The complexity numbers (`2^35`, `2^37`, `2^57`) are how a solver would use these theorems;
the theorems themselves say "these guessed bits determine the rest", which is the part
that needs proof.
-/

/-! ## Phase 0: definitions and the decomposition of `mix64` -/

/-- The xorshift layer `L_r x = x ⊕ (x >> r)`. -/
public def xsr (r : Nat) (x : u64) : u64 := x ^^^ (x >>> r)

/-- The inverse of `xsr r` when `3r ≥ 64`: the next term `y >>> 3r` of the
geometric series is already zero. -/
public def xsrInv (r : Nat) (y : u64) : u64 := y ^^^ (y >>> r) ^^^ (y >>> (2 * r))

/-- The nonlinear middle of `mix64`, in the coordinates `u = L₃₀ s` with the final
`L₃₁` removed. -/
public def core (u : u64) : u64 := xsr 27 (u * kMix1) * kMix2

/-- `x` and `y` have the same low `n` bits. -/
public def AgreeBelow (n : Nat) (x y : u64) : Prop := ∀ i < n, x.getLsbD i = y.getLsbD i

public theorem mix64_eq_xsr_core (x : u64) : mix64 x = xsr 31 (core (xsr 30 x)) := by
  sorry

/-! ## Phase 1: the linear layers -/

/-- Bit `i` of `L_r x`. Indices past 63 read as `false`, so this needs no bound. -/
theorem xsr_getLsbD (r i : Nat) (x : u64) :
    (xsr r x).getLsbD i = (x.getLsbD i ^^ x.getLsbD (r + i)) := by
  sorry

theorem xsrInv_getLsbD (r i : Nat) (y : u64) :
    (xsrInv r y).getLsbD i = ((y.getLsbD i ^^ y.getLsbD (r + i)) ^^ y.getLsbD (2 * r + i)) := by
  sorry

theorem xsrInv_xor (r : Nat) (a b : u64) : xsrInv r (a ^^^ b) = xsrInv r a ^^^ xsrInv r b := by
  sorry

public theorem xsrInv_xsr {r : Nat} (hr : 64 ≤ 3 * r) (x : u64) : xsrInv r (xsr r x) = x := by
  sorry

public theorem xsr_xsrInv {r : Nat} (hr : 64 ≤ 3 * r) (y : u64) : xsr r (xsrInv r y) = y := by
  sorry

/-- Undoing the last layer of `mix64` leaves `core` in `u`-coordinates. -/
public theorem xsrInv_mix64 (s : u64) : xsrInv 31 (mix64 s) = core (xsr 30 s) := by
  sorry

/-- Bit `i` of `L_r` only looks at bits `i` and `i + r`, so agreeing below `n + r`
is enough to agree below `n` after the layer. -/
theorem agreeBelow_xsr {r n : Nat} {x y : u64} (h : AgreeBelow (n + r) x y) :
    AgreeBelow n (xsr r x) (xsr r y) := by
  sorry

/-! ## Phase 2: carries only move up -/

/-- If `δ` is a multiple of `2 ^ j`, adding it leaves the low `j` bits of `y` alone and
cannot carry into bit `j`, so bit `j` is a plain xor. -/
theorem getLsbD_add_of_dvd {j : Nat} {y δ : u64} (hδ : 2 ^ j ∣ δ.toNat) :
    AgreeBelow j (y + δ) y ∧ (y + δ).getLsbD j = (y.getLsbD j ^^ δ.getLsbD j) := by
  sorry

/-- Multiplication is a T-function: the low `n` bits of the product only see the low
`n` bits of the input. -/
theorem agreeBelow_mul {n : Nat} {x y : u64} (k : u64) (h : AgreeBelow n x y) :
    AgreeBelow n (x * k) (y * k) := by
  sorry

/-- With an odd multiplier, bit `j` of the input enters bit `j` of the product linearly:
if two inputs agree below `j`, their products differ at bit `j` exactly when the inputs
do. -/
theorem getLsbD_mul_odd_xor {j : Nat} {x y k : u64} (hk : Odd k.toNat) (h : AgreeBelow j x y) :
    ((x * k).getLsbD j ^^ (y * k).getLsbD j) = (x.getLsbD j ^^ y.getLsbD j) := by
  sorry

theorem agreeBelow_add {n : Nat} {x y : u64} (c : u64) (h : AgreeBelow n x y) :
    AgreeBelow n (x + c) (y + c) := by
  sorry

/-- Adding the same constant to two inputs that agree below `j` produces the same carry
into bit `j`, so the carry cancels in the xor. -/
theorem getLsbD_add_xor {j : Nat} {x y : u64} (c : u64) (h : AgreeBelow j x y) :
    ((x + c).getLsbD j ^^ (y + c).getLsbD j) = (x.getLsbD j ^^ y.getLsbD j) := by
  sorry

/-! ## Phase 3: the triangular identity -/

/-- **The 27-bit lag.** For `r ≤ 36`, if `u` and `v` agree below `r + 27` then bit `r`
of `core` differs between them exactly when bit `r + 27` of the input does. The bound
`r ≤ 36` is what keeps `r + 27` inside the word, so the `L₂₇` layer really does pull bit
`r + 27` down to bit `r`. -/
public theorem core_getLsbD_xor_of_agreeBelow {r : Nat} (hr : r ≤ 36) {u v : u64}
    (h : AgreeBelow (r + 27) u v) :
    ((core u).getLsbD r ^^ (core v).getLsbD r) = (u.getLsbD (r + 27) ^^ v.getLsbD (r + 27)) := by
  sorry

/-- The cone: bit `r` of `core` only reads `u[0..r+27]`. Agreeing below `r + 28` means
agreeing below `r + 27` *and* at bit `r + 27`, so the right side above is `false`. -/
public theorem core_getLsbD_eq_of_agreeBelow {r : Nat} (hr : r ≤ 36) {u v : u64}
    (h : AgreeBelow (r + 28) u v) : (core u).getLsbD r = (core v).getLsbD r := by
  sorry

/-- The identity `core(u)[r] = g_r(u[0..r+26]) ⊕ u[r+27]` with `g_r` written out:
`g_r w` is bit `r` of `core` at the zero-extension of `w`. Take `v` to be that
zero-extension in `core_getLsbD_xor_of_agreeBelow`; its bit `r + 27` is `false`. -/
public theorem core_getLsbD_eq {r : Nat} (hr : r ≤ 36) (u : u64) :
    (core u).getLsbD r =
      ((core ((u.setWidth (r + 27)).setWidth 64)).getLsbD r ^^ u.getLsbD (r + 27)) := by
  sorry

/-! ## Phase 4: distinguishers -/

/-- Flipping `u[63]` never touches `core[0..35]` and always flips `core[36]`. -/
public theorem core_xor_twoPow63 (u : u64) :
    (core u ^^^ core (u ^^^ BitVec.twoPow 64 63)).setWidth 37 = BitVec.twoPow 37 36 := by
  sorry

/-- `L₃₀⁻¹ (2 ^ 63) = 2^63 + 2^33 + 2^3`: the 3-bit input difference that becomes a
single flip of `u[63]`. Linear, so `bv_decide` is fine here. -/
theorem xsr30_delta (s : u64) :
    xsr 30 (s ^^^ 0x8000000200000008#64) = xsr 30 s ^^^ BitVec.twoPow 64 63 := by
  sorry

/-- A probability-1 differential on `mix64`: the input difference `0x8000_0002_0000_0008`
leaves bits `0..35` of `L₃₁⁻¹ (mix64 s)` unchanged and flips bit 36, for every `s`. -/
public theorem mix64_differential (s : u64) :
    (xsrInv 31 (mix64 s) ^^^ xsrInv 31 (mix64 (s ^^^ 0x8000000200000008#64))).setWidth 37 =
      BitVec.twoPow 37 36 := by
  sorry

/-- Fixing `u[0..r+27]` fixes `core[0..r]`: on each of those `2 ^ (36 - r)`-element
affine subspaces the low `r + 1` output bits are constant. -/
public theorem core_agreeBelow {r : Nat} (hr : r ≤ 36) {u v : u64}
    (h : AgreeBelow (r + 28) u v) : AgreeBelow (r + 1) (core u) (core v) := by
  sorry

/-! ## Phase 5: solvers -/

/-- Equation `r` of `mix64 s ^^^ s = d` after applying `L₃₁⁻¹`. For `4 ≤ r ≤ 32` the
`u[r+60]`, `u[r+61]`, `u[r+62]` terms fall off the top, and the `core` term only reads
bits up to `r + 27`, so `u[r+31]` is the highest unknown and it appears linearly. -/
public theorem mix64_xor_self_getLsbD (s : u64) {r : Nat} (hr4 : 4 ≤ r) (hr32 : r ≤ 32) :
    let u := xsr 30 s
    let T := xsrInv 31 (mix64 s ^^^ s)
    u.getLsbD (r + 31) =
      ((T.getLsbD r ^^ (core u).getLsbD r) ^^ (u.getLsbD r ^^ u.getLsbD (r + 30))) := by
  sorry

/-- Guessing `u[0..34]` determines `s` for `mix64 s ^^^ s = d`: equations `r = 4..32`
solve `u[35..63]` one bit at a time. So a solver needs `2 ^ 35` guesses, not `2 ^ 64`. -/
public theorem mix64_xor_self_unique {s t : u64} (hst : mix64 s ^^^ s = mix64 t ^^^ t)
    (hguess : AgreeBelow 35 (xsr 30 s) (xsr 30 t)) : s = t := by
  sorry

/-- Equation `r` of `16 * mix64 s ^^^ s = d`. The `16 *` hides the top 4 bits of `mix64 s`,
so only `r` with `r + 31 ≤ 59` is fully observed; `r ≥ 2` drops the `r + 62` term. -/
public theorem mul16_mix64_xor_self_getLsbD (s : u64) {r : Nat} (hr2 : 2 ≤ r) (hr28 : r ≤ 28) :
    let u := xsr 30 s
    let d := 16 * mix64 s ^^^ s
    u.getLsbD (r + 35) =
      (((d.getLsbD (r + 4) ^^ d.getLsbD (r + 35)) ^^ (core u).getLsbD r) ^^
        (u.getLsbD (r + 4) ^^ u.getLsbD (r + 34))) := by
  sorry

/-- Guessing `u[0..36]` determines `s` for `16 * mix64 s ^^^ s = d`: equations
`r = 2..28` solve `u[37..63]`. -/
public theorem mul16_mix64_xor_self_unique {s t : u64}
    (hst : 16 * mix64 s ^^^ s = 16 * mix64 t ^^^ t)
    (hguess : AgreeBelow 37 (xsr 30 s) (xsr 30 t)) : s = t := by
  sorry

/-- The two halves of `xSetSeed` are `mix64` at `s` and at `s + kGolden`. -/
public theorem xSetSeed_lo_xor_hi (w : u64) :
    (xSetSeed w).1 ^^^ (xSetSeed w).2 =
      mix64 (w ^^^ kSilver) ^^^ mix64 ((w ^^^ kSilver) + kGolden) := by
  sorry

/-- For `r ≤ 6`, bit `r` of `L₃₁⁻¹ (mix64 s ^^^ mix64 (s + kGolden))` only reads
`s[0..56+r]`. In raw `s`-coordinates `core(L₃₀ s)[r]` is a function of `s[0..56+r]` xor
`s[57+r]`; the same holds at `s + kGolden`, where `s[57+r]` arrives with a carry that
only depends on lower bits (`getLsbD_add_xor`). The two copies of `s[57+r]` cancel.
So `lo ^^^ hi = d` can be swept over `s[0..56]` (`2 ^ 57`) and branched one bit at a time
through `r = 0..6`. -/
public theorem golden_pair_filter {s t : u64} {r : Nat} (hr : r ≤ 6)
    (h : AgreeBelow (57 + r) s t) :
    (xsrInv 31 (mix64 s ^^^ mix64 (s + kGolden))).getLsbD r =
      (xsrInv 31 (mix64 t ^^^ mix64 (t + kGolden))).getLsbD r := by
  sorry
