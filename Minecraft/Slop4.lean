import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker
import Minecraft.Computability.CircuitIR

/-!
# Proof Plan: `decoration_seed_3_2pow58_impossible_uniform`

Two-layer kernel-checked strategy (4CT / Gonthier style): structural discharging
(Layer 1) + reflected/whitebox reducibility (Layer 2).
Hard constraints: NO unverified pruning scripts, NO `native_decide`, NO
brute-force `decide`/`bv_decide` over `WorldBorder`, and NO unfolding `mix64` /
`xoroshiro128++` into `bv_decide`. Verify final results axiom-free (`#print axioms`).

## Layer 1: Discharging & Minimal Unavoidable Set (`DecObsProps`)
Split `NotEvenChunkCoords chunkX chunkZ` once on `bit4Flip := chunkX_0 ^^ chunkZ_0`
with zero concrete seeds:
- `bit4Flip = true` (mixed parity, generalizes `(1, 0)`): `o_0..o_3 = w_0..w_3`,
  `o_4 = !w_4`. Reuse `(1, 0)`'s `DecObsProps obs → ¬ DecorationSeedTheorem ...`.
- `bit4Flip = false` (both odd, generalizes `(1, 1)`): `o_0..o_4 = w_0..w_4`
  (`|S_guess| = 56`). Reuse `(1, 1)`'s reduction.

Aggressively minimize `DecObsProps` before Layer 2: use circuit / wire-support /
mixed-radix algebra to collapse multi-bit obligations into single-bit or
low-arity ones.

## Layer 2: Uniform Reducibility over `WorldBorder`
Write `decorationSeed w chunkX chunkZ = (16 * S(w)) ^^^ w`, where
`S(w) = chunkX * a(w) + chunkZ * b(w)` and `a(w), b(w)` are coordinate-independent
odd `u64` multipliers. Respect the blackbox/whitebox boundary:

1. **Single-bit / low-bit & 2-adic top-bit dominance (Blackbox Reflection works — `check = true → Prop` via `rfl`/`decide`/`decide +kernel`):**
   - `i < 5`: 2-adic algebra (no witnesses).
   - `5 ≤ i ≤ 28`: exact antipodal pairs `(w₁, w₂)` with
     `a(w₂) - a(w₁) ≡ 2^t (mod 2^(t+1))`, `b(w₂) - b(w₁) ≡ 0 (mod 2^(t+1))`
     (`t = i - 4`, odd `chunkX`; symmetric for odd `chunkZ`), unrestricted in
     `(chunkX, chunkZ)`.
   - **Key observation — 2-adic top-bit dominance (arbitrary weight, `max(mask) ≤ 28`):**
     Because `S(w₂) - S(w₁) ≡ chunkX * 2^t ≡ 2^t (mod 2^(t+1))`, **every lower
     bit `j < i` of `S(w)` is automatically frozen** (`S(w₂)_{j-4} = S(w₁)_{j-4}`),
     completely independent of `(chunkX, chunkZ)` (even without `WorldBorder`).
     Hence for **any** GF(2) mask `mask` of **any weight** (`1, 2, 4, 6, ..., 64`)
     whose top set bit is `i = max(mask) ≤ 28`:
       `⟨mask, D(w₂)⟩ ^^ ⟨mask, D(w₁)⟩ = ⟨mask, w₂ ^^^ w₁⟩ ^^ true`.
     Thus multi-bit linear relations supported on bits `0..28` do **not** need
     multi-position collisions — a small dual-spanning basis of ~30–60 exact
     antipodal pairs per `i ≤ 28` refutes all of them simultaneously.
   - `i ≥ 29` (single-bit & nearby-bit): bounded-error 4-seed tuples using
     `WorldBorder` (`|chunkX.toInt| + |chunkZ.toInt| ≤ 3_750_000 < 2^22`).
     - Drawing seeds from 2–3 complementary bit-subspaces (fixing half of `w`'s
       bits to `0`) cuts the `w_i ^^ w_k` agreement table by ~10× (~3–4 tuples
       per slice instead of ~35–45).
     - For nearby multi-bit masks (`i_max - j` small), tightening `|δ_a|, |δ_b|`
       by `i_max - j` extra bits keeps bit `j` frozen alongside `i_max`.
2. **Distant multi-bit relations with `i_max ≥ 29` (2D Linear Geometry + Whitebox Structure):**
   - Naive fixed `V_inv` tables (64-seed trick) cannot loop over `~1.4 × 10^13`
     `WorldBorder` pairs, and naive 4-seed tuples at `i_max ≥ 29` leak `δ_a, δ_b`
     carries into distant lower bits `j ≪ i_max`.
   - **Key observation — 2D parameter geometry over `(chunkX, chunkZ)`:**
     Because `a(w), b(w)` do **not** depend on `(chunkX, chunkZ)`, for fixed
     concrete seeds `w₁..w_m`, the map `(chunkX, chunkZ) ↦ (S(w₁), ..., S(w_m))`
     is a **2D linear map** on the integer box `[-1_875_000, 1_875_000)²`
     (radius `< 2^21`). Each bit condition `S(w_r)_t = 0` cuts the 2D box into
     parallel strips. By a union bound (`< 2^44` `WorldBorder` pairs × `< 2^35`
     3-gate formulas `< 2^80`), a single fixed set of ~128 seeds already refutes
     every formula across the entire `WorldBorder`; the certification task is
     covering the 2D box via **2-adic congruence classes** (freezing `S mod 2^(j-3)`
     at low bits) intersected with **Archimedean strips / lattice bounds** (at
     `i_max ≥ 29`), or leveraging whitebox structure of `w ↦ (a(w), b(w))`
     (via `xSetSeed` / `mix64` / `xoroshiro128++` / `nextLongJ` 32-bit sign-extension).
   - **Decouple `DecObsProps` from `seed64`:** Refactoring `(1, 0)` and `(1, 1)`
     Layer 1 side-by-side to drop `seed64`-specific conveniences (like weight-6
     `lin_indep` and `triple_and_sep6`) down to the minimal fiber-level
     non-degeneracy predicates sharply narrows what Layer 2 must certify.

## Strategy / Milestones
1. Complete Layer 1 fully, unifying `(1, 0)` and `(1, 1)` and minimizing the
   uniform `DecObsProps` interface (decoupled from fixed `seed64`).
2. Discharge all `i < 5`, exact antipodal (`max(mask) ≤ 28`, arbitrary weight via
   top-bit dominance), and `WorldBorder` `i ≥ 29` single/nearby-bit obligations
   in-kernel by reflection.
3. Close the remaining distant multi-bit (`i_max ≥ 29`) obligations via 2D
   2-adic/Archimedean strip-covering certificates over `(chunkX, chunkZ)` and/or
   a whitebox lemma on `w ↦ (a(w), b(w))` — never spinning on `decide`,
   `bv_decide`, or `native_decide`.
-/

/-- No 3-gate `CircuitDecoder` inverts `decorationSeed` within `2 ^ 58` guesses
for any non-even `WorldBorder` coordinates `(chunkX, chunkZ)`.
(Drop `hX` and `hZ` for the unrestricted `u64 × u64` version.) -/
theorem decoration_seed_3_2pow58_impossible_uniform
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  sorry
