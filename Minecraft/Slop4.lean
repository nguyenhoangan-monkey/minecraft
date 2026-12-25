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

1. **Single-bit / low-bit (Blackbox Reflection works — `check = true → Prop` via `rfl`/`decide`/`decide +kernel`):**
   - `i < 5`: 2-adic algebra (no witnesses).
   - `5 ≤ i ≤ 28`: exact antipodal pairs `(w₁, w₂)` mod `2^(t+1)` (`t = i - 4`),
     unrestricted in `(chunkX, chunkZ)`.
   - `i ≥ 29`: bounded-error 4-seed tuples using `WorldBorder`
     (`|chunkX.toInt| + |chunkZ.toInt| ≤ 3_750_000 < 2^22`). Untrusted external
     search finds `~2^32`–`2^36` collisions; Lean's kernel only checks them.
2. **Multi-bit across distant positions `i₁..i₄` (Blackbox Wall):**
   - Fixed `V_inv` tables (64/128-seed trick) and approx `WorldBorder` tuples fail
     across `~1.4 × 10^13` pairs (~48 bits/position).
   - Requires a whitebox property of `w ↦ (a(w), b(w))` (via `xSetSeed` / `mix64` /
     `xoroshiro128++` / 32-bit clip) surviving linear combination by any non-even
     `WorldBorder` pair `(chunkX, chunkZ)`.

## Stop Condition
1. Complete Layer 1 fully, reducing the theorem to the minimal uniform `DecObsProps`.
2. Prove all algebraically or reflectedly tractable `DecObsProps` obligations in-kernel.
3. Isolate any genuine whitebox barrier in `mix64`/`xoroshiro128++` or external
   `~2^32+` witness search as a named lemma stating the weakest needed property of
   `w ↦ (a(w), b(w))` — do not spin on `decide`, `bv_decide`, or `native_decide`.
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
