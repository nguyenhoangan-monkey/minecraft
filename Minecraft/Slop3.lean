import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

/-!
# Proof Plan: `decoration_seed_no_single_bit_match` (Stepping Stone 2)

Two-layer kernel-checked strategy: uniform arithmetic discharging (Layer 1) +
reflected `Bool` witness verification (Layer 2).
Hard constraints: NO circuit/LUT/mixed-radix imports (`Gf2Circuit`,
`Program.wireSupport`, `DecObsProps`), NO unverified scripts, NO `native_decide`,
NO `decide` over `WorldBorder`, and NO unfolding `mix64`/`xoroshiro128++` into
`bv_decide`. Confirm results axiom-free with `#print axioms`.

## Setup
Let `a(w), b(w)` be the coordinate-independent odd `u64` multipliers in
`D(w) := decorationSeed w chunkX chunkZ = (16 * S(w)) ^^^ w`, where
`S(w) := chunkX * a(w) + chunkZ * b(w)`. For `i ≥ 4` and `t := i - 4`:
`D(w).getLsbD i = w.getLsbD k ↔ S(w).getLsbD t = (w.getLsbD i ^^ w.getLsbD k)`.

## Layer 1: Uniform Arithmetic Discharging (Zero Concrete Seeds)
Prove these coordinate-uniform lemmas before introducing any witness tables:

1. **Low bits `i < 5` (no `WorldBorder` needed):**
   - `i < 4`: `D(w)_i = w_i`; witness `w = 1 <<< k` (since `k ≥ 5 > i`).
   - `i = 4`: `a(w), b(w)` odd ⇒ `D(w)_4 = w_4 ^^ chunkX_0 ^^ chunkZ_0`; refute
     with `w = 0` and `w = 1 <<< k`.
2. **Exact Antipodal-Pair Lemma (unrestricted `u64 × u64`, targets `5 ≤ i ≤ 28`):**
   - For odd `chunkX` (symmetrically odd `chunkZ`), if `(w₁, w₂)` satisfies
     `a(w₂) - a(w₁) ≡ 2^t (mod 2^(t+1))`, `b(w₂) - b(w₁) ≡ 0 (mod 2^(t+1))`, and
     `(w₁ ^^^ w₂)_k = (w₁ ^^^ w₂)_i`, then `S(w₂)_t ≠ S(w₁)_t`, so one of
     `w₁, w₂` witnesses `D(w)_i ≠ w_k`.
   - Each pair kills `k = i` and ~half of `k ∈ [5..63]` (~8–10 pairs per `i`).
3. **Bounded-Error 4-Seed Tuple Lemma (`WorldBorder`, targets `i ≥ 29`):**
   - `|chunkX.toInt| + |chunkZ.toInt| ≤ 3_750_000 < 2^22` ⇒ for `t ≥ 24` and
     `|δ_a|, |δ_b| ≤ 2^(t-24)`, `|chunkX * δ_a + chunkZ * δ_b| < 2^(t-2)`.
   - For odd `chunkX` (sym. odd `chunkZ`), if `(w₁, w₂, w₃, w₄)` agree on
     `w_i ^^ w_k` and satisfy mod `2^(t+1)` with all `|δ| ≤ 2^(t-24)`:
     - `a(w₂) - a(w₁) ≡  2^t     + δ_a1`, `b(w₂) - b(w₁) ≡ δ_b1`
     - `a(w₃) - a(w₁) ≡  2^(t-1) + δ_a2`, `b(w₃) - b(w₁) ≡ δ_b2`
     - `a(w₄) - a(w₁) ≡ -2^(t-1) + δ_a3`, `b(w₄) - b(w₁) ≡ δ_b3`
     then `S(w₁..w₄)` cannot all share bit `t` (covers all signs and
     `chunkX ≡ 1, 3 (mod 4)`).

## Layer 2: Proof by Reflection & Stop Condition
- Write computable `Bool` checkers + soundness lemmas (`check = true → Prop`)
  for both exact pairs and `WorldBorder` 4-seed tuples, discharged via
  `rfl` / `decide` / `decide +kernel`.
- Prove `i < 5` completely and certify feasible low/mid `i` (e.g., `5 ≤ i ≤ 20`,
  birthday cost `≤ ~2^16`) with reflected witness tables.
- Do NOT spin searching in Lean for high-bit tuples (`i ≥ 29` requires
  `~2^32`–`2^36` external search): finish Layer 1, both reflected checkers, and
  feasible low bits, then isolate ungenerated high-bit witness tables cleanly.
-/

/-- Stepping Stone 2 (uniform over non-even `WorldBorder` coordinates):
Layer 1 reduces all `(chunkX, chunkZ)` via uniform arithmetic to antipodal seed
pairs (`5 ≤ i ≤ 28`) and bounded-error 4-seed tuples (`i ≥ 29`); Layer 2 checks
witnesses in-kernel by reflection. -/
theorem decoration_seed_no_single_bit_match
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, (decorationSeed w chunkX chunkZ).getLsbD i.val ≠ w.getLsbD k.val := by
  sorry
