module

public import Minecraft.Decoration.Definition

import Minecraft.Decoration.Naive
import Minecraft.Decoration.Example_1_0

-- **"trivial" case**
-- Whitebox reversal of 5 bits, 2 gates
public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

-- **blackbox case**
-- blackbox guess for 1 less guess in 2^59, blow up the circuit
public theorem decoration_seed_minus_1_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 317 (2 ^ 59 - 1) :=
  decorationSeedTheorem_minusOne chunkX chunkZ

theorem example_1_0_blackbox :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  example_1_0

-- example : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) := by
--   sorry

-- **we must find a whitebox decomposition somehow.**

-- -- *then we have the whitebox hypothesis*
-- theorem decoration_seed_no_single_bit_match
--     (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
--     (hodd : NotEvenChunkCoords chunkX chunkZ)
--     (i k : Fin 64) (hk : 5 ≤ k.val) :
--     ∃ w : u64, (decorationSeed w chunkX chunkZ).getLsbD i.val ≠ w.getLsbD k.val := by
--   sorry

-- theorem decoration_seed_3_2pow58_impossible (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
--     (hodd : NotEvenChunkCoords chunkX chunkZ) :
--     ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
--   sorry
