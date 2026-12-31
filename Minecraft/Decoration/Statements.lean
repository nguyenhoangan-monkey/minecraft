module

public import Minecraft.Decoration.Definition

import Minecraft.Decoration.Naive
import Minecraft.Decoration.DontHave3Gates

public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

public theorem example_1_0_impossible :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  example_1_0

public theorem example_1_1_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  example_1_1

public theorem decoration_seed_3_2pow58_impossible
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  sorry
