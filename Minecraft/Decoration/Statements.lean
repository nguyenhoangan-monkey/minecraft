module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.Naive

-- unrestricted
public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

public theorem decoration_seed_minus_1_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 317 (2 ^ 59 - 1) :=
  decorationSeedTheorem_minusOne chunkX chunkZ

-- restricted to the world border
-- public theorem decoration_seed_odd_chunk_proof (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ) :
--     DecorationSeedTheorem chunkX chunkZ ????? (2 ^ 58) := by
--   sorry
