import Minecraft.Decoration.Definition
import Minecraft.Decoration.Naive
import Minecraft.Decoration.DontHave3Gates

theorem decoration_seed_3_2pow58_impossible
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  sorry
