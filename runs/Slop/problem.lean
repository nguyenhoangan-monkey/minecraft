import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000

theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
