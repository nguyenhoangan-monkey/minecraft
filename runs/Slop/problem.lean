import Minecraft.Decoration.Definition
set_option maxHeartbeats 4000000

theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
