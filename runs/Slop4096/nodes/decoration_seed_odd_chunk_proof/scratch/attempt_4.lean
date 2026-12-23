import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000

-- Direct probe on odd chunks: verify that `(o ^^^ mask).getLsbD 5 = world.getLsbD 5` FAILS
-- for (1, 0), (0, 1), and (1, 1), showing that the 2-adic induction stops at k = 0 (5 bits).

example : ∃ w : u64,
    (decorationSeed w 1 0 ^^^ ((16 : u64) * 1 + (16 : u64) * 0)).getLsbD 5 ≠ w.getLsbD 5 := by
  refine ⟨0, ?_⟩
  decide

example : ∃ w : u64,
    (decorationSeed w 0 1 ^^^ ((16 : u64) * 0 + (16 : u64) * 1)).getLsbD 5 ≠ w.getLsbD 5 := by
  refine ⟨2, ?_⟩
  decide

example : ∃ w : u64,
    (decorationSeed w 1 1 ^^^ ((16 : u64) * 1 + (16 : u64) * 1)).getLsbD 5 ≠ w.getLsbD 5 := by
  refine ⟨1, ?_⟩
  decide
