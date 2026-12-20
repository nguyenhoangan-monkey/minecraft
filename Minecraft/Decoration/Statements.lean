module

public import Minecraft.Decoration.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
**How many bits can we reduce?**
If chunkX and chunkZ share a factor of 2^k, then we can reduce
the search space by 2^k. As an example, if the two coordinates are even, then we
can reduce the search space by a factor of 2, bringing it down to 2^58.
However, if only one of them is even, it doesn't count.
-/


public theorem decoration_seed_2pow59_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (59 : ℕ)) := by
  sorry


public theorem decoration_seed_almost59_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  sorry
