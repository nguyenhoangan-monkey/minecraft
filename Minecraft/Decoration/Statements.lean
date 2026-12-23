module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.Naive

public theorem decoration_seed_2adic_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (59 : ℕ)) := by
  intro chunkX chunkZ
  exact ⟨fun N decode => ConcreteUFast u64 65536 N 64 decode, rfl, 2 ^ 59, by positivity,
    by norm_num, decorationInversion chunkX chunkZ, decorationCandidate_concreteUFast chunkX chunkZ⟩

public theorem decoration_seed_minus_1_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  obtain ⟨ε, hε, hN⟩ :=
    exists_eps_of_lt_rpow (x := ((2 ^ 59 - 1 : ℕ) : ℝ)) (t := 59) (by norm_num) (by norm_num)
  refine ⟨ε, hε, fun chunkX chunkZ => ?_⟩
  exact ⟨fun N d => ConcreteUFast u64 65536 N 64 d, rfl, 2 ^ 59 - 1, by norm_num, hN.le,
    decorationAlmostInversion chunkX chunkZ,
    decorationAlmostInversion_concreteUFast chunkX chunkZ⟩

public theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
