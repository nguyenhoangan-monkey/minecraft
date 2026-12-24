module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.High59Lift
import Minecraft.Decoration.Naive

public theorem decoration_seed_2adic_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 2 ((2 : ℝ) ^ (59 : ℕ)) := by
  intro chunkX chunkZ
  exact ⟨fun N decode => ConcreteUFast u64 2 N 64 decode, rfl, 2 ^ 59, by positivity,
    by norm_num, decorationInversion chunkX chunkZ, decorationCandidate_concreteUFast chunkX chunkZ⟩

public theorem decoration_seed_minus_1_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 32576 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  obtain ⟨ε, hε, hN⟩ :=
    exists_eps_of_lt_rpow (x := ((2 ^ 59 - 1 : ℕ) : ℝ)) (t := 59) (by norm_num) (by norm_num)
  refine ⟨ε, hε, fun chunkX chunkZ => ?_⟩
  exact ⟨fun N d => ConcreteUFast u64 32576 N 64 d, rfl, 2 ^ 59 - 1, by norm_num, hN.le,
    decorationAlmostInversion chunkX chunkZ,
    decorationAlmostInversion_concreteUFast chunkX chunkZ⟩

/--
When both chunk coordinates are even, bits `0..5` of the world seed are
readable from `decorationSeed`. Guessing the remaining 58 bits then recovers
the world seed with two affine gates, well inside the `4096`-gate budget.
-/
public theorem decoration_seed_even_even_proof :
    ∀ chunkX chunkZ : u64,
      2 ∣ chunkX.toNat → 2 ∣ chunkZ.toNat →
        DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) :=
  fun chunkX chunkZ => decoration_seed_even_even chunkX chunkZ

public theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
