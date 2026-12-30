module

public import Minecraft.Decoration.Definition

import Minecraft.Decoration.Naive
import Minecraft.Decoration.Example_1_0

public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

public theorem decoration_seed_minus_1_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 317 (2 ^ 59 - 1) :=
  decorationSeedTheorem_minusOne chunkX chunkZ

theorem example_1_0_blackbox :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  example_1_0

public theorem abstract_3_2pow58_impossible
    (F : u64 → u64) (parity : Bool)
    (hshell : TwoAdicShell F parity)
    (hobs : CircuitObstruction F) :
    ¬ DecorationSeedTheoremFor F 3 (2 ^ 58) := by
  sorry

public theorem decoration_seed_circuit_obstruction
    (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    CircuitObstruction (decorationObs chunkX chunkZ) := by
  sorry

public theorem decoration_seed_3_2pow58_impossible
    (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  sorry
