module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates

import Minecraft.Decoration.Naive

public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

public theorem decoration_seed_minus_1_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 317 (2 ^ 59 - 1) :=
  decorationSeedTheorem_minusOne chunkX chunkZ

/--
No 3-gate GF(2) decoder can invert `decorationObs chunkX chunkZ` with at most `2 ^ 58`
guesses whenever `chunkX, chunkZ` satisfy the parity-appropriate obstruction properties
`DecorationObsProps chunkX chunkZ`.
-/
public theorem decoration_seed_3_2pow58_conditional
    (chunkX chunkZ : u64)
    (hobs : DecorationObsProps chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  unfold DecorationObsProps at hobs
  split_ifs at hobs
  · exact evenParity_3_2pow58_impossible (decorationObs chunkX chunkZ) hobs
  · exact oddParity_3_2pow58_impossible (decorationObs chunkX chunkZ) hobs

public theorem example_1_0_impossible :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  decoration_seed_3_2pow58_conditional 1 0 decorationObsProps_1_0

public theorem example_1_1_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  decoration_seed_3_2pow58_conditional 1 1 decorationObsProps_1_1

public theorem decoration_seed_3_2pow58_impossible
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
  sorry
