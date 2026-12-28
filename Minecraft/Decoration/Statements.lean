module

public import Minecraft.Decoration.Choose1of2
public import Minecraft.Decoration.Choose2of4
public import Minecraft.Decoration.Choose3of8
import Minecraft.Decoration.Naive
import Minecraft.Decoration.Example_1_0

-- **"trivial" case**
-- Whitebox reversal of 5 bits, 2 gates
public theorem decoration_seed_2adic_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 2 (2 ^ 59) :=
  decorationSeedTheorem_twoAdic chunkX chunkZ

-- **blackbox case**
-- blackbox guess for 1 less guess in 2^59, blow up the circuit
public theorem decoration_seed_minus_1_proof (chunkX chunkZ : u64) :
    DecorationSeedTheorem chunkX chunkZ 317 (2 ^ 59 - 1) :=
  decorationSeedTheorem_minusOne chunkX chunkZ

-- blackbox guess is bad, why tf do we need 58936 gates for reducing searchspace by 2 times
public theorem choose_2_of_4_proof (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (htri : NotEvenChunkCoords chunkX chunkZ → NoTriple chunkX chunkZ) :
    DecorationSeedTheorem chunkX chunkZ 58936 (2 ^ 58) :=
  choose_2_of_4 chunkX chunkZ hX hZ htri

-- and more than twice number of gates above for reducing it to 3/8
public theorem choose_3_of_8_proof (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ) (hq : NoQuadruple chunkX chunkZ) :
    DecorationSeedTheorem chunkX chunkZ 123515 (3 * 2 ^ 56) :=
  choose_3_of_8 chunkX chunkZ hX hZ hq

-- or maybe we make the machine as simple as possible? still we need an ungodly 18943 gates
-- public theorem choose_1_of_2_proof (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
--     (hpair : BoundedMSBPairs chunkX chunkZ 48) :
--     DecorationSeedTheorem chunkX chunkZ 18943 (2 ^ 58) := by
--   sorry

-- **we must find a whitebox decomposition somehow.**
theorem example_1_0_whitebox :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  example_1_0

-- example : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) := by
--   sorry

-- -- *then we have the whitebox hypothesis*
-- theorem decoration_seed_no_single_bit_match
--     (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
--     (hodd : NotEvenChunkCoords chunkX chunkZ)
--     (i k : Fin 64) (hk : 5 ≤ k.val) :
--     ∃ w : u64, (decorationSeed w chunkX chunkZ).getLsbD i.val ≠ w.getLsbD k.val := by
--   sorry

-- theorem decoration_seed_3_2pow58_impossible (chunkX chunkZ : u64)
--     (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
--     (hodd : NotEvenChunkCoords chunkX chunkZ) :
--     ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) := by
--   sorry
