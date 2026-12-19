module

public import Minecraft.Decoration.Statements
public import Minecraft.Decoration.SeedSpace

public theorem decorationObs_2adic_cut (chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat) (world : u64) :
    (world >>> 5).toNat % 2 ^ k =
      ((decorationObs chunkX chunkZ world ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5).toNat % 2 ^ k :=
  exact_2adic_coord_partition world chunkX chunkZ hk hx hz

-- nontrivial
public theorem decoration_seed_proof (chunkX chunkZ : u64) :
    ∃ (maxGates : Nat) (B : ℝ), DecorationSeedTheorem chunkX chunkZ maxGates B := by
  sorry
