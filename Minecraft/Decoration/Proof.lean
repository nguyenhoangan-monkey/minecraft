module

public import Minecraft.Decoration.Statements
public import Minecraft.Decoration.SeedSpace

/-!
# Decoration seed-recovery proofs

Only the 2-adic reduction is proved so far; the recovery theorem itself is open.
-/

/--
The 2-adic cut, stated on the observation map: when both chunk coordinates are divisible
by `2 ^ k`, bits `5` to `k + 4` of the world seed are read straight off the decoration
seed, so a recovery algorithm only has to search the remaining bits.
-/
public theorem decorationObs_2adic_cut (chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat) (world : u64) :
    (world >>> 5).toNat % 2 ^ k =
      ((decorationObs chunkX chunkZ world ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5).toNat % 2 ^ k :=
  exact_2adic_coord_partition world chunkX chunkZ hk hx hz

-- nontrivial
/--
Decoration world-seed recovery holds at *some* gate budget and bound. No bound is
claimed: the missing piece is an ARX / GF(2) model of `decorationSeed`, and the bound
depends on it.
-/
public theorem decoration_seed_proof (chunkX chunkZ : u64) :
    ∃ (maxGates : Nat) (B : ℝ), DecorationSeedTheorem chunkX chunkZ maxGates B := by
  sorry
