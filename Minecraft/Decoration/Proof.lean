module

public import Minecraft.Decoration.Statements
public import Minecraft.Decoration.SeedSpace

public theorem decorationObs_two_adic_cut (chunkX chunkZ world : u64) {k : Nat}
    (hk : k ≤ 59) (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat) :
    (world >>> 5).toNat % 2 ^ k =
      ((decorationObs chunkX chunkZ world ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5).toNat % 2 ^ k :=
  exact_2adic_coord_partition world chunkX chunkZ hk hx hz

public theorem decoration_seed_bruteforce (chunkX chunkZ : u64) (maxGates : Nat) :
    DecorationSeedTheorem chunkX chunkZ maxGates ((2 ^ 64 : Nat) : ℝ) :=
  Recovery.seedRecoveryTheorem_unrankerCost_iff.mpr
    ⟨Recovery.ConcreteUFast u64 maxGates, Recovery.concreteCostClass u64 maxGates,
      .of_haveToGuess ⟨{
        reconstruct := fun _ g => BitVec.ofFin g
        witness     := fun world => world.toFin
        complete    := fun _ => rfl
        complexity  := (Recovery.concreteCostClass u64 maxGates).1 64
      }, trivial⟩⟩

public theorem decoration_seed_proof (chunkX chunkZ : u64) :
    ∃ (maxGates : Nat) (B : ℝ), B < 2 ^ 59 ∧ DecorationSeedTheorem chunkX chunkZ maxGates B := by
  sorry
