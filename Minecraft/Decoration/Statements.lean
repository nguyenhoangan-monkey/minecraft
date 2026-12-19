module

public import Minecraft.Computability.Statements
public import Minecraft.Reference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationCostClass (chunkX chunkZ : u64) :
    perGuessCostClass u64 u64 → Nat → Prop :=
  fun Fast maxGates => ∃ (sys : ArxGf2System)
    (model : prngToBitReconstructor sys (decorationObs chunkX chunkZ)),
    CircuitCostClass sys model Fast maxGates

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates : Nat) (B : ℝ) :
    Prop :=
  JohnSeedTheorem u64 u64 (decorationObs chunkX chunkZ)
    (DecorationCostClass chunkX chunkZ) maxGates B

public theorem decoration_seed_almost59_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 64 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  sorry
