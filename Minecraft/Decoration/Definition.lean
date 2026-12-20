module

public import Minecraft.Computability.Statements
public import Minecraft.Computability.Unranker
public import Minecraft.Reference

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationCostClass : perGuessCostClass u64 u64 → Nat → Prop :=
  fun Fast maxGates => Fast = fun N decode => ConcreteUFast u64 maxGates N 64 decode

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates : Nat) (B : ℝ) :
    Prop :=
  JohnSeedTheorem u64 u64 (decorationObs chunkX chunkZ)
    DecorationCostClass maxGates B
