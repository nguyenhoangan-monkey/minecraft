module

public import Minecraft.Reference
public import Minecraft.Recovery.Statements

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationDecoder (UFast : Recovery.UnrankerClass u64) :
    perGuessCostClass u64 u64 :=
  fun N decode => UFast N 64 decode

@[expose] public def DecorationCostClass : Recovery.DecoderCostClass u64 u64 :=
  Recovery.UnrankerCost DecorationDecoder

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates : Nat) (B : ℝ) : Prop :=
  Recovery.SeedRecoveryTheorem u64 u64 (decorationObs chunkX chunkZ) DecorationCostClass maxGates B
