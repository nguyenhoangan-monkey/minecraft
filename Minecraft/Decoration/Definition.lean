module

public import Minecraft.Computability.Unranker
public import Minecraft.Reference

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationSeedTheoremFor (obs : u64 → u64) (maxGates B : ℕ) : Prop :=
  ∃ N ≤ B, HaveToGuessXTimes obs (CircuitDecoder u64 u64 maxGates) N

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates B : ℕ) : Prop :=
  DecorationSeedTheoremFor (decorationObs chunkX chunkZ) maxGates B

@[expose] public def WorldBorder (x : u64) : Prop :=
  -1875000 ≤ x.toInt ∧ x.toInt < 1875000

@[expose] public def NotEvenChunkCoords (chunkX chunkZ : u64) : Prop :=
  chunkX.getLsbD 0 || chunkZ.getLsbD 0
