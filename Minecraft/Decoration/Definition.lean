module

public import Minecraft.Computability.Statements
public import Minecraft.Computability.Unranker
public import Minecraft.Reference

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates B : ℕ) : Prop :=
  ∃ N ≤ B, HaveToGuessXTimes (decorationObs chunkX chunkZ)
    (fun N => ConcreteUFast u64 maxGates N 64) N

@[expose] public def WorldBorder (x : u64) : Prop :=
  -1875000 ≤ x.toInt ∧ x.toInt < 1875000

/-- At least one chunk coordinate is odd. When both are even, the 2-adic decoder already
needs only `2 ^ 58` guesses, so the world-border statement only needs extra hypotheses in
this case. -/
@[expose] public def NotEvenChunkCoords (chunkX chunkZ : u64) : Prop :=
  chunkX.getLsbD 0 || chunkZ.getLsbD 0
