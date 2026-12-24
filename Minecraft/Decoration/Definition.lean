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

/--
A decoder for the high 59 bits of the world seed, at a fixed chunk and gate budget.

The observation is `decorationSeed`. The low 5 bits of the world seed are already
readable from that observation, so the remaining target is `world.extractLsb' 5 59`.
The guess list `rs` may name at most `2^58` candidates: half of the `2^59` strings
that remain after the low 5 bits are known.
-/
@[expose] public def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      BitVec.ofFnLE (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59
