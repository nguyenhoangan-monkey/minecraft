module

public import Minecraft.Recovery.Statements
public import Minecraft.Reference

/-!
# Decoration seed-recovery statements

The decoration instance of `Recovery.SeedRecoveryTheorem`: recover the 64-bit world seed
from the decoration seed of one known chunk.
-/

/-- What the attacker sees for a fixed chunk: the decoration seed as a function of the world. -/
@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

/--
Decoration decoders: a cheap unranker feeding a checked circuit of *some* ARX / GF(2)
model of `decorationObs chunkX chunkZ`.

Unlike xoroshiro, no fixed decoration system exists yet, so the system is quantified
here. That is a weaker rulebook than `XoroshiroCostClass`: a system with an oversized
trace can make each guess expensive. Once a concrete decoration model is built it should
replace the existential, exactly as `xoroshiroSystem` does for xoroshiro.
-/
@[expose] public def DecorationCostClass (chunkX chunkZ : u64) :
    perGuessCostClass u64 u64 → Nat → Prop :=
  fun Fast maxGates => ∃ (sys : ArxGf2System)
    (model : prngToBitReconstructor sys (decorationObs chunkX chunkZ)),
    Recovery.CircuitCostClass sys model Fast maxGates

/-- Decoration world-seed recovery in at most `B` guesses within the gate budget `maxGates`. -/
@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates : Nat) (B : ℝ) :
    Prop :=
  Recovery.SeedRecoveryTheorem u64 u64 (decorationObs chunkX chunkZ)
    (DecorationCostClass chunkX chunkZ) maxGates B
