module

public import Minecraft.Recovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.Model

/-!
# Xoroshiro seed-recovery statements

The xoroshiro instance of `Recovery.SeedRecoveryTheorem`: the map is `From2NextLongs`,
and decoders are checked circuits of `xoroshiroSystem` behind a cheap unranker.
-/

open scoped NNReal

public abbrev ConcreteCostClass (UFast : UnrankerClass) (maxGates : Nat) : Prop :=
  Recovery.ConcreteCostClass UFast maxGates

/-- Xoroshiro decoders: a cheap unranker feeding a checked circuit of `xoroshiroSystem`. -/
public abbrev XoroshiroCostClass : perGuessCostClass SeedPair TwoOutputs → Nat → Prop :=
  Recovery.CircuitCostClass xoroshiroSystem xoroshiroModel

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes,
powers of two `2^39` / `2^38`, and fractional exponents `2^37.11134` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
public structure JohnSeedBound (UFast : UnrankerClass) (B : ℝ) : Prop where
  exists_guess : Recovery.RecoveryBound From2NextLongs (PrunedCircuitIRFast UFast) B
  not_secure_triple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε
  not_secure_quadruple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε

/-- Xoroshiro state recovery in at most `B` guesses within the gate budget `maxGates`. -/
@[expose] public def XoroshiroSeedTheorem (maxGates : Nat) (B : ℝ) : Prop :=
  Recovery.SeedRecoveryTheorem SeedPair TwoOutputs From2NextLongs XoroshiroCostClass maxGates B
