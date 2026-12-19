module

public import Minecraft.Recovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.Model

/-!
# Xoroshiro seed-recovery statements

The xoroshiro instance of `SeedRecoveryTheorem`: the map is `From2NextLongs`,
and decoders are checked circuits of `xoroshiroSystem` behind a cheap unranker.
-/

open scoped NNReal

/-- Xoroshiro decoders: a cheap unranker feeding a checked circuit of `xoroshiroSystem`. -/
public abbrev XoroshiroCostClass : perGuessCostClass SeedPair TwoOutputs → Nat → Prop :=
  CircuitCostClass xoroshiroSystem xoroshiroModel

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes,
powers of two `2^39` / `2^38`, and fractional exponents `2^37.11134` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
public structure JohnSeedBound (UFast : UnrankerClass TwoOutputs) (B : ℝ) : Prop where
  exists_guess : RecoveryBound From2NextLongs
      (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) B
  not_secure_triple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast)
            next64TripleGen firstTwoOfThree) ε
  not_secure_quadruple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast)
            next64QuadrupleGen firstTwoOfFour) ε

/-- Xoroshiro state recovery in at most `B` guesses within the gate budget `maxGates`. -/
@[expose] public def XoroshiroSeedTheorem (maxGates : Nat) (B : ℝ) : Prop :=
  SeedRecoveryTheorem SeedPair TwoOutputs From2NextLongs XoroshiroCostClass maxGates B
