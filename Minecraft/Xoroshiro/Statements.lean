module

public import Minecraft.Recovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.Model

open scoped NNReal

/--
No 39-bit mask solves `xoroshiroSystem`. Combined with `xoroshiroMaskSufficiency`,
this proves that *no* set of ≤ 39 arbitrary GF(2)-linear equations can solve the
carry system without nonlinear pruning. (Not on the critical path to the John Seed Theorems.)
-/
public def static_wall_conjecture : Prop :=
  ¬ SolvesNamedMask xoroshiroSystem 39 ∧
  ∀ (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ 39 → ¬ SolvesLCS xoroshiroSystem G

@[expose] public def XoroshiroCostClass : Recovery.DecoderCostClass SeedPair TwoOutputs :=
  Recovery.UnrankerCost PrunedCircuitIRFast

@[expose] public def XoroshiroSeedTheorem (maxGates : Nat) (B : ℝ) : Prop :=
  Recovery.SeedRecoveryTheorem SeedPair TwoOutputs From2NextLongs XoroshiroCostClass maxGates B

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
