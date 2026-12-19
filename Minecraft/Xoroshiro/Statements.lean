module

public import Minecraft.Recovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

public theorem JohnSeedBound.mono {UFast : UnrankerClass TwoOutputs} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := h.exists_guess.mono hle
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))

@[expose] public def XoroshiroSeedTheorem (maxGates : Nat) (B : ℝ) : Prop :=
  SeedRecoveryTheorem SeedPair TwoOutputs From2NextLongs XoroshiroCostClass maxGates B
