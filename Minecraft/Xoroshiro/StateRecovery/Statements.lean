module

public import Minecraft.Xoroshiro.StateRecovery.Definition
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open NNReal

/--
No 39-bit mask solves `xoroshiroSystem`. Combined with `xoroshiroMaskSufficiency`,
this proves that *no* set of ≤ 39 arbitrary GF(2)-linear equations can solve the
carry system without nonlinear pruning. (Not on the critical path to the John Seed Theorems.)
-/
public def static_wall_conjecture : Prop :=
  ¬ SolvesNamedMask xoroshiroSystem 39 ∧
  ∀ (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ 39 → ¬ SolvesLCS xoroshiroSystem G

@[expose] public def ConcreteCostClass
    (ConcreteUFast : UnrankerClass) (maxGates : Nat) : Prop :=
  AllowsRawUnrank ConcreteUFast ∧
  ∀ (N k : Nat) (spec : AffineLUTSpec N k),
    spec.gateCost ≤ maxGates → ConcreteUFast N k spec.eval

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes,
powers of two `2^39` / `2^38`, and fractional exponents `2^37.11134` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
public structure JohnSeedBound (UFast : UnrankerClass) (B : ℝ) : Prop where
  exists_guess : ∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ B ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N
  not_secure_triple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε
  not_secure_quadruple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε

public theorem JohnSeedBound.mono {UFast : UnrankerClass} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := let ⟨N, hpos, hN, hg⟩ := h.exists_guess; ⟨N, hpos, hN.trans hle, hg⟩
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
