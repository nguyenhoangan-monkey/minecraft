module

public import Minecraft.Xoroshiro.StateRecovery.Definition
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Minecraft.Xoroshiro.Statements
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

public theorem JohnSeedBound.mono {UFast : UnrankerClass TwoOutputs} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := h.exists_guess.mono hle
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
