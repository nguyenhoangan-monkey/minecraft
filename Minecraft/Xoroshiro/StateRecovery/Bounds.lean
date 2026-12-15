module

public import Minecraft.Xoroshiro.StateRecovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import Minecraft.Xoroshiro.StateRecovery.Pruning
import all Minecraft.Xoroshiro.StateRecovery.Unranker
import all Minecraft.Xoroshiro.StateRecovery.CounterExamples
import all Minecraft.Xoroshiro.StateRecovery.Tetrahedron

open scoped NNReal

namespace JohnSeedBound

theorem of_unranker {maxGates N : Nat} [NeZero N]
    (U : VerifiedUnranker tetraWitness N)
    (spec : AffineLUTSpec N 40)
    (hcost : spec.gateCost ≤ maxGates) (heval : U.unrank = spec.eval) :
    JohnSeedBound (ConcreteUFast maxGates) (N : ℝ) :=
  let ⟨hGuess, hAdv3, hAdv4⟩ := generalPrunedHook (ConcreteUFast maxGates) N 40
    tetraCirc tetraCirc_check tetraCirc_guesses_len U ⟨spec, hcost, heval⟩
  ⟨⟨N, Nat.pos_of_ne_zero (NeZero.ne N), le_rfl, hGuess⟩, hAdv3, hAdv4⟩

public theorem exists_concrete {maxGates : Nat} {B : ℝ}
    (h : JohnSeedBound (ConcreteUFast maxGates) B) :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B :=
  ⟨ConcreteUFast maxGates, concreteCostClass maxGates, h⟩

/-! ## Pareto Frontier: Certified `(maxGates, N)` Tiers -/

public theorem tier1 : JohnSeedBound (ConcreteUFast tetraMaxGates) tetraN :=
  have : NeZero tetraN := ⟨by decide⟩
  of_unranker tetraUnranker tetraUnrankSpec (by decide) rfl

public theorem tier2 : JohnSeedBound (ConcreteUFast tetraMaxGates38) tetraN38 :=
  have : NeZero tetraN38 := ⟨by decide⟩
  of_unranker tetraUnranker38 tetraUnrank38Spec (by decide) rfl

public theorem tier3 : JohnSeedBound (ConcreteUFast tetraMaxGates148) tetraN148 :=
  have : NeZero tetraN148 := ⟨by decide⟩
  of_unranker tetraUnranker148 tetraUnrank148Spec (by decide) rfl

/-! ## Headline Corollaries via Monotonicity -/

public theorem sub2pow40 :
    Hypothesis_Sub2pow40 From2NextLongs (PrunedCircuitIRFast (ConcreteUFast tetraMaxGates)) ∧
    Next64Twice_2pow40_sub1 next64QuadrupleGen (PrunedCircuitIRFast (ConcreteUFast tetraMaxGates)) :=
  tier1.toSub2pow40 (by unfold tetraN; norm_num) (by unfold tetraN; norm_num)

public theorem bound_2pow39 : JohnSeedBound (ConcreteUFast tetraMaxGates) (2 ^ 39) :=
  tier1.mono (by unfold tetraN; positivity) (by unfold tetraN; norm_num)

public theorem bound_2pow38 : JohnSeedBound (ConcreteUFast tetraMaxGates38) (2 ^ 38) :=
  tier2.mono (by unfold tetraN38; positivity) (by unfold tetraN38; norm_num)

set_option exponentiation.threshold 50000 in
theorem tetraN148_le_two_rpow : (tetraN148 : ℝ) ≤ (2 : ℝ) ^ (37.11134 : ℝ) := by
  have h1 : (35397 : ℝ) ^ (2919 : ℝ) ≤ ((2 : ℝ) ^ ((44110 : ℝ) / 2919)) ^ (2919 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
    exact_mod_cast (by decide : 35397 ^ 2919 ≤ 2 ^ 44110)
  have h2 : (35397 : ℝ) ≤ (2 : ℝ) ^ (15.11134 : ℝ) :=
    ((Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)).mp h1).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  calc (tetraN148 : ℝ)
      = (35397 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by unfold tetraN148; norm_num
    _ ≤ (2 : ℝ) ^ (15.11134 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (37.11134 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num

public theorem almost37 :
    JohnSeedBound (ConcreteUFast tetraMaxGates148) ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  tier3.mono (by unfold tetraN148; positivity) tetraN148_le_two_rpow

end JohnSeedBound
