module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.Pruning
import Minecraft.Xoroshiro.StateRecovery.Unranker
import Minecraft.Xoroshiro.StateRecovery.Counterexamples
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

open scoped NNReal


public theorem john_seed_theorem {maxGates : Nat} {B : ℝ}
    (h : JohnSeedBound (ConcreteUFast TwoOutputs maxGates) B) :
    ∃ UFast : UnrankerClass TwoOutputs,
      ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B :=
  ⟨ConcreteUFast TwoOutputs maxGates, concreteCostClass TwoOutputs maxGates, h⟩

namespace JohnSeedBound

lemma of_unranker {maxGates N : Nat} [NeZero N]
    (h : ∃ U : VerifiedUnranker From2NextLongs tetraWitness N, ConcreteUFast TwoOutputs maxGates N 40 U.unrank) :
    JohnSeedBound (ConcreteUFast TwoOutputs maxGates) (N : ℝ) :=
  let ⟨U, hfast⟩ := h
  let ⟨hGuess, hAdv3, hAdv4⟩ := generalPrunedHook (ConcreteUFast TwoOutputs maxGates) N 40
    tetraCirc tetraCirc_check tetraCirc_guesses_len U hfast
  ⟨.of_haveToGuessXTimes hGuess, hAdv3, hAdv4⟩

/-! ## Certified `(maxGates, N)` Decompositions -/

public lemma tri3 : JohnSeedBound (ConcreteUFast TwoOutputs 16) ((27 * 2 ^ 34 : Nat) : ℝ) :=
  have : NeZero (27 * 2 ^ 34) := ⟨by decide⟩
  of_unranker exists_unranker_tri3

public lemma coupled14 : JohnSeedBound (ConcreteUFast TwoOutputs 32) ((3969 * 2 ^ 26 : Nat) : ℝ) :=
  have : NeZero (3969 * 2 ^ 26) := ⟨by decide⟩
  of_unranker exists_unranker_coupled14

public lemma coupled18 : JohnSeedBound (ConcreteUFast TwoOutputs 64) ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) :=
  have : NeZero (27 * 1311 * 2 ^ 22) := ⟨by decide⟩
  of_unranker exists_unranker_coupled18

set_option exponentiation.threshold 50000 in
public lemma tetraN148_le_two_rpow : ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) ≤ (2 : ℝ) ^ (37.11134 : ℝ) := by
  have h1 : (35397 : ℝ) ^ (2919 : ℝ) ≤ ((2 : ℝ) ^ ((44110 : ℝ) / 2919)) ^ (2919 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
    exact_mod_cast (by decide : 35397 ^ 2919 ≤ 2 ^ 44110)
  have h2 : (35397 : ℝ) ≤ (2 : ℝ) ^ (15.11134 : ℝ) :=
    ((Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)).mp h1).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  calc ((27 * 1311 * 2 ^ 22 : Nat) : ℝ)
      = (35397 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ (15.11134 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (37.11134 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num

end JohnSeedBound
