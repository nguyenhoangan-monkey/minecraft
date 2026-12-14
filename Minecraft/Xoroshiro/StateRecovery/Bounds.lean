module

public import Minecraft.Xoroshiro.StateRecovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.AntiCheat
public import Minecraft.Xoroshiro.StateRecovery.Unranker
public import Minecraft.Xoroshiro.StateRecovery.CounterExamples
import Minecraft.Xoroshiro.StateRecovery.Pruning
import all Minecraft.Xoroshiro.StateRecovery.Definition
import all Minecraft.Xoroshiro.StateRecovery.Unranker
import all Minecraft.Xoroshiro.StateRecovery.CounterExamples
import all Minecraft.Xoroshiro.StateRecovery.Tetrahedron

open scoped NNReal

theorem tetra_sub_2pow128_gt_inv_2pow40 :
    (((2 ^ 40 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < (tetraN : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ := by
  unfold tetraN
  norm_num

private theorem tetra_hook (maxGates N : Nat) [NeZero N]
    (U : VerifiedUnranker tetraWitness N)
    (spec : AffineLUTSpec N 40)
    (hcost : spec.gateCost ≤ maxGates) (heval : U.unrank = spec.eval) :
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast (ConcreteUFast maxGates)) N ∧
    Next64Twice next64TripleGen (PrunedCircuitIRFast (ConcreteUFast maxGates)) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast (ConcreteUFast maxGates)) next64QuadrupleGen proj4to2) ε) :=
  generalPrunedHook (ConcreteUFast maxGates) N 40 tetraCirc tetraCirc_check
    tetraCirc_guesses_len U ⟨spec, hcost, heval⟩

private theorem john_seed_theoremTight_of_unranker (maxGates N : Nat) [NeZero N]
    (hpos : 0 < N) (hlt : N < 2 ^ 40)
    (U : VerifiedUnranker tetraWitness N) (spec : AffineLUTSpec N 40)
    (hcost : spec.gateCost ≤ maxGates) (heval : U.unrank = spec.eval) :
    JohnSeedTheorem_Tight (ConcreteUFast maxGates) N :=
  let ⟨hGuess, hAdv3, _⟩ := tetra_hook maxGates N U spec hcost heval
  ⟨hpos, hlt, hGuess, hAdv3⟩

public theorem john_seed_theoremTight :
    JohnSeedTheorem_Tight (ConcreteUFast tetraMaxGates) tetraN :=
  have : NeZero tetraN := ⟨by decide⟩
  john_seed_theoremTight_of_unranker tetraMaxGates tetraN (by decide) (by decide)
    tetraUnranker tetraUnrankSpec (by decide) rfl

public theorem john_seed_theoremSub2pow40 :
    JohnSeedTheorem_Sub2pow40 (ConcreteUFast tetraMaxGates) := by
  have : NeZero tetraN := ⟨by decide⟩
  obtain ⟨hGuess, _, hAdv4⟩ :=
    tetra_hook tetraMaxGates tetraN tetraUnranker tetraUnrankSpec (by decide) rfl
  exact ⟨⟨tetraN, by decide, by decide, hGuess⟩,
    hAdv4 ((2 ^ 40 : ℝ≥0)⁻¹) tetra_sub_2pow128_gt_inv_2pow40⟩

public theorem john_seed_theorem2pow39 :
    JohnSeedTheorem_2pow39 (ConcreteUFast tetraMaxGates) := by
  have : NeZero (2 ^ 39) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ := tetra_hook tetraMaxGates (2 ^ 39) tetraUnranker2pow39
    tetraUnrank2pow39Spec (by decide) rfl
  exact ⟨hGuess, hAdv3⟩

public theorem john_seed_theorem2pow38 :
    JohnSeedTheorem_2pow38 (ConcreteUFast tetraMaxGates38) := by
  have : NeZero (2 ^ 38) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ := tetra_hook tetraMaxGates38 (2 ^ 38) tetraUnranker2pow38
    tetraUnrank2pow38Spec (by decide) rfl
  exact ⟨hGuess, hAdv3⟩

public theorem john_seed_theoremTight38 :
    JohnSeedTheorem_Tight (ConcreteUFast tetraMaxGates38) tetraN38 :=
  have : NeZero tetraN38 := ⟨by decide⟩
  john_seed_theoremTight_of_unranker tetraMaxGates38 tetraN38 (by decide) (by decide)
    tetraUnranker38 tetraUnrank38Spec (by decide) rfl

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

public theorem john_seed_theoremAlmost37 :
    JohnSeedTheorem_2powAlmost37 (ConcreteUFast tetraMaxGates148) := by
  have : NeZero tetraN148 := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, hAdv4⟩ :=
    tetra_hook tetraMaxGates148 tetraN148 tetraUnranker148
      tetraUnrank148Spec (by decide) rfl
  have hinv : ((2 : ℝ) ^ (37.11134 : ℝ))⁻¹ ≤ (tetraN148 : ℝ)⁻¹ :=
    inv_anti₀ (by unfold tetraN148; positivity) tetraN148_le_two_rpow
  refine ⟨⟨tetraN148, by decide, tetraN148_le_two_rpow, hGuess⟩, ?_, ?_⟩
  · intro ε hε
    exact hAdv3 ε (by linarith)
  · intro ε hε
    exact hAdv4 ε (by linarith)
