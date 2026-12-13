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

public theorem john_seed_theoremTight :
    JohnSeedTheorem_Tight (ConcreteUFast tetraMaxGates) tetraN := by
  have : NeZero tetraN := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) tetraN 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker ⟨tetraUnrankSpec, by decide, rfl⟩
  exact ⟨by decide, by decide, hGuess, hAdv3⟩

public theorem john_seed_theoremSub2pow40 :
    JohnSeedTheorem_Sub2pow40 (ConcreteUFast tetraMaxGates) := by
  have : NeZero tetraN := ⟨by decide⟩
  obtain ⟨hGuess, _, hAdv4⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) tetraN 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker ⟨tetraUnrankSpec, by decide, rfl⟩
  refine ⟨⟨tetraN, by decide, by decide, hGuess⟩, ?_⟩
  exact hAdv4 ((2 ^ 40 : ℝ≥0)⁻¹) tetra_sub_2pow128_gt_inv_2pow40

public theorem john_seed_theorem2pow39 :
    JohnSeedTheorem_2pow39 (ConcreteUFast tetraMaxGates) := by
  have : NeZero (2 ^ 39) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) (2 ^ 39) 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker2pow39 ⟨tetraUnrank2pow39Spec, by decide, rfl⟩
  exact ⟨hGuess, hAdv3⟩

public theorem exists_john_seed_theorem_sub2pow40 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_Sub2pow40 UFast :=
  ⟨ConcreteUFast tetraMaxGates, concreteCostClass tetraMaxGates, john_seed_theoremSub2pow40⟩

public theorem exists_john_seed_theorem_2pow39 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_2pow39 UFast :=
  ⟨ConcreteUFast tetraMaxGates, concreteCostClass tetraMaxGates, john_seed_theorem2pow39⟩

public theorem exists_john_seed_theorem_tight :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_Tight UFast N :=
  ⟨ConcreteUFast tetraMaxGates, tetraN, concreteCostClass tetraMaxGates, john_seed_theoremTight⟩

public theorem john_seed_theorem2pow38 :
    JohnSeedTheorem_2pow38 (ConcreteUFast tetraMaxGates38) := by
  have : NeZero (2 ^ 38) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates38) (2 ^ 38) 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker2pow38 ⟨tetraUnrank2pow38Spec, by decide, rfl⟩
  exact ⟨hGuess, hAdv3⟩

public theorem exists_john_seed_theorem_2pow38 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedTheorem_2pow38 UFast :=
  ⟨ConcreteUFast tetraMaxGates38, concreteCostClass tetraMaxGates38, john_seed_theorem2pow38⟩

public theorem john_seed_theoremTight38 :
    JohnSeedTheorem_Tight (ConcreteUFast tetraMaxGates38) tetraN38 := by
  have : NeZero tetraN38 := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates38) tetraN38 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker38 ⟨tetraUnrank38Spec, by decide, rfl⟩
  exact ⟨by decide, by decide, hGuess, hAdv3⟩

public theorem exists_john_seed_theorem_tight38 :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedTheorem_Tight UFast N :=
  ⟨ConcreteUFast tetraMaxGates38, tetraN38, concreteCostClass tetraMaxGates38,
    john_seed_theoremTight38⟩

set_option exponentiation.threshold 50000 in
theorem tetraN148_le_two_rpow : (tetraN148 : ℝ) ≤ (2 : ℝ) ^ (37.11134 : ℝ) := by
  have h1 : (35397 : ℝ) ^ (2919 : ℕ) ≤ (2 : ℝ) ^ (44110 : ℕ) := by
    exact_mod_cast (by decide : 35397 ^ 2919 ≤ 2 ^ 44110)
  have h2 : (35397 : ℝ) ≤ (2 : ℝ) ^ ((44110 : ℝ) / 2919) := by
    have hpos : (0 : ℝ) < 2919 := by norm_num
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hpos]
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hpos)]
    simpa [Real.rpow_natCast] using h1
  have h3 : (2 : ℝ) ^ ((44110 : ℝ) / 2919) ≤ (2 : ℝ) ^ (15.11134 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (35397 : ℝ) ≤ (2 : ℝ) ^ (15.11134 : ℝ) := h2.trans h3
  calc (tetraN148 : ℝ)
      = (35397 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by unfold tetraN148; norm_num
    _ ≤ (2 : ℝ) ^ (15.11134 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (15.11134 + 22 : ℝ) := by rw [← Real.rpow_add (by positivity)]
    _ = (2 : ℝ) ^ (37.11134 : ℝ) := by norm_num

public theorem john_seed_theoremAlmost37 :
    JohnSeedTheorem_2powAlmost37 (ConcreteUFast tetraMaxGates148) := by
  have : NeZero tetraN148 := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, hAdv4⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates148) tetraN148 40 tetraCirc
      tetraCirc_check tetraCirc_guesses_len tetraUnranker148
      ⟨tetraUnrank148Spec, by decide, rfl⟩
  have hinv : ((2 : ℝ) ^ (37.11134 : ℝ))⁻¹ ≤ (tetraN148 : ℝ)⁻¹ :=
    inv_anti₀ (by unfold tetraN148; positivity) tetraN148_le_two_rpow
  refine ⟨⟨tetraN148, by decide, tetraN148_le_two_rpow, hGuess⟩, ?_, ?_⟩
  · intro ε hε
    exact hAdv3 ε (by linarith)
  · intro ε hε
    exact hAdv4 ε (by linarith)

public theorem exists_JohnSeedTheorem_2powAlmost37 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates148 ∧
      JohnSeedTheorem_2powAlmost37 UFast :=
  ⟨ConcreteUFast tetraMaxGates148, concreteCostClass tetraMaxGates148,
    john_seed_theoremAlmost37⟩
