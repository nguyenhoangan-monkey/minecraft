module

public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.AntiCheat
public import Minecraft.Xoroshiro.Is39Bits.Unranker
import Minecraft.Xoroshiro.Is39Bits.Pruning
import all Minecraft.Xoroshiro.Is39Bits.Definition
import all Minecraft.Xoroshiro.Is39Bits.Unranker
import all Minecraft.Xoroshiro.Is39Bits.Tetrahedron

open scoped NNReal

theorem tetra_sub_2pow128_gt_inv_2pow40 :
    (((2 ^ 40 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < (tetraN : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ := by
  unfold tetraN
  norm_num

public theorem grandConjectureTight :
    GrandConjecture_Tight (ConcreteUFast tetraMaxGates) tetraN := by
  have : NeZero tetraN := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) tetraN 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker ⟨tetraUnrankSpec, by decide, rfl⟩
  exact ⟨by decide, by decide, hGuess, hAdv3⟩

public theorem grandConjectureSub2pow40 :
    GrandConjecture_Sub2pow40 (ConcreteUFast tetraMaxGates) := by
  have : NeZero tetraN := ⟨by decide⟩
  obtain ⟨hGuess, _, hAdv4⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) tetraN 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker ⟨tetraUnrankSpec, by decide, rfl⟩
  refine ⟨⟨tetraN, by decide, by decide, hGuess⟩, ?_⟩
  exact hAdv4 ((2 ^ 40 : ℝ≥0)⁻¹) tetra_sub_2pow128_gt_inv_2pow40

public theorem grandConjecture2pow39 :
    GrandConjecture_2pow39 (ConcreteUFast tetraMaxGates) := by
  have : NeZero (2 ^ 39) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates) (2 ^ 39) 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker2pow39 ⟨tetraUnrank2pow39Spec, by decide, rfl⟩
  exact ⟨hGuess, hAdv3⟩

public theorem exists_grandConjecture_sub2pow40 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      GrandConjecture_Sub2pow40 UFast :=
  ⟨ConcreteUFast tetraMaxGates, concreteCostClass tetraMaxGates, grandConjectureSub2pow40⟩

public theorem exists_grandConjecture_2pow39 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      GrandConjecture_2pow39 UFast :=
  ⟨ConcreteUFast tetraMaxGates, concreteCostClass tetraMaxGates, grandConjecture2pow39⟩

public theorem exists_grandConjecture_tight :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      GrandConjecture_Tight UFast N :=
  ⟨ConcreteUFast tetraMaxGates, tetraN, concreteCostClass tetraMaxGates, grandConjectureTight⟩

public theorem grandConjecture2pow38 :
    GrandConjecture_2pow38 (ConcreteUFast tetraMaxGates38) := by
  have : NeZero (2 ^ 38) := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates38) (2 ^ 38) 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker2pow38 ⟨tetraUnrank2pow38Spec, by decide, rfl⟩
  exact ⟨hGuess, hAdv3⟩

public theorem exists_grandConjecture_2pow38 :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      GrandConjecture_2pow38 UFast :=
  ⟨ConcreteUFast tetraMaxGates38, concreteCostClass tetraMaxGates38, grandConjecture2pow38⟩

public theorem grandConjectureTight38 :
    GrandConjecture_Tight (ConcreteUFast tetraMaxGates38) tetraN38 := by
  have : NeZero tetraN38 := ⟨by decide⟩
  obtain ⟨hGuess, hAdv3, _⟩ :=
    generalPrunedHook (ConcreteUFast tetraMaxGates38) tetraN38 40 tetraCirc tetraCirc_check
      tetraCirc_guesses_len tetraUnranker38 ⟨tetraUnrank38Spec, by decide, rfl⟩
  exact ⟨by decide, by decide, hGuess, hAdv3⟩

public theorem exists_grandConjecture_tight38 :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      GrandConjecture_Tight UFast N :=
  ⟨ConcreteUFast tetraMaxGates38, tetraN38, concreteCostClass tetraMaxGates38,
    grandConjectureTight38⟩
