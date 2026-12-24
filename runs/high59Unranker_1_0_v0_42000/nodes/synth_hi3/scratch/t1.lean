import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

theorem t_h1a (x0 : u64) (δ : BitVec 2) (hpin : x0.extractLsb' 28 2 = 0) :
    x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
      (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
  have h28 : x0.getLsbD 28 = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 0) hpin
    simpa using this
  have h29 : x0.getLsbD 29 = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 1) hpin
    simpa using this
  have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases hA : i < 28
  · simp [hA, show i < 58 by omega, show i < 30 by omega, hδ (i - 28 + 0) (by omega)]
  · by_cases hB : i < 30
    · have : i = 28 ∨ i = 29 := by omega
      rcases this with rfl | rfl
      · simp [h28]
      · simp [h29]
    · by_cases hC : i < 58
      · simp [hA, hB, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show 30 + (i - 30) = i by omega, show i - 30 < 28 by omega]
      · simp [hA, hB, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show i - 58 < 64 by omega, show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]

theorem t_h1b (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (hδ : δ ≠ 0) (S : BitVec 59)
    (hS : S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59) :
    (H6 ++ (M ++ (δ ++ L))) + kGolden =
      ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  have hm := M.isLt
  have hl := L.isLt
  have hh := H6.isLt
  have hSn : S.toNat = (M.toNat + 148760293 + 1) * 2 ^ 30 + (L.toNat + 256539669) := by
    rw [hS]
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_append, kGolden,
      BitVec.toNat_ofNat]
    rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  have h58 : (S.getLsbD 58).toNat = S.toNat / 2 ^ 58 % 2 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (S.toNat / 2 ^ 58) with h | h <;> rw [h] <;> rfl
  have hδ3 : δ = 1 ∨ δ = 2 ∨ δ = 3 := by
    revert hδ; revert δ; decide
  apply BitVec.eq_of_toNat_eq
  rcases hδ3 with rfl | rfl | rfl <;>
  · simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_append, kGolden,
      BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofBool, h58,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_sub]
    rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    sorry
