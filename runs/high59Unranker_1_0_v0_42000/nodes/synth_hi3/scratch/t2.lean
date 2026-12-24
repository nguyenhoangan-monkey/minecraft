import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

theorem t_h1a (x0 : u64) (δ : BitVec 2) (hpin : x0.extractLsb' 28 2 = 0) :
    x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
      (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
  have h28 : x0[28] = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 0) hpin
    simpa using this
  have h29 : x0[29] = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 1) hpin
    simpa using this
  have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases hA : i < 28
  · simp [hA, show i < 58 by omega, show i < 30 by omega]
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

example (δ : BitVec 2) (hδ : δ ≠ 0) : δ = 1 ∨ δ = 2 ∨ δ = 3 := by
  revert hδ; revert δ; decide

example (M L : BitVec 28) (S : BitVec 59)
    (hS : S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59) :
    S.toNat = (M.toNat + 148760293 + 1) * 2 ^ 30 + (L.toNat + 256539669) := by
  have hm := M.isLt
  have hl := L.isLt
  rw [hS]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_append, kGolden,
    BitVec.toNat_ofNat]
  trace_state
  sorry
