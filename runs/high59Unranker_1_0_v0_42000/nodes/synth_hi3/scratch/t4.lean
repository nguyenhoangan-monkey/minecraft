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
      · simp [hA, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show i - 58 < 64 by omega, show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]

theorem t_h2 (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6) :
    (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
        ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
      (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
        ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<< 28) := by
  have hX : ∀ j, 2 ≤ j → X28.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge X28 j hj
  have hH : ∀ j, 6 ≤ j → XHi.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge XHi j hj
  have hS : ∀ j, 59 ≤ j → S.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge S j hj
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases hA : i < 28
    · simp [hA, show i < 30 by omega, show i < 34 by omega, show ¬ 30 + i < 30 by omega,
        show 30 + i < 58 by omega, show 30 + i - 30 = i by omega, show i < 58 by omega]
    · by_cases hB : i < 30
      · have : i = 28 ∨ i = 29 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases hC : i < 34
        · have : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · by_cases hD : i < 58
          · simp [hA, hB, hC, hD, show ¬ i - 28 < 6 by omega,
              show i - 28 < 30 by omega, show i - 34 < 24 by omega,
              show 34 + (i - 34) = i by omega, show i - 28 < 64 by omega,
              show i - 30 < 28 by omega, show 30 + (i - 30) = i by omega,
              show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
          · simp [hA, hD, show ¬ i - 28 < 30 by omega, show i - 28 - 30 = i - 58 by omega,
              show i - 28 < 64 by omega, show i - 58 < 6 by omega,
              show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    by_cases hA : i < 28
    · simp [hA]
    · by_cases hC : i < 34
      · simp [hA, hC, show i < 58 by omega, show i < 34 by omega]
      · by_cases hD : i < 58
        · simp [hA, hC, hD, show i - 28 < 36 by omega, show ¬ i - 28 < 6 by omega,
            show i - 28 < 30 by omega, show i - 28 < 64 by omega]
        · simp [hA, hD]

theorem t_s9 {w m s : ℕ} (M : BitVec w) (Y : BitVec m)
    (hsm : s + m = w) (i : ℕ) :
    (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s) := by
  subst hsm
  have hY := Y.isLt
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYs : Y.toNat * 2 ^ s < 2 ^ (s + m) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right hY hpos
  have hL : (M + (Y.setWidth (s + m) <<< s)).toNat =
      (M.toNat + Y.toNat * 2 ^ s) % 2 ^ (s + m) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hY hle), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hYs]
  by_cases h : i < s
  · simp only [h, ↓reduceIte]
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
    have key : ∀ x : ℕ, x.testBit i = (x % 2 ^ s).testBit i := by
      intro x
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    rw [key, key M.toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
      Nat.add_mul_mod_self_right]
  · simp only [h, ↓reduceIte]
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
    have key : ∀ x : ℕ, x.testBit i = (x / 2 ^ s).testBit (i - s) := by
      intro x
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [key, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hpos,
      BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_add_mod]

theorem t_s10 {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w) :
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s := by
  subst hsm
  apply BitVec.eq_of_toNat_eq
  have hh := h.isLt
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmod : ∀ x : ℕ, x % 2 ^ m * 2 ^ s < 2 ^ (s + m) := by
    intro x
    rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos m)) hpos
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hh hle), Nat.mod_mul_mod,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) hle),
    Nat.mul_mod_mod, Nat.mod_eq_of_lt (hmod _),
    show h.toNat * 2 ^ s * K.toNat = h.toNat * K.toNat * 2 ^ s by ring,
    Nat.pow_add, Nat.mul_comm (2 ^ s) (2 ^ m), Nat.mul_mod_mul_right]
