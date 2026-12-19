module

public import Minecraft.Xoroshiro.StateRecovery.Model

namespace JohnSeedBound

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
