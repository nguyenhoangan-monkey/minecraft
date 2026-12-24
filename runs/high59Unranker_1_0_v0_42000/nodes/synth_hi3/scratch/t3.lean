import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

theorem t_h1b (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (hδ : δ ≠ 0) (S : BitVec 59)
    (hS : S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59) :
    (H6 ++ (M ++ (δ ++ L))) + kGolden =
      ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  have happ : ∀ {a b : ℕ} (x : BitVec a) (y : BitVec b),
      (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    intro a b x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have hG : kGolden.toNat = 11400714819323198485 := rfl
  have hG58 : (kGolden.setWidth 58).toNat = 148760293 * 2 ^ 30 + 3 * 2 ^ 28 + 256539669 := by
    rw [BitVec.toNat_setWidth]
    rfl
  have hG6 : (kGolden.extractLsb' 58 6).toNat = 39 := rfl
  have h1 : (1#2).toNat = 1 := rfl
  have h1' : (1 : BitVec 2).toNat = 1 := rfl
  have hm := M.isLt
  have hl := L.isLt
  have hh := H6.isLt
  have hd := δ.isLt
  have hd0 : δ.toNat ≠ 0 := fun h => hδ (BitVec.eq_of_toNat_eq h)
  -- low carry `c0` out of bits `0..27`, and the carry `s58` out of bits `30..57`
  obtain ⟨c0, t, hc0, ht, hlt⟩ : ∃ c0 t, c0 ≤ 1 ∧ t < 2 ^ 28 ∧
      L.toNat + 256539669 = c0 * 2 ^ 28 + t :=
    ⟨(L.toNat + 256539669) / 2 ^ 28, (L.toNat + 256539669) % 2 ^ 28, by omega, by omega,
      by omega⟩
  obtain ⟨s58, u, hs58, hu, hmu⟩ : ∃ s58 u, s58 ≤ 1 ∧ u < 2 ^ 28 ∧
      M.toNat + 148760293 + 1 = s58 * 2 ^ 28 + u :=
    ⟨(M.toNat + 148760293 + 1) / 2 ^ 28, (M.toNat + 148760293 + 1) % 2 ^ 28, by omega, by omega,
      by omega⟩
  have hSn : S.toNat = s58 * 2 ^ 58 + u * 2 ^ 30 + c0 * 2 ^ 28 + t := by
    rw [hS, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hG58, happ, happ, h1]
    omega
  have hF0 : S.toNat % 2 ^ 28 = t := by rw [hSn]; omega
  have hF28 : S.toNat / 2 ^ 28 % 2 ^ 2 = c0 := by rw [hSn]; omega
  have hF30 : S.toNat / 2 ^ 30 % 2 ^ 28 = u := by rw [hSn]; omega
  have hF58 : S.toNat / 2 ^ 58 % 2 = s58 := by rw [hSn]; omega
  have h58 : (S.getLsbD 58).toNat = s58 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hF58]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs58 with h | h <;> subst h <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hG, happ, happ, happ, happ, happ, happ, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h58, hG6, BitVec.toNat_add,
    BitVec.toNat_sub, h1', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, hF0, hF28, hF30]
  omega
