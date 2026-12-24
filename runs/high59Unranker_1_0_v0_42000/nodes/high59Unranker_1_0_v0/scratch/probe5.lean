import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

#check @BitVec.msb_eq_decide
#check @BitVec.testBit_toNat

theorem test_a (r1 r2 : u64) :
    (((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
        ((r2 >>> 32).truncate 32).signExtend 64) ||| 1).extractLsb' 1 59 =
      (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++
        r2.extractLsb' 33 31 := by
  have hor : ∀ J : u64, (J ||| 1).extractLsb' 1 59 = J.extractLsb' 1 59 := by
    intro J
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi]
  rw [hor]
  apply BitVec.eq_of_toNat_eq
  have h1 := r1.isLt
  have h2 := r2.isLt
  have h63 : (r2.getLsbD 63).toNat = r2.toNat / 2 ^ 63 % 2 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (r2.toNat / 2 ^ 63) with h | h <;> rw [h] <;> rfl
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofBool, h63,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  split_ifs <;> simp_all <;> omega
