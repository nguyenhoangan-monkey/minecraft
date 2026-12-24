import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

#check @BitVec.extractLsb'_toNat
#check @Nat.shiftLeft_add_eq_or_of_lt
#check @BitVec.toNat_shiftLeft
#check @BitVec.toNat_setWidth
#check @BitVec.truncate_eq_setWidth
#check @BitVec.toNat_sub
#check @Nat.shiftRight_eq_div_pow
#check @Nat.shiftLeft_eq
#check @BitVec.getLsbD_ofNat
#check @BitVec.getLsbD_one

-- (b) the low/high split, bitwise
example (B o : u64) (x : BitVec 59) (hB0 : B.getLsbD 0 = true) :
    (B <<< 4 ^^^ worldOf o x == o) = (B.extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59) := by
  have hW : ∀ i, i < 64 → (worldOf o x).getLsbD i =
      if i < 5 then (o.getLsbD i ^^ decide (i = 4)) else x.getLsbD (i - 5) := by
    intro i hi
    by_cases h5 : i < 5
    · rw [if_pos h5]
      exact worldOf_getLsbD_low o x h5
    · rw [if_neg h5]
      simp [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h5, hi,
        show i - 5 < 59 by omega]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun v : u64 => v.getLsbD (5 + j)) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW (5 + j) (by omega),
      show ¬ 5 + j < 5 by omega, show 5 + j < 64 by omega, show ¬ 5 + j < 4 by omega,
      show 5 + j - 4 = 1 + j by omega, show 5 + j - 5 = j by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and, if_false] at hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
    rw [← hb]
    generalize B.getLsbD (1 + j) = a
    generalize x.getLsbD j = b
    cases a <;> cases b <;> rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW i hi, hi, decide_true,
      Bool.true_and]
    by_cases h4 : i < 4
    · simp [h4, show i < 5 by omega, show i ≠ 4 by omega]
    · by_cases h5 : i < 5
      · have hi4 : i = 4 := by omega
        subst hi4
        simp [hB0]
      · have hb := congrArg (fun v : BitVec 59 => v.getLsbD (i - 5)) h
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, show i - 5 < 59 by omega,
          decide_true, Bool.true_and, show 1 + (i - 5) = i - 4 by omega,
          show 5 + (i - 5) = i by omega] at hb
        simp only [h4, h5, decide_false, Bool.not_false, Bool.true_and, if_false, hb]
        generalize x.getLsbD (i - 5) = a
        generalize o.getLsbD i = b
        cases a <;> cases b <;> rfl
