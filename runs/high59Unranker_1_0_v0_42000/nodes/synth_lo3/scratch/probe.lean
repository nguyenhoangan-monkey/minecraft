import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

-- names that the plan introduces; expected: unknown
#check @mul_append_split
#check @xorShr30_v0World_split
#check @xorShr27_append_split
#check @synth_lo1
#check @synth_adc
#check @synth_mulConst
-- tactic-relevant library names
#check @Nat.add_mod
#check @Nat.mod_lt
#check @Nat.div_eq_of_lt
#check @Nat.two_pow_pos
#check @Nat.pow_dvd_pow
#check @BitVec.isLt
#check @BitVec.toNat_lt_twoPow_of_le
#check @Set.union_subset
#check @Set.subset_union_left
#check @Set.mem_union
-- the per-delta target body with function-valued words
#check fun (n : ℕ) (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) =>
  (fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31) : (Fin n → Bool) → u64)
#check ((1#6 <<< 0) - (1#6 <<< 3) : BitVec 6)
#check (kMix1.setWidth 6 : BitVec 6)
