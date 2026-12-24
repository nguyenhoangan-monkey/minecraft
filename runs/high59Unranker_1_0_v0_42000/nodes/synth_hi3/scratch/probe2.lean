import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @BitVec.getLsbD_of_ge
#check @BitVec.getLsbD_ge
#check @BitVec.toNat_lt_twoPow_of_le
#check @BitVec.isLt
#check @Nat.testBit_eq_decide_div_mod_eq
#check @BitVec.ofNat_eq_ofNat
-- hi_add_kGolden_split shape
#check ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59),
    x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
    S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
    (x0 ^^^ v0World δ) + kGolden =
      (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28)))
-- hi_xorshift30_split shape
#check ∀ (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6),
    (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
        ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
      (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
        ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<< 28)
-- s9 shape (verbatim parent)
#check ∀ {w m s : ℕ} (M : BitVec w) (Y : BitVec m) (hsm : s + m = w) (i : ℕ),
    (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s)
-- s10 shape (verbatim parent)
#check ∀ {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w),
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s
-- constants used in the arithmetic proof
#check (kGolden.toNat = 0x9e3779b97f4a7c15 : Prop)
#check (kGolden.extractLsb' 58 6 = 39#6 : Prop)
