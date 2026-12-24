import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @BitVec.add_eq_or_of_and_eq_zero
#check @BitVec.add_mul
#check @BitVec.mul_add
#check @BitVec.ofBool_false
#check @BitVec.setWidth_zero
#check @BitVec.toNat_append
#check @BitVec.getLsbD_append
#check @BitVec.extractLsb'_toNat
#check @BitVec.toNat_setWidth
#check @BitVec.toNat_sub
#check @BitVec.toNat_ofBool
#check @BitVec.getLsbD_ushiftRight
#check @BitVec.getLsbD_shiftLeft
#check @BitVec.getLsbD_extractLsb'
#check @BitVec.getLsbD_setWidth
#check @BitVec.getLsbD_xor
#check @BitVec.getLsbD_and
#check @BitVec.getLsbD_zero
#check @BitVec.getLsbD_ofNat
#check @BitVec.testBit_toNat
#check @Nat.shiftLeft_add_eq_or_of_lt
#check @BitVec.eq_of_toNat_eq
#check @BitVec.toNat_add
#check @BitVec.toNat_mul
#check @BitVec.add_zero
#check @BitVec.toNat_eq
#check @BitVec.getLsbD_ofBool
-- does `++` have the same precedence as `+`?  (expect: BitVec 8, i.e. `(a + b) ++ c`)
#check fun (a b : BitVec 4) (c : BitVec 4) => a + b ++ c
-- `^^^` binds looser than `++`  (expect BitVec 6 on both sides)
#check fun (s : BitVec 4) (x : BitVec 2) (h : BitVec 6) => s ++ x ^^^ h
-- shape of hi_firstProduct_eq
#check ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64),
    x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
    S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
    BM = (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++
          (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1 →
    ((((x0 ^^^ v0World δ) + kGolden) ^^^ (((x0 ^^^ v0World δ) + kGolden) >>> 30)) * kMix1 =
      (BM.extractLsb' 28 36 +
          ((((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
                (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
              (0#24 ++ ((S.extractLsb' 30 4 ++ (S.extractLsb' 28 2 + (δ - 1))) ^^^
                ((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
                  (BitVec.ofBool (S.getLsbD 58)).setWidth 6)))) * kMix1.setWidth 36)) ++
        BM.extractLsb' 0 28)
-- shape of synth_mixTail with `wordBits` unfolded
#check ∀ {n : ℕ} (B : (Fin n → Bool) → u64),
    Synthesis gf2Interp
      ((Set.range fun i : Fin 64 => fun x => (B x).getLsbD i) ∪ {fun _ => false, fun _ => true})
      (Set.range fun i : Fin 64 => fun x =>
        (((B x ^^^ (B x >>> 27)) * kMix2) ^^^ (((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)).getLsbD i)
      3577
-- mixTail is definitionally the tail of mix64
#check fun (y : u64) => (rfl : mix64 y = (((y ^^^ (y >>> 30)) * kMix1) ^^^
    (((y ^^^ (y >>> 30)) * kMix1) >>> 27)) * kMix2 ^^^ ((((y ^^^ (y >>> 30)) * kMix1) ^^^
    (((y ^^^ (y >>> 30)) * kMix1) >>> 27)) * kMix2) >>> 31)
-- synth_adc shape with wordBits unfolded
#check ∀ {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool),
    Synthesis gf2Interp ((Set.range fun i : Fin w => fun x => (A x).getLsbD i) ∪
      (Set.range fun i : Fin w => fun x => (B x).getLsbD i) ∪ {cin})
      (Set.range fun i : Fin w => fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD i)
      (5 * w)
-- hK for the three instances, as closed terms
#check ((List.foldl (fun acc p => acc + ((1#64) <<< p)) ((1#64) <<< 0) [11,16,18,24,29,32,43,46]) -
  (List.foldl (fun acc p => acc + ((1#64) <<< p)) ((1#64) <<< 3) [6,9,13,21,26,34,36,39,51,53,55,62]) = kMix1 : Prop)
#check (((List.foldl (fun acc p => acc + ((1#36) <<< p)) ((1#36) <<< 0) [11,16,18,24,29,32]) -
  (List.foldl (fun acc p => acc + ((1#36) <<< p)) ((1#36) <<< 3) [6,9,13,21,26,34]) = kMix1.setWidth 36) : Prop)
