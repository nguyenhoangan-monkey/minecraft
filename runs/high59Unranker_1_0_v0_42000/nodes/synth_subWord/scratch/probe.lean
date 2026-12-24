import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
open Cslib.Circuits
#check @Synthesis.trans
#check @Synthesis.mono
#check @Synthesis.comp
example (w : ℕ) (a b : BitVec w) : a - b = a + (b ^^^ BitVec.allOnes w) + (BitVec.ofBool true).setWidth w := by
  rw [BitVec.xor_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp
