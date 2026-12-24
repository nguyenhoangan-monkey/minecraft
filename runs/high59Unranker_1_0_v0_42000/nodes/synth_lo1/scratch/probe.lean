import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @BitVec.ofBool_false
#check @BitVec.setWidth_zero
#check @BitVec.add_zero
#check @BitVec.getLsbD_append
#check @BitVec.getLsbD_extractLsb'
#check @BitVec.getLsbD_ushiftRight
#check @BitVec.getLsbD_of_ge
#check @BitVec.getLsbD_xor
#check @Synthesis.comp
#check @Synthesis.mono
#check @Synthesis.trans
#check (kMix1.setWidth 6 : BitVec 6)
#check (kMix2.setWidth 33 : BitVec 33)
#check fun (a : BitVec 6) (b : BitVec 21) (c : BitVec 6) => (a ++ b ++ c : BitVec 33)
#check fun (a : BitVec 33) (b : BitVec 31) => (a ++ b : BitVec 64)
