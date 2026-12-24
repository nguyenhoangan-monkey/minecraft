import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @Synthesis.family
#check @Synthesis.binary
#check @Synthesis.gate
#check @Synthesis.of_mem
#check @Synthesis.mono
#check @gf2Interp
#check @Gf2Op.xor
#check @synthesis_xor
#check @BitVec.getLsbD_xor
#check @Finset.sum_const
#check @Fintype.card_fin
#check (gf2Interp Gf2Op.xor ![true, false])
