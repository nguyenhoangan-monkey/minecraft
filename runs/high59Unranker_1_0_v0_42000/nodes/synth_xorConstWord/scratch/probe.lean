import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
open Cslib.Circuits
#check @Synthesis.family
#check @Synthesis.gate
#check @Synthesis.mono
#check @Synthesis.of_mem
#check @gf2Interp
#check (Gf2Op.xor)
#check @BitVec.getLsbD_xor
#check @Finset.sum_const
#check @Finset.card_fin
#check @Finset.card_univ
#check @Fintype.card_fin
#check (gf2Interp Gf2Op.xor = fun x => x 0 ^^ x 1)
