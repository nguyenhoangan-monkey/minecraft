import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @synthesis_xor
#check @synthesis_and
#check @synthesis_mux
#check @synthesis_const
#check @Synthesis.binary
#check @Synthesis.of_mem
#check @Synthesis.of_subset
#check @Synthesis.union
#check @Synthesis.mono
#check @Synthesis.trans
#check @Synthesis.comp
#check @BitVec.getLsbD_xor
#check @BitVec.getLsbD_or
#check @BitVec.getLsbD_shiftLeft
#check @BitVec.getLsbD_ushiftRight
#check @BitVec.getLsbD_setWidth
#check @BitVec.getLsbD_ofNat
#check @BitVec.getLsbD_of_ge
#check @BitVec.getLsbD_ge
#check @Set.mem_insert_iff
#check @Set.mem_union
#check @candidate
#check @cosetRep
#check @v0Target
#check @pick
#check (gf2Interp Gf2Op.xor = fun x => x 0 ^^ x 1)
#check (fun (m1 m2 m3 t : Bool) => (pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t).getLsbD 0)
