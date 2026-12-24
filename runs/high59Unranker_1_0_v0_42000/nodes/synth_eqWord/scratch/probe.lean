import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @Synthesis.foldr
#check @Synthesis.binary
#check @Synthesis.of_mem
#check @Synthesis.mono
#check @Synthesis.family
#check @Synthesis.finset_fold
#check @List.all_eq_true
#check @List.mem_finRange
#check @List.finRange
#check @List.length_finRange
#check @List.map_const'
#check @List.sum_replicate
#check @List.all_cons
#check @List.all_nil
#check @List.foldr_cons
#check @BitVec.eq_of_getLsbD_eq
#check @beq_iff_eq
#check @Bool.eq_iff_iff
#check @BitVec.getLsbD_xor
#check (inferInstance : Std.Commutative (· && · : Bool → Bool → Bool))
#check (inferInstance : Std.Associative (· && · : Bool → Bool → Bool))
#check (gf2Interp Gf2Op.and ![true, false])
