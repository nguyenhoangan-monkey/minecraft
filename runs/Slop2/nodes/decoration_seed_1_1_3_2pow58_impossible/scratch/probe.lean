import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

def testFold (S : Finset (Fin 64)) (f : Fin 64 → u64) : u64 :=
  S.fold (· ^^^ ·) (0 : u64) f

#check @testFold
#check @BitVec.xor_comm
#check @BitVec.xor_assoc
#check @Finset.fold_insert
#check @Finset.fold_empty
