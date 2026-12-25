import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#print u64
#print RawBits
#check (inferInstance : RawBits u64 64)
#check fun (o : u64) => (rfl : RawBits.toBits o = o)
#check @Fin.castAdd
#check @Nat.pow_le_pow_right
#check @Fin.append_left
#check @BitVec.ofFnLE
