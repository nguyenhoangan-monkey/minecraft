import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check (inferInstance : DecidableEq (Cslib.Circuits.Wire 3 2))
#print Gf2Circuit
#check @Cslib.Circuits.Circuit.outputs
#check @Cslib.Circuits.Circuit.size
#check @Finset.card_insert_of_notMem
