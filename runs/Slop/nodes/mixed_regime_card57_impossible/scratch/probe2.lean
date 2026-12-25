import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#print Gf2Circuit
#check @inputWires
#print inputWires
#check @inputWires_castAdd
#check @inputWires_natAdd
#check @digitBits
#print Cslib.Circuits.Circuit
#print Cslib.Circuits.Circuit.eval
#print Cslib.Circuits.Program.trace
#print Cslib.Circuits.Program.wireSupport
#print Cslib.Circuits.Wire
#check @Cslib.Circuits.Program.trace_input
#check @Cslib.Circuits.Program.wireSupport_input
#check @BitVec.getLsbD_ofFnLE
#print RawBits
example : u64 = BitVec 64 := rfl
