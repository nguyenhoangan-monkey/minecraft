import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check @Cslib.Circuits.Program.trace_congr
#check @Cslib.Circuits.Program.lines_eval
#check @Cslib.Circuits.Program.wireSupport_input
#check @Cslib.Circuits.Program.trace_input
#check @Cslib.Circuits.Program.lines_gate_last
#check @Cslib.Circuits.Program.lines_gate_castSucc
#check @Cslib.Circuits.Wire.Renaming.castSucc_apply
#check @inputWires_castAdd
#check @inputWires_natAdd
#check @BitVec.getLsbD_ofFnLE
#check @BitVec.getLsbD_twoPow
#check @Fintype.card_le_of_surjective
#check @Finset.card_le_card_of_injOn
#check @exists_ne
#check @Gf2Op.const
#check @gf2Interp
#check @Cslib.Circuits.Wire.castSucc
#check @Finset.notMem_empty
#check @Finset.card_sdiff_of_subset
example : ∀ a b c : Bool, (a ^^ b ^^ c) = ((a ^^ b) ^^ c) := by decide
