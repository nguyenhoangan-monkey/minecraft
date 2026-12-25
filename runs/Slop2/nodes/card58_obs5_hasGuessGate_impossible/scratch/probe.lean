import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check @Cslib.Circuits.Program.wireSupport
example {D s : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin (64 + D)) :
    c.program.wireSupport (Cslib.Circuits.Wire.input i) = {i} := by
  simp [Cslib.Circuits.Program.wireSupport]
