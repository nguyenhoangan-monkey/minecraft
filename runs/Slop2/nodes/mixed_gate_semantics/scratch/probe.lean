import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check @Cslib.Circuits.Program.lines
#check @Cslib.Circuits.supportInterpretation
#check @Cslib.Circuits.Program.wireSupport_gate_last
#check @Fin.val_castAdd
#check @Fin.val_natAdd
#check @Cslib.Circuits.Wire.elim
#check @Gf2Circuit
#check @Cslib.Circuits.Circuit.program
#check @Cslib.Circuits.Circuit.outputs
#check @Cslib.Circuits.Circuit.size
#check (fun (o : u64) (i : ℕ) => (rfl : (RawBits.toBits o).getLsbD i = o.getLsbD i))
#check (fun {D : ℕ} (c : Gf2Circuit (64 + D) 64) (x : Fin (64 + D) → Bool) (k : Fin 64) =>
  (rfl : c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)))
#check (fun {D : ℕ} (c : Gf2Circuit (64 + D) 64) (x : Fin (64 + D) → Bool) (r : Fin c.size) =>
  (rfl : c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = c.program.eval gf2Interp x r))
#check @Gf2Op.rec
#print gf2Sig
#print gf2Interp
