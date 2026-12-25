import Minecraft.Slop

#check @Cslib.Circuits.Program.lines
#check @Cslib.Circuits.Program.lines_eval
#check @Cslib.Circuits.Program.lines_gate_last
#check @Cslib.Circuits.Program.lines_gate_castSucc
#check @Cslib.Circuits.Program.wireSupport
#check @Cslib.Circuits.Program.trace
#check @Cslib.Circuits.Program.trace_gateWire
#check @Cslib.Circuits.Program.gateFunction_apply
#check @Cslib.Circuits.supportInterpretation
#check @Cslib.Circuits.Line.eval
#check @Cslib.Circuits.Line.mapWires_wires
#check @Cslib.Circuits.Line.mapWires_op
#check @Cslib.Circuits.Wire.Renaming.castSucc_apply
#check @Cslib.Circuits.Wire.castSucc_input
#check @Cslib.Circuits.Wire.castSucc_gate
#check @Cslib.Circuits.Wire.gate.inj
#check @Fin.lastCases
#check @Fin.val_last
#check @Fin.coe_castSucc
#check @Fin.val_castSucc
#check @Fin.exists_fin_two
#check @Finset.mem_biUnion
#check @Finset.univ_eq_empty
#check @Finset.biUnion_empty
#check @Finset.ext
#check (gf2Interp (Gf2Op.xor) : (Fin 2 → Bool) → Bool)
#check (fun (x : Fin (gf2Sig.Arity Gf2Op.xor) → Bool) => x 0)
#reduce gf2Sig.Arity Gf2Op.xor
#reduce gf2Sig.Arity (Gf2Op.const true)
