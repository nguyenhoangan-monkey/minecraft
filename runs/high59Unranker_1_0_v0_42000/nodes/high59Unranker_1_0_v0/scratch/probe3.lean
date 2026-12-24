import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @Program.eval.eq_1
#check @Program.eval.eq_2
#check @Program.eval.eq_def
#check @Program.foldl.eq_2
#print Program.wireFunction
#print digitBits
#print instRawBitsBitVec
#check (inferInstance : RawBits u64 64)

def gf2ToLUTProgram {n : ℕ} : {g : ℕ} → Program gf2Sig n g → Program affineLUTSig n g
  | _, .empty => .empty
  | _, .gate p ⟨op, wires⟩ => .gate (gf2ToLUTProgram p) ⟨AffineLUTOp.gate op, wires⟩

example {n g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool) :
    (gf2ToLUTProgram p).eval affineLUTInterp x = p.eval gf2Interp x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    obtain ⟨op, wires⟩ := line
    simp only [gf2ToLUTProgram]
    rw [Program.eval.eq_2, Program.eval.eq_2, ih]
    rfl

example {n g : ℕ} (p : Program gf2Sig n g) :
    (gf2ToLUTProgram p).cost affineLUTCost = g := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    obtain ⟨op, wires⟩ := line
    simp only [gf2ToLUTProgram]
    rw [Program.cost_gate, ih]
    rfl
