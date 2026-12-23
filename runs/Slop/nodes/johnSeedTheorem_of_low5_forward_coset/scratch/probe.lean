import Minecraft.Decoration.Definition

example : lutCost (w := 2) (10#4) ≤ 2 := by decide
example : lutCost (w := 2) (5#4) ≤ 2 := by decide
example : lutCost (w := 2) (6#4) ≤ 2 := by decide
example : lutCost (w := 2) (9#4) ≤ 3 := by decide
example : lutCost (w := 3) (240#8) ≤ 5 := by decide
example : lutCost (w := 3) (210#8) ≤ 5 := by decide
example : lutCost (w := 3) (225#8) ≤ 5 := by decide
example : lutCost (w := 3) (195#8) ≤ 5 := by decide

example {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) (x : Fin n → Bool) :
    (Cslib.Circuits.Circuit.mk (.gate .empty ⟨.lut w T, fun a => .input (sel a)⟩) (fun _ => .gate 0) :
      LUTCircuit n 1).eval affineLUTInterp x 0 = T.getLsbD (bitsToNat (x ∘ sel)) := rfl

example {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) :
    (Cslib.Circuits.Circuit.mk (.gate .empty ⟨.lut w T, fun a => .input (sel a)⟩) (fun _ => .gate 0) :
      LUTCircuit n 1).program.cost affineLUTCost = lutCost T := by
  simp [affineLUTCost]

example (x : Fin 2 → Bool) :
    (Cslib.Circuits.Circuit.mk (.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩) (fun _ => .gate 0) :
      LUTCircuit 2 1).eval affineLUTInterp x 0 = (x 0 && x 1) := rfl

example :
    (Cslib.Circuits.Circuit.mk (.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩) (fun _ => .gate 0) :
      LUTCircuit 2 1).program.cost affineLUTCost = 1 := by
  simp [affineLUTCost]

example (x : Fin 0 → Bool) :
    (Cslib.Circuits.Circuit.mk (.gate .empty ⟨.gate (.const true), Fin.elim0⟩) (fun _ => .gate 0) :
      LUTCircuit 0 1).eval affineLUTInterp x 0 = true := rfl
