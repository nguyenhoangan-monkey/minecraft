import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#print Cslib.Circuits.Wire
#print Cslib.Circuits.Wire.castSucc
#print Cslib.Circuits.Wire.elim
#check @Cslib.Circuits.Wire.castSucc_gate
#check @Cslib.Circuits.Wire.castSucc_input
#print Cslib.Circuits.Line.mapWires
#check @Cslib.Circuits.Program.trace_input

open Cslib.Circuits in
example {g n : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) := by
  show p.eval _ _ r = _
  rw [← Program.lines_eval]
  rfl

open Cslib.Circuits in
theorem ordtest {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    ∀ (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r := by
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line σ n (g + 1), l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        intro l hl
        subst hl
        intro a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input i => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h
          simp [Wire.castSucc] at h
          subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line σ n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        intro l hl
        subst hl
        intro a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input i => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h
          simp [Wire.castSucc] at h
          subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')
