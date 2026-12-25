import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#check @Cslib.Circuits.Line.mapWires_wires
#check @Cslib.Circuits.Line.mapWires_op
#print Cslib.Circuits.Line.mapWires
#check @Cslib.Circuits.Wire.Renaming.castSucc_apply
#print Cslib.Circuits.Wire.Renaming.castSucc
#check @Cslib.Circuits.Wire.castSucc_input
#check @Cslib.Circuits.Wire.castSucc_gate
#print Cslib.Circuits.Wire.castSucc
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_ofNat
#check @Nat.testBit_lt_two_pow
#check @BitVec.getLsbD_ofFnLE
#check @Finset.eq_of_subset_of_card_le
#check @Finset.card_image_of_injective
#check @Cslib.Circuits.Circuit.eval
#print Cslib.Circuits.Circuit.eval
#check @Fin.lastCases

example (n g : ℕ) (p : Cslib.Circuits.Program gf2Sig n g) (I : Cslib.Circuits.Interpretation gf2Sig Bool)
    (x : Fin n → Bool) (r : Fin g) :
    p.trace I x (.gate r) = I (p.lines r).op (fun k => p.trace I x ((p.lines r).wires k)) :=
  (p.lines_eval I x r).symm

example (n g : ℕ) (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
    p.wireSupport (.gate r) = Finset.univ.biUnion (fun k => p.wireSupport ((p.lines r).wires k)) :=
  (p.lines_eval _ _ r).symm
