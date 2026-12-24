import Minecraft.Decoration.TwoOfFour

#check @BitVec.getLsbD_append
#check @BitVec.getElem_append

example (a : BitVec 33) (b : BitVec 31) (j : ℕ) :
    (show BitVec 64 from a ++ b).getLsbD (31 + j) = a.getLsbD j := by
  rw [BitVec.getLsbD_append]
  simp

example (D : Nat → BitVec (33 + 31)) (hD : D = fun x => (x : BitVec 33) ++ (0 : BitVec 31))
    (j : ℕ) : (D 5).getLsbD (31 + j) = (5 : BitVec 33).getLsbD j := by
  rw [hD, BitVec.getLsbD_append]
  simp

example (D : Nat → BitVec (33 + 31)) (hD : D = fun x => (x : BitVec 33) ++ (0 : BitVec 31))
    (j : Fin 64) (h : (j : ℕ) < 31) : (D 5).getLsbD j = (0 : BitVec 31).getLsbD j := by
  simp only [hD]
  rw [BitVec.getLsbD_append]
  simp [h]
