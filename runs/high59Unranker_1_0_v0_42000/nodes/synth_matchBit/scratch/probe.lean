import Minecraft.Decoration.TwoOfFour
#check @BitVec.getLsbD_eq_getElem
#check @BitVec.getElem_eq_getLsbD
#check @BitVec.getLsbD_append
#check @BitVec.getLsbD_setWidth
#check @BitVec.getLsbD_ofBool
example (v : BitVec 64) (i : ℕ) (h : i < 64) : v.getLsbD i = v[i] := by simp
