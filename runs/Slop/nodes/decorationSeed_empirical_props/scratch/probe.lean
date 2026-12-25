import Minecraft.Slop

#check (inferInstance : Decidable (∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD 3 = true))
#check (inferInstance : Decidable (∀ l i : Fin 64, ∃ r : Fin 64, (obsTable[r]).getLsbD l.val = true ∧ (obsTable[r]).getLsbD i.val = false))
#check (inferInstance : Decidable (∀ b1 b2 b3 b4 b5 b6 b7 b8 : Bool, (b1 ^^ b2 ^^ b3 ^^ b4 ^^ b5 ^^ b6 ^^ b7 ^^ b8) = (b8 ^^ b7 ^^ b6 ^^ b5 ^^ b4 ^^ b3 ^^ b2 ^^ b1)))
#check @BitVec.twoPow
#check (0xffffffff00000000#64 : BitVec 64)
#check @Fin.castLE
#check @Bool.toNat
#check @Finset.card_insert_of_notMem
#check @Nat.one_dvd
#check @decorationObs
#check @Vector.getElem_mk
