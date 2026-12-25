import Minecraft.Slop

#check @Finset.card_univ_diff
#check @Finset.card_le_one
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_ofNat
#check @Nat.testBit_lt_two_pow
#check @Finset.card_erase_of_mem
#check @Finset.eq_univ_of_card
#check @Finset.card_image_of_injective
#check @Finset.min'_le
#check @Cslib.Circuits.Wire.input.inj
example (s : Finset (Fin 5)) (h : 5 ≤ s.card) : s = Finset.univ := by exact?
