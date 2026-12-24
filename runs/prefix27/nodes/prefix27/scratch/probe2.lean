import Minecraft.Reference
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod

#check @BitVec.eq_of_getLsbD_eq
#check @Finset.union_product
#check @Finset.filter_union
#check @Finset.image_union
#check @Finset.insert_eq
#check @Finset.union_nonempty
#check @Finset.filter_congr
#check @Finset.card_le_two
#check @Finset.card_le_card
#check @Finset.card_image_le
#check @Finset.mem_image_of_mem
#check @BitVec.getLsbD_setWidth
#check @BitVec.getLsbD_xor
#check @BitVec.getLsbD_and
#check @BitVec.getLsbD_one
#check @Finset.mem_union_left
#check @Finset.mem_union_right
#check @BitVec.setWidth_mul
#check @BitVec.toNat_setWidth
example : kMix1 * 0x96DE1B173F119089#64 = 1 := by decide +kernel
example : kMix2 * 0x319642B2D24D8EC3#64 = 1 := by decide +kernel
example : ∀ i < 10, ∀ a b : Bool, ((a && (0x3FE#64).getLsbD i) ^^ (a && (1#64).getLsbD i)) = a := by decide +kernel
