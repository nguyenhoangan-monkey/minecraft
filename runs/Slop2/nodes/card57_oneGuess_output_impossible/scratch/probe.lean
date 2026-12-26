import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check @Finset.card_erase_of_mem
#check @Finset.card_eq_two
#check @Bool.toNat_le
#check @List.mem_cons_self
#check @Finset.card_insert_le
#check @Finset.notMem_erase
#check @Finset.mem_erase
#check @lt_or_gt_of_ne
#check @inputWires_castAdd
#check @inputWires_natAdd
example (n : ℕ) : (0#64 : BitVec 64).getLsbD n = false := by simp
example (x : Bool) : (x ^^ true) = !x := Bool.xor_true x
