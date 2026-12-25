import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#check @Finset.card_image_le
#check @Finset.card_le_card
#check @Finset.notMem_empty
#check @Finset.mem_univ
#check @Finset.image_subset_iff
#check @Fin.ext_iff
#check @Finset.mem_insert
#check @Finset.mem_singleton
#check @Cslib.Circuits.Circuit.outputs
#check @Cslib.Circuits.Circuit.size
#print Gf2Circuit
example : ∀ k : Fin 64, k ∉ ({0, 1, 2, 3} : Finset (Fin 64)) → 4 ≤ k.val := by decide
