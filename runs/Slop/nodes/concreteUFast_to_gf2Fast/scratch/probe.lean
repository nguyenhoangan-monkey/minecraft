import Minecraft.Computability.Unranker
import Minecraft.Decoration.Definition

#check @concreteUFast_gf2Fast
#check (fun maxGates N k f => @concreteUFast_gf2Fast u64 _ _ maxGates N k f :
  ∀ (maxGates N k : ℕ) (f : u64 → Fin N → BitVec k),
    ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f)
