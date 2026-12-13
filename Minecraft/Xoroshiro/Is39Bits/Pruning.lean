module

public import Minecraft.Xoroshiro.Is39Bits.Model


-- ## 3. Why selective pruning with algebra might still yield
-- ## a sub 2^40 solution anyways.



def rawUnranker {k : Nat} (witness : In2 → BitVec k) :
    VerifiedUnranker witness (2 ^ k) where
  valid         := fun _ _ => True
  unrank        := fun _ g => BitVec.ofFin g
  witness_valid := sorry
  unrank_surj   := sorry
