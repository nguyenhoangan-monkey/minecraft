module

public import Mathlib.Data.FinEnum
public import Minecraft.Reference

@[expose] public def BoundedMSBPairs (X Z : u64) (E : ℕ) : Prop :=
  (Finset.univ.filter fun w : u64 =>
    !w.getLsbD 63 && decorationSeed (w ^^^ 0x8000000000000000) X Z == decorationSeed w X Z).card ≤ E
