module

public import Mathlib.Data.FinEnum
public import Minecraft.Decoration.Definition

/--
At most `E` of the `2 ^ 63` world pairs `{w, w ^^^ 2 ^ 63}` (worlds that differ only in the top
bit) give the same `decorationSeed`. A 1-of-2 decoder evaluates one member of each pair and outputs
the other member when the first does not match, so it misses exactly one world of every colliding
pair. A table of `E` entries for this chunk covers those worlds. Heuristically each pair collides
with probability about `2 ^ -59`, so about 16 pairs collide.
-/
@[expose] public def BoundedMSBPairs (X Z : u64) (E : ℕ) : Prop :=
  (Finset.univ.filter fun w : u64 =>
    !w.getLsbD 63 && decorationSeed (w ^^^ 0x8000000000000000) X Z == decorationSeed w X Z).card ≤ E
