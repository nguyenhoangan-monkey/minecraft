module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.BitVec

-- Inversion of `f : In → Out` over an arbitrary guess space `Guess`
public structure Reconstructor {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

-- Fixed `k`-bit guessing space (`2^k` candidates)
public abbrev BitReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  Reconstructor f (BitVec k)
