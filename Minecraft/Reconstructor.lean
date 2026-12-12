module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.BitVec

public import Minecraft.Reference

-- Inversion of `f : In → Out` over an arbitrary guess space `Guess`
public structure Reconstructor {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

-- Fixed `k`-bit guessing space (`2^k` candidates)
public abbrev BitReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  Reconstructor f (BitVec k)

-- Abstract decoder, per-guess cost for xoroshiro
-- then wrap to a constructor
public abbrev DecoderClass (State Obs : Type*) :=
  ∀ (N : Nat), (Obs → Fin N → State) → Prop

public structure BoundedReconstructor
    {State Obs : Type} (f : State → Obs) (Bound : DecoderClass State Obs) (N : Nat)
    extends Reconstructor f (Fin N) where
  complexity : Bound N reconstruct

@[expose] public def HaveToGuessXTimes
    {State Obs : Type} (f : State → Obs) (Fast : DecoderClass State Obs) (N : Nat) : Prop :=
  ∃ _ : BoundedReconstructor f Fast N, True
