module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.BitVec

public import Minecraft.Reference

-- suggested name: `guessSpaceInversion`
public structure Reconstructor {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

-- suggested name: `fixedWidthReconstructor`
public abbrev BitReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  Reconstructor f (BitVec k)

-- suggested name: `perGuessCostClass`
public abbrev DecoderClass (State Obs : Type*) :=
  ∀ (N : Nat), (Obs → Fin N → State) → Prop

-- suggested name: `costBoundedReconstructor`
public structure BoundedReconstructor
    {State Obs : Type} (f : State → Obs) (Bound : DecoderClass State Obs) (N : Nat)
    extends Reconstructor f (Fin N) where
  complexity : Bound N reconstruct

@[expose] public def HaveToGuessXTimes
    {State Obs : Type} (f : State → Obs) (Fast : DecoderClass State Obs) (N : Nat) : Prop :=
  ∃ _ : BoundedReconstructor f Fast N, True
