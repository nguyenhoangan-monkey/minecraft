module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.BitVec

public import Minecraft.Reference

public structure guessSpaceInversion {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

public abbrev bitVecReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  guessSpaceInversion f (BitVec k)

public abbrev perGuessCostClass (State Obs : Type*) :=
  ∀ (N : Nat), (Obs → Fin N → State) → Prop

public structure costBoundedReconstructor
    {State Obs : Type} (f : State → Obs) (Bound : perGuessCostClass State Obs) (N : Nat)
    extends guessSpaceInversion f (Fin N) where
  complexity : Bound N reconstruct

@[expose] public def HaveToGuessXTimes
    {State Obs : Type} (f : State → Obs) (Fast : perGuessCostClass State Obs) (N : Nat) : Prop :=
  ∃ _ : costBoundedReconstructor f Fast N, True
