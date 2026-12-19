module

import Mathlib.Tactic.Lemma

public import Minecraft.Reconstructor

public theorem HaveToGuessXTimes.mono {State Obs : Type} {f : State → Obs}
    {Fast Fast' : perGuessCostClass State Obs}
    (hsub : ∀ {N decode}, Fast N decode → Fast' N decode) {N : Nat}
    (h : HaveToGuessXTimes f Fast N) : HaveToGuessXTimes f Fast' N := by
  obtain ⟨rec, -⟩ := h
  exact ⟨{ rec with complexity := hsub rec.complexity }, trivial⟩

namespace Recovery

/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
public abbrev UnrankerClass (Obs : Type) := ∀ (N k : Nat), (Obs → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
@[expose] public def AllowsRawUnrank {Obs : Type} (UFast : UnrankerClass Obs) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)

public structure AffineLUTSpec (Obs : Type) (N k : Nat) where
  eval     : Obs → Fin N → BitVec k
  gateCost : Nat

@[expose] public def ConcreteCostClass {Obs : Type}
    (ConcreteUFast : UnrankerClass Obs) (maxGates : Nat) : Prop :=
  AllowsRawUnrank ConcreteUFast ∧
  ∀ (N k : Nat) (spec : AffineLUTSpec Obs N k),
    spec.gateCost ≤ maxGates → ConcreteUFast N k spec.eval

public abbrev ConcreteUFast (Obs : Type) (maxGates : Nat) : UnrankerClass Obs :=
  fun N k f => ∃ spec : AffineLUTSpec Obs N k, spec.gateCost ≤ maxGates ∧ f = spec.eval

lemma allowsRawUnrank_concreteUFast (Obs : Type) (maxGates : Nat) :
    AllowsRawUnrank (ConcreteUFast Obs maxGates) :=
  fun _ => ⟨⟨fun _ g => BitVec.ofFin g, 0⟩, Nat.zero_le maxGates, rfl⟩

lemma concreteUFast_of_affineLUTSpec {Obs : Type} {maxGates N k : Nat}
    (spec : AffineLUTSpec Obs N k) (hcost : spec.gateCost ≤ maxGates) :
    ConcreteUFast Obs maxGates N k spec.eval :=
  ⟨spec, hcost, rfl⟩

public theorem concreteCostClass (Obs : Type) (maxGates : Nat) :
    ConcreteCostClass (ConcreteUFast Obs maxGates) maxGates :=
  ⟨allowsRawUnrank_concreteUFast Obs maxGates, fun _ _ spec hcost =>
    concreteUFast_of_affineLUTSpec spec hcost⟩

public theorem exists_concreteCostClass (Obs : Type) (maxGates : Nat) :
    ∃ UFast : UnrankerClass Obs, ConcreteCostClass UFast maxGates :=
  ⟨ConcreteUFast Obs maxGates, concreteCostClass Obs maxGates⟩

public abbrev DecoderCostClass (State Obs : Type) := perGuessCostClass State Obs → Nat → Prop

@[expose] public def UnrankerCost {State Obs : Type}
    (D : UnrankerClass Obs → perGuessCostClass State Obs) : DecoderCostClass State Obs :=
  fun Fast maxGates => ∃ UFast : UnrankerClass Obs, ConcreteCostClass UFast maxGates ∧ Fast = D UFast

end Recovery
