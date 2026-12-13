module

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Is39Bits.Model
public import Minecraft.Xoroshiro.Is39Bits.Statements

@[expose] public section

/-! ## Concrete Bounded-Gate Affine + LUT Unranker Class (`Conjecture2b`) -/

def rawCounterSpec (k : Nat) : AffineLUTSpec (2 ^ k) k where
  eval     := fun _ g => BitVec.ofFin g
  gateCost := 0

def ConcreteUFast (maxGates : Nat) : UnrankerClass :=
  fun N k f => ∃ spec : AffineLUTSpec N k, spec.gateCost ≤ maxGates ∧ f = spec.eval

theorem allowsRawUnrank_concreteUFast (maxGates : Nat) :
    AllowsRawUnrank (ConcreteUFast maxGates) :=
  fun k => ⟨rawCounterSpec k, Nat.zero_le maxGates, rfl⟩

theorem concreteUFast_of_affineLUTSpec {maxGates N k : Nat}
    (spec : AffineLUTSpec N k) (hcost : spec.gateCost ≤ maxGates) :
    ConcreteUFast maxGates N k spec.eval :=
  ⟨spec, hcost, rfl⟩

theorem concreteUFast_mono {g₁ g₂ N k : Nat} (hle : g₁ ≤ g₂)
    {f : Out2 → Fin N → BitVec k} (h : ConcreteUFast g₁ N k f) :
    ConcreteUFast g₂ N k f := by
  obtain ⟨spec, hcost, rfl⟩ := h
  exact ⟨spec, hcost.trans hle, rfl⟩

public theorem concreteCostClass (maxGates : Nat) :
    Conjecture2b_ConcreteCostClass (ConcreteUFast maxGates) maxGates :=
  ⟨allowsRawUnrank_concreteUFast maxGates, fun _ _ spec hcost =>
    concreteUFast_of_affineLUTSpec spec hcost⟩

public theorem exists_concreteCostClass (maxGates : Nat) :
    ∃ UFast : UnrankerClass, Conjecture2b_ConcreteCostClass UFast maxGates :=
  ⟨ConcreteUFast maxGates, concreteCostClass maxGates⟩

end
