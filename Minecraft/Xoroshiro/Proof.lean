module

public import Minecraft.Xoroshiro.Statements
public import Minecraft.Xoroshiro.StateRecovery

/-!
# Xoroshiro seed-recovery theorems

The John-seed theorems in `Minecraft.Xoroshiro.StateRecovery`, restated as instances of
the shared `SeedRecoveryTheorem`.
-/

/-- A John-seed bound is a xoroshiro seed-recovery theorem: forget the PRG fields. -/
public theorem xoroshiroSeedTheorem_of_johnSeed {maxGates : Nat} {B : ℝ}
    (h : ∃ UFast : UnrankerClass TwoOutputs, ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B) :
    XoroshiroSeedTheorem maxGates B :=
  let ⟨_, hcost, hbound⟩ := h
  .of_circuit hcost hbound.exists_guess

public theorem xoroshiro_seed_2pow39 : XoroshiroSeedTheorem 16 (2 ^ 39) :=
  xoroshiroSeedTheorem_of_johnSeed john_seed_2pow39_proof

public theorem xoroshiro_seed_2pow38 : XoroshiroSeedTheorem 32 (2 ^ 38) :=
  xoroshiroSeedTheorem_of_johnSeed john_seed_2pow38_proof

public theorem xoroshiro_seed_almost37 :
    XoroshiroSeedTheorem 64 ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  xoroshiroSeedTheorem_of_johnSeed john_seed_almost37_proof
