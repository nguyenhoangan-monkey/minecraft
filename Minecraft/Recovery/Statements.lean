module

public import Minecraft.Recovery.Bound

namespace Recovery

variable {State Obs : Type}

@[expose] public def SeedRecoveryTheorem (State Obs : Type) (f : State → Obs)
    (Cost : DecoderCostClass State Obs) (maxGates : Nat) (B : ℝ) : Prop :=
  ∃ Fast : perGuessCostClass State Obs, Cost Fast maxGates ∧ RecoveryBound f Fast B

public theorem seedRecoveryTheorem_of_recoveryBound {f : State → Obs}
    {Cost : DecoderCostClass State Obs} {Fast : perGuessCostClass State Obs}
    {maxGates : Nat} {B : ℝ} (hcost : Cost Fast maxGates) (h : RecoveryBound f Fast B) :
    SeedRecoveryTheorem State Obs f Cost maxGates B :=
  ⟨Fast, hcost, h⟩

public theorem SeedRecoveryTheorem.mono {f : State → Obs} {Cost : DecoderCostClass State Obs}
    {maxGates : Nat} {B₁ B₂ : ℝ}
    (h : SeedRecoveryTheorem State Obs f Cost maxGates B₁) (hle : B₁ ≤ B₂) :
    SeedRecoveryTheorem State Obs f Cost maxGates B₂ :=
  let ⟨Fast, hcost, hb⟩ := h
  ⟨Fast, hcost, hb.mono hle⟩

public theorem seedRecoveryTheorem_unrankerCost_iff {f : State → Obs}
    {D : UnrankerClass Obs → perGuessCostClass State Obs} {maxGates : Nat} {B : ℝ} :
    SeedRecoveryTheorem State Obs f (UnrankerCost D) maxGates B ↔
      ∃ UFast : UnrankerClass Obs, ConcreteCostClass UFast maxGates ∧ RecoveryBound f (D UFast) B :=
  ⟨fun ⟨_, ⟨UFast, hcost, hFast⟩, hb⟩ => ⟨UFast, hcost, hFast ▸ hb⟩,
   fun ⟨UFast, hcost, hb⟩ => ⟨D UFast, ⟨UFast, hcost, rfl⟩, hb⟩⟩

end Recovery
