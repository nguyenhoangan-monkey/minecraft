module

public import Minecraft.Recovery.Bound
public import Minecraft.Recovery.CircuitDecoder

variable {State Obs : Type}

@[expose] public def SeedRecoveryTheorem (State Obs : Type) (f : State → Obs)
    (Cost : perGuessCostClass State Obs → Nat → Prop) (maxGates : Nat) (B : ℝ) : Prop :=
  ∃ Fast : perGuessCostClass State Obs, Cost Fast maxGates ∧ RecoveryBound f Fast B

public theorem SeedRecoveryTheorem.of_recoveryBound {f : State → Obs}
    {Cost : perGuessCostClass State Obs → Nat → Prop} {maxGates : Nat} {B : ℝ}
    {Fast : perGuessCostClass State Obs}
    (hcost : Cost Fast maxGates) (h : RecoveryBound f Fast B) :
    SeedRecoveryTheorem State Obs f Cost maxGates B :=
  ⟨Fast, hcost, h⟩

@[expose] public def CircuitCostClass (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) :
    perGuessCostClass State Obs → Nat → Prop :=
  fun Fast maxGates => ∃ UFast : UnrankerClass Obs,
    ConcreteCostClass UFast maxGates ∧ Fast = PrunedCircuitIRFast sys model UFast

public theorem SeedRecoveryTheorem.of_circuit {sys : ArxGf2System} {f : State → Obs}
    {model : prngToBitReconstructor sys f} {UFast : UnrankerClass Obs} {maxGates : Nat} {B : ℝ}
    (hcost : ConcreteCostClass UFast maxGates)
    (h : RecoveryBound f (PrunedCircuitIRFast sys model UFast) B) :
    SeedRecoveryTheorem State Obs f (CircuitCostClass sys model) maxGates B :=
  .of_recoveryBound ⟨UFast, hcost, rfl⟩ h
