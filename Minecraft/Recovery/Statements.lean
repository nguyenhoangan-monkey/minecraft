module

public import Minecraft.Recovery.Bound
public import Minecraft.Recovery.CircuitDecoder

/-!
# The seed-recovery theorem shape

Every seed-recovery result in this repository has the same form: *some* decoder class
`Fast` that fits a gate budget recovers the state of `f` within `B` guesses. The
generator, the budget and the bound vary; the shape does not.
-/

namespace Recovery

variable {State Obs : Type}

/--
`f` can be inverted within `B` guesses by a decoder class that `Cost` admits under the
gate budget `maxGates`. Quantifying over `Fast` keeps the rulebook (`Cost`) separate from
the algorithm, so a proof cannot shrink `B` by quietly choosing an expensive decoder.
-/
@[expose] public def SeedRecoveryTheorem (State Obs : Type) (f : State → Obs)
    (Cost : perGuessCostClass State Obs → Nat → Prop) (maxGates : Nat) (B : ℝ) : Prop :=
  ∃ Fast : perGuessCostClass State Obs, Cost Fast maxGates ∧ RecoveryBound f Fast B

public theorem SeedRecoveryTheorem.of_recoveryBound {f : State → Obs}
    {Cost : perGuessCostClass State Obs → Nat → Prop} {maxGates : Nat} {B : ℝ}
    {Fast : perGuessCostClass State Obs}
    (hcost : Cost Fast maxGates) (h : RecoveryBound f Fast B) :
    SeedRecoveryTheorem State Obs f Cost maxGates B :=
  ⟨Fast, hcost, h⟩

/--
The rulebook for circuit decoders over a fixed ARX / GF(2) model: decode with a checked
circuit of `sys`, after an unranker that a `ConcreteCostClass` with budget `maxGates`
admits.
-/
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

end Recovery
