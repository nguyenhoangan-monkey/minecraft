module

public import Minecraft.Computability.Unranker

variable {State Obs : Type}

@[expose] public def RecoveryBound (f : State → Obs) (Fast : perGuessCostClass State Obs)
    (B : ℝ) : Prop :=
  ∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ B ∧ HaveToGuessXTimes f Fast N

public theorem RecoveryBound.mono {f : State → Obs} {Fast : perGuessCostClass State Obs}
    {B₁ B₂ : ℝ} (h : RecoveryBound f Fast B₁) (hle : B₁ ≤ B₂) : RecoveryBound f Fast B₂ :=
  let ⟨N, hpos, hN, hg⟩ := h
  ⟨N, hpos, hN.trans hle, hg⟩

public theorem RecoveryBound.of_haveToGuessXTimes {f : State → Obs}
    {Fast : perGuessCostClass State Obs} {N : Nat} [NeZero N]
    (h : HaveToGuessXTimes f Fast N) : RecoveryBound f Fast N :=
  ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), le_rfl, h⟩

@[expose] public def JohnSeedTheorem (State Obs : Type) (f : State → Obs)
    (Cost : perGuessCostClass State Obs → Nat → Prop) (maxGates : Nat) (B : ℝ) : Prop :=
  ∃ Fast : perGuessCostClass State Obs, Cost Fast maxGates ∧ RecoveryBound f Fast B

public theorem JohnSeedTheorem.of_recoveryBound {f : State → Obs}
    {Cost : perGuessCostClass State Obs → Nat → Prop} {maxGates : Nat} {B : ℝ}
    {Fast : perGuessCostClass State Obs}
    (hcost : Cost Fast maxGates) (h : RecoveryBound f Fast B) :
    JohnSeedTheorem State Obs f Cost maxGates B :=
  ⟨Fast, hcost, h⟩

@[expose] public def CircuitCostClass {w : Nat} [RawBits Obs w] (sys : ArxGf2System)
    {f : State → Obs}
    (model : prngToBitReconstructor sys f) :
    perGuessCostClass State Obs → Nat → Prop :=
  fun Fast maxGates => ∃ UFast : UnrankerClass Obs,
    ConcreteCostClass UFast maxGates ∧ Fast = PrunedCircuitIRFast sys model UFast
