module

public import Minecraft.Computability.Reconstructor

variable {State Obs : Type}

@[expose] public def InversionBound (f : State → Obs) (Fast : perGuessCostClass State Obs)
    (B : ℝ) : Prop :=
  ∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ B ∧ HaveToGuessXTimes f Fast N

public theorem InversionBound.mono {f : State → Obs} {Fast : perGuessCostClass State Obs}
    {B₁ B₂ : ℝ} (h : InversionBound f Fast B₁) (hle : B₁ ≤ B₂) : InversionBound f Fast B₂ :=
  let ⟨N, hpos, hN, hg⟩ := h
  ⟨N, hpos, hN.trans hle, hg⟩

public theorem InversionBound.of_haveToGuessXTimes {f : State → Obs}
    {Fast : perGuessCostClass State Obs} {N : Nat} [NeZero N]
    (h : HaveToGuessXTimes f Fast N) : InversionBound f Fast N :=
  ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), le_rfl, h⟩

@[expose] public def JohnSeedTheorem (State Obs : Type) (f : State → Obs)
    (Cost : perGuessCostClass State Obs → Nat → Prop) (maxGates : Nat) (B : ℝ) : Prop :=
  ∃ Fast : perGuessCostClass State Obs, Cost Fast maxGates ∧ InversionBound f Fast B

public theorem JohnSeedTheorem.of_inversionBound {f : State → Obs}
    {Cost : perGuessCostClass State Obs → Nat → Prop} {maxGates : Nat} {B : ℝ}
    {Fast : perGuessCostClass State Obs}
    (hcost : Cost Fast maxGates) (h : InversionBound f Fast B) :
    JohnSeedTheorem State Obs f Cost maxGates B :=
  ⟨Fast, hcost, h⟩
