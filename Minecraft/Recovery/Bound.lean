module

public import Minecraft.Reconstructor
public import Mathlib.Basic.Real.Basic

namespace Recovery

variable {State Obs : Type}

/--
A certified state-recovery bound of at most `B` guesses for `f`, each guess decoded
by a decoder in `Fast`. `B` is real-valued so exact volumes, powers of two and
fractional exponents share one statement.
-/
@[expose] public def RecoveryBound (f : State → Obs) (Fast : perGuessCostClass State Obs)
    (B : ℝ) : Prop :=
  ∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ B ∧ HaveToGuessXTimes f Fast N

public theorem RecoveryBound.mono {f : State → Obs} {Fast : perGuessCostClass State Obs}
    {B₁ B₂ : ℝ} (h : RecoveryBound f Fast B₁) (hle : B₁ ≤ B₂) : RecoveryBound f Fast B₂ :=
  let ⟨N, hpos, hN, hg⟩ := h
  ⟨N, hpos, hN.trans hle, hg⟩

/-- An exact guess count `N` is in particular a bound of `N` guesses. -/
public theorem RecoveryBound.of_haveToGuessXTimes {f : State → Obs}
    {Fast : perGuessCostClass State Obs} {N : Nat} [NeZero N]
    (h : HaveToGuessXTimes f Fast N) : RecoveryBound f Fast N :=
  ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), le_rfl, h⟩

end Recovery
