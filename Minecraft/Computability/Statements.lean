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

/--
The decoders built from a checked system `sys` and its `model`, priced as a whole. Each decoder
has the pruned-circuit shape: unrank the guess, run a checked circuit, read off the targets. On
top of that, the entire per-guess computation must be one affine+LUT circuit, priced at most
`maxGates`. That circuit reads the observation's raw bits and the guess digits and writes the
state's raw bits, which determine the state when the encoding is injective (as for `BitVec`).

Pricing only the unranker would leave three places to compute for free. The model's
`extractObs` and `packTarget` are arbitrary functions. The checked circuit's XOR and carry steps
cost nothing, and `sys` may have any number of rows. Because `basisOf` is unconstrained, any
Boolean circuit fits in a checked system: give every wire a basis column and every AND gate a
carry relation. Pricing the whole decoder closes all three. The unranker gets no separate price
because its gates are already part of the decoder's circuit.
-/
@[expose] public def CircuitCostClass {w v : Nat} [RawBits Obs w] [RawBits State v]
    (sys : ArxGf2System) {f : State → Obs} (model : prngToBitReconstructor sys f) :
    perGuessCostClass State Obs → Nat → Prop :=
  fun Fast maxGates => Fast = fun N decode =>
    PrunedCircuitIRFast sys model (fun _ _ _ => True) N decode ∧
      ConcreteUFast Obs maxGates N v fun o g => RawBits.toBits (decode o g)
