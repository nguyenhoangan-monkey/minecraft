module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.LinearCarry

meta import Minecraft.Xoroshiro.Circuit.IR
meta import Minecraft.Xoroshiro.Circuit.Synth

open scoped NNReal

public theorem haveToGuessXTimes_pruned_of_solvesLCS (UFast : UnrankerClass TwoOutputs)
    (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ k) :=
  ast_to_pruned xoroshiroModel hraw (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

lemma not_secure_triple {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure (SingleShotAdmissible Fast next64TripleGen firstTwoOfThree) ε :=
  fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64TripleGen firstTwoOfThree N
    next64Triple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out3]; push_cast; norm_num))

lemma not_secure_quadruple {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure (SingleShotAdmissible Fast next64QuadrupleGen firstTwoOfFour) ε :=
  fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64QuadrupleGen firstTwoOfFour N
    next64Quadruple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out4]; push_cast; norm_num))

set_option exponentiation.threshold 1024 in

/--
An explicit 40-bit mask synthesizes a checked circuit of guess length 40,
establishing the 40-bit baseline without exposing the concrete circuit as a `def`.
-/
public theorem exists_40bit_circuit :
    ∃ circ : Circuit, circ.check xoroshiroSystem = true ∧ circ.guesses.length = 40 := by
  let mask : Mask :=
    0x0008000000080000#64 ++  -- S1_lo
    0x0000801200000002#64 ++  -- S1_hi
    0x0004018300008000#64 ++  -- S2_lo
    0x14002a0000051001#64 ++  -- S2_hi
    0x0000400020005000#64 ++  -- S1_ca
    0x8006800880004001#64 ++  -- S1_is
    0x0000000000000000#64 ++  -- S1_cb
    0xffffffffffffffff#64 ++  -- S1_out
    0x0000000100004000#64 ++  -- S2_ca
    0x0001000000040000#64 ++  -- S2_is
    0x0002000080004000#64 ++  -- S2_cb
    0xffffffffffffffff#64    -- S2_out
  let circOpt : Option Circuit := (synthCircuitFromMask mask).toOption
  have hvalid :
      (circOpt.any fun c => c.check xoroshiroSystem && c.guesses.length == 40) = true := by
    native_decide
  have hget := option_get_of_any hvalid
  exact ⟨circOpt.get (option_isSome_of_any hvalid), by simpa using hget⟩

public theorem calibration40 (UFast : UnrankerClass TwoOutputs) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs (ast xoroshiroSystem xoroshiroModel) (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ 40) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) :=
  let ⟨circ, hcheck, hlen⟩ := exists_40bit_circuit
  have hast : HaveToGuessXTimes From2NextLongs (ast xoroshiroSystem xoroshiroModel) (2 ^ 40) :=
    hlen ▸ circuit_check_gives_haveToGuess circ hcheck
  have hpruned := ast_to_pruned xoroshiroModel hraw hast
  ⟨⟨circ.guesses, hlen.le, linearCarry_of_checkedCircuit xoroshiroSystem circ hcheck⟩,
    hast, hpruned, not_secure_triple hpruned⟩

public theorem generalPrunedHook (UFast : UnrankerClass TwoOutputs)
    (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker From2NextLongs (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64QuadrupleGen firstTwoOfFour) ε) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, not_secure_triple hguess, not_secure_quadruple hguess⟩

public theorem prunedSub40Hook (UFast : UnrankerClass TwoOutputs)
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnranker From2NextLongs (hk ▸ mkXoroshiroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) :=
  let r := generalPrunedHook UFast (2 ^ 39) 40 circ h hk U hfast
  ⟨r.1, r.2.1⟩
