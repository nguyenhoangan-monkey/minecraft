module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.LinearCarry

open scoped NNReal

theorem ast_to_pruned {UFast : UnrankerClass} (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes From2NextLongs ast N →
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N := by
  have hsub : ∀ {N decode}, ast N decode → PrunedCircuitIRFast UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨rec, -⟩
  exact ⟨{ rec with complexity := hsub rec.complexity }, trivial⟩

public theorem haveToGuessXTimes_pruned_of_solvesLCS (UFast : UnrankerClass) :
    Conjecture1a_LCSRealizability UFast :=
  fun hraw k G hcard hsol =>
    ast_to_pruned hraw (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

theorem not_secure_triple {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure (SingleShotAdmissible Fast next64TripleGen firstTwoOfThree) ε :=
  fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64TripleGen firstTwoOfThree N
    next64Triple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out3]; push_cast; norm_num))

theorem not_secure_quadruple {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure (SingleShotAdmissible Fast next64QuadrupleGen firstTwoOfFour) ε :=
  fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64QuadrupleGen firstTwoOfFour N
    next64Quadruple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out4]; push_cast; norm_num))

public theorem calibration40 (UFast : UnrankerClass) :
    Conjecture1b_Calibration40 UFast := fun hraw =>
  have hast : HaveToGuessXTimes From2NextLongs ast (2 ^ 40) :=
    explicitCirc_guesses_len ▸ circuit_check_gives_haveToGuess explicitCirc explicitCirc_check
  have hpruned := ast_to_pruned hraw hast
  ⟨⟨explicitCirc.guesses, explicitCirc_guesses_len.le,
      linearCarry_of_checkedCircuit xoroshiroSystem explicitCirc explicitCirc_check⟩,
    hast, hpruned, not_secure_triple hpruned⟩

theorem haveToGuessXTimes_of_verifiedUnranker
    {UFast : UnrankerClass} {N k : Nat}
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N :=
  let sol := hk ▸ mkXoroshiroSolution circ h
  have hex s := U.unrank_surj _ _ (U.witness_valid s)
  ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => (hex s).choose
    complete    := fun s => by rw [(hex s).choose_spec]; exact sol.complete s
    complexity  := ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩
  }, trivial⟩

public theorem generalPrunedHook (UFast : UnrankerClass) :
    prunedHook_anyCertifiedVolume UFast := fun _ _ _ circ h hk U hfast =>
  let hguess := haveToGuessXTimes_of_verifiedUnranker circ h hk U hfast
  ⟨hguess, not_secure_triple hguess, not_secure_quadruple hguess⟩

public theorem prunedSub40Hook (UFast : UnrankerClass) :
    Conjecture1d_PrunedSub40Hook UFast := fun U hfast =>
  let h := generalPrunedHook UFast (2 ^ 39) 40
    explicitCirc explicitCirc_check explicitCirc_guesses_len U hfast
  ⟨h.1, h.2.1⟩
