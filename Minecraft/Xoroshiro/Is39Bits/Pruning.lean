module

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Is39Bits.Model
public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry

open scoped NNReal

@[expose] public section

/-! ## 1. Unpruned `ast` embeds into `PrunedCircuitIRFast` (`Conjecture1a`) -/

theorem ast_subset_prunedCircuitIRFast
    {UFast : UnrankerClass} (hraw : AllowsRawUnrank UFast)
    {N : Nat} {decode : Out2 → Fin N → In2} (h : ast N decode) :
    PrunedCircuitIRFast UFast N decode := by
  obtain ⟨circ, hcheck, hN, rfl⟩ := h
  subst hN
  exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ g => BitVec.ofFin g,
    hraw circ.guesses.length, rfl⟩

theorem haveToGuessXTimes_mono
    {State Obs : Type} {f : State → Obs} {F₁ F₂ : DecoderClass State Obs} {N : Nat}
    (hsub : ∀ decode, F₁ N decode → F₂ N decode)
    (h : HaveToGuessXTimes f F₁ N) :
    HaveToGuessXTimes f F₂ N := by
  obtain ⟨rec, -⟩ := h
  exact ⟨{ rec with complexity := hsub rec.reconstruct rec.complexity }, trivial⟩

public theorem haveToGuessXTimes_pruned_of_solvesLCS (UFast : UnrankerClass) :
    Conjecture1a_LCSRealizability UFast :=
  fun hraw k G hcard hsol =>
    haveToGuessXTimes_mono (fun _ => ast_subset_prunedCircuitIRFast hraw)
      (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

/-! ## 2. Security bridge helpers and 40-bit calibration (`Conjecture1b`) -/

theorem advantageGap_Out3 (N : Nat) :
    advantageGap Out3 N = (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ := by
  rw [advantageGap, card_In2, card_Out3]
  push_cast
  norm_num

theorem advantageGap_Out4 (N : Nat) :
    advantageGap Out4 N = (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ := by
  rw [advantageGap, card_In2, card_Out4]
  push_cast
  norm_num

theorem not_secure_triple_of_haveToGuess
    {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes next64Double Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible Fast next64TripleGen proj3to2) ε := by
  intro ε hε
  exact Bridge_NotSecureOfGuessBound next64Double Fast next64TripleGen proj3to2 N
    next64Triple_proj hguess ε (by rw [advantageGap_Out3]; exact hε)

theorem not_secure_quadruple_of_haveToGuess
    {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes next64Double Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible Fast next64QuadrupleGen proj4to2) ε := by
  intro ε hε
  exact Bridge_NotSecureOfGuessBound next64Double Fast next64QuadrupleGen proj4to2 N
    next64Quadruple_proj hguess ε (by rw [advantageGap_Out4]; exact hε)

public theorem calibration40 (UFast : UnrankerClass) :
    Conjecture1b_Calibration40 UFast := by
  intro hraw
  have hmask : SolvesNamedMask xoroshiroSystem 40 :=
    ⟨explicitCirc.guesses, explicitCirc_guesses_len.le,
      checked_circuit_to_lcs xoroshiroSystem explicitCirc explicitCirc_check⟩
  have hast : HaveToGuessXTimes next64Double ast (2 ^ 40) := by
    simpa only [explicitCirc_guesses_len] using
      circuit_check_gives_haveToGuess explicitCirc explicitCirc_check
  have hpruned : HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ 40) :=
    haveToGuessXTimes_mono (fun _ => ast_subset_prunedCircuitIRFast hraw) hast
  have : NeZero (2 ^ 40) := ⟨by norm_num⟩
  exact ⟨hmask, hast, hpruned, not_secure_triple_of_haveToGuess hpruned⟩

/-! ## 3. Pruned unranker hooks (`Conjecture1d` and `Conjecture1e`) -/

theorem haveToGuessXTimes_of_verifiedUnranker
    {UFast : UnrankerClass} {N k : Nat}
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) N := by
  let sol := hk ▸ mkXoroshiroSolution circ h
  have hex : ∀ s : In2, ∃ g : Fin N, U.unrank (Xoroshiro s) g = sol.witness s :=
    fun s => U.unrank_surj (Xoroshiro s) (sol.witness s) (U.witness_valid s)
  refine ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => Classical.choose (hex s)
    complete    := fun s => by
      rw [next64Double_eq_xoroshiro, Classical.choose_spec (hex s)]
      exact sol.complete s
    complexity  := ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩
  }, trivial⟩

public theorem prunedSub40Hook (UFast : UnrankerClass) :
    Conjecture1d_PrunedSub40Hook UFast := by
  intro U hfast
  have hguess := haveToGuessXTimes_of_verifiedUnranker
    explicitCirc explicitCirc_check explicitCirc_guesses_len U hfast
  have : NeZero (2 ^ 39) := ⟨by norm_num⟩
  exact ⟨hguess, not_secure_triple_of_haveToGuess hguess⟩

public theorem generalPrunedHook (UFast : UnrankerClass) :
    Conjecture1e_GeneralPrunedHook UFast := by
  intro N k _ circ h hk U hfast
  have hguess := haveToGuessXTimes_of_verifiedUnranker circ h hk U hfast
  exact ⟨hguess, not_secure_triple_of_haveToGuess hguess, not_secure_quadruple_of_haveToGuess hguess⟩

end
