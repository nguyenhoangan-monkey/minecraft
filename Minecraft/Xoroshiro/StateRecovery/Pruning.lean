module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.LinearCarry

meta import Minecraft.Xoroshiro.Circuit.IR
meta import Minecraft.Xoroshiro.Circuit.Synth

open scoped NNReal

lemma ast_to_pruned {UFast : UnrankerClass} (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes From2NextLongs ast N →
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N := by
  have hsub : ∀ {N decode}, ast N decode → PrunedCircuitIRFast UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨rec, -⟩
  exact ⟨{ rec with complexity := hsub rec.complexity }, trivial⟩

public theorem haveToGuessXTimes_pruned_of_solvesLCS (UFast : UnrankerClass)
    (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ k) :=
  ast_to_pruned hraw (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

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

public theorem calibration40 (UFast : UnrankerClass) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs ast (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) :=
  let ⟨circ, hcheck, hlen⟩ := exists_40bit_circuit
  have hast : HaveToGuessXTimes From2NextLongs ast (2 ^ 40) :=
    hlen ▸ circuit_check_gives_haveToGuess circ hcheck
  have hpruned := ast_to_pruned hraw hast
  ⟨⟨circ.guesses, hlen.le, linearCarry_of_checkedCircuit xoroshiroSystem circ hcheck⟩,
    hast, hpruned, not_secure_triple hpruned⟩

lemma haveToGuessXTimes_of_verifiedUnranker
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

public theorem generalPrunedHook (UFast : UnrankerClass)
    (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker circ h hk U hfast
  ⟨hguess, not_secure_triple hguess, not_secure_quadruple hguess⟩

public theorem prunedSub40Hook (UFast : UnrankerClass)
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) :=
  let r := generalPrunedHook UFast (2 ^ 39) 40 circ h hk U hfast
  ⟨r.1, r.2.1⟩
