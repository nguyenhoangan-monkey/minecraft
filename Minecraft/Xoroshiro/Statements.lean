module

public import Minecraft.Computability.Statements
public import Minecraft.Xoroshiro.LinearAlgebra
public import Minecraft.Xoroshiro.Tetrahedron
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
meta import Minecraft.Xoroshiro.CircuitSynth  -- shake: keep
meta import Minecraft.Xoroshiro.Definition  -- shake: keep
open scoped NNReal

public def next64TripleDistinguishable (Fast : DecoderXoro) (B : ℝ) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure (SingleShotAdmissible Fast next64TripleGen firstTwoOfThree) ε

public def next64QuadrupleDistinguishable (Fast : DecoderXoro) (B : ℝ) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
    ¬ next64QuadrupleGen.Secure (SingleShotAdmissible Fast next64QuadrupleGen firstTwoOfFour) ε

public structure JohnSeedBound (maxGates : Nat) (B : ℝ) : Prop where
  exists_guess : InversionBound From2NextLongs (CircuitDecoder SeedPair TwoOutputs maxGates) B
  triple_distinguishable :
    next64TripleDistinguishable (CircuitDecoder SeedPair TwoOutputs maxGates) B
  quadruple_distinguishable :
    next64QuadrupleDistinguishable (CircuitDecoder SeedPair TwoOutputs maxGates) B

theorem JohnSeedBound.mono {maxGates : Nat} {B₁ B₂ : ℝ}
    (h : JohnSeedBound maxGates B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound maxGates B₂ where
  exists_guess := h.exists_guess.mono hle
  triple_distinguishable ε hε :=
    h.triple_distinguishable ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  quadruple_distinguishable ε hε :=
    h.quadruple_distinguishable ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))

lemma advantageGap_triple (N : Nat) :
    advantageGap SeedPair ThreeOutputs N = (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ := by
  dsimp only [advantageGap]; rw [card_In2, card_Out3]; push_cast; norm_num

lemma advantageGap_quadruple (N : Nat) :
    advantageGap SeedPair FourOutputs N = (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ := by
  dsimp only [advantageGap]; rw [card_In2, card_Out4]; push_cast; norm_num

section GuessBound

variable {Fast : DecoderXoro} {N : Nat} [NeZero N]

lemma next64TripleDistinguishable_of_guessBound (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64TripleDistinguishable Fast N :=
  fun ε hε => distinguishable_of_guessBound (G := next64TripleGen) (proj := firstTwoOfThree) rfl hguess ε
    (hε.trans_eq (advantageGap_triple N).symm)

lemma next64QuadrupleDistinguishable_of_guessBound (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64QuadrupleDistinguishable Fast N :=
  fun ε hε => distinguishable_of_guessBound (G := next64QuadrupleGen) (proj := firstTwoOfFour) rfl hguess ε
    (hε.trans_eq (advantageGap_quadruple N).symm)

lemma probabilistic_more_output (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64TripleDistinguishable Fast N ∧ next64QuadrupleDistinguishable Fast N :=
  ⟨next64TripleDistinguishable_of_guessBound hguess, next64QuadrupleDistinguishable_of_guessBound hguess⟩

end GuessBound

theorem exists_40bit_circuit :
    ∃ circ : Circuit 768, circ.check xoroshiroSystem = true ∧ circ.guesses.length = 40 := by
  let mask : BitVec 768 :=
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
  let circOpt : Option (Circuit 768) := (synthCircuitFromMask mask).toOption
  have hvalid :
      (circOpt.any fun c => c.check xoroshiroSystem && c.guesses.length == 40) = true := by
    native_decide
  have hget := Option.get_of_any_eq_true _ _ hvalid
  exact ⟨circOpt.get (Option.isSome_of_any hvalid), by simpa using hget⟩

public theorem no_prune_LCS_realizability_conjecture
    (k : Nat) (G : Finset (Fin 384 → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) :=
  haveToGuessXTimes_of_solvesLCS k G hcard hsol

public theorem LCS_realizability_conjecture (UFast : UnrankerXoro) (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin 384 → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ k) :=
  ast_to_pruned xoroshiroModel hraw (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

public theorem calibration_40_conjecture (UFast : UnrankerXoro) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ 40) ∧
    next64TripleDistinguishable (PrunedXoro UFast) (2 ^ 40 : Nat) :=
  let ⟨circ, hcheck, hlen⟩ := exists_40bit_circuit
  have hast : HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ 40) :=
    hlen ▸ circuit_check_gives_haveToGuess circ hcheck
  have hpruned := ast_to_pruned xoroshiroModel hraw hast
  ⟨⟨circ.guesses, hlen.le, linearCarry_of_checkedCircuit xoroshiroSystem circ hcheck⟩,
    hast, hpruned, next64TripleDistinguishable_of_guessBound hpruned⟩

public theorem mask_sufficiency_conjecture (k : Nat) :
    List.TFAE
      [∃ G : Finset (Fin 384 → (ZMod 2)), G.card ≤ k ∧ SolvesLCS xoroshiroSystem G,
       ∃ mask : BitVec 768,
         SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
         (guessesFromMask mask).length ≤ k,
       ∃ circ : Circuit 768, circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k] :=
  xoroshiroMaskSufficiency k

public theorem pruned_sub40_hook_conjecture (UFast : UnrankerXoro)
    (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnrankerXoro (hk ▸ makeXoroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ 39) ∧
    next64TripleDistinguishable (PrunedXoro UFast) (2 ^ 39 : Nat) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, next64TripleDistinguishable_of_guessBound hguess⟩

public theorem pruned_hook_any_volume_conjecture (UFast : UnrankerXoro)
    (N k : Nat) [NeZero N]
    (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnrankerXoro (hk ▸ makeXoroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) N ∧
    next64TripleDistinguishable (PrunedXoro UFast) N ∧ next64QuadrupleDistinguishable (PrunedXoro UFast) N :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, probabilistic_more_output hguess⟩

public theorem concrete_cost_class_conjecture (maxGates : Nat) :
    ∃ ConcreteUFast : UnrankerXoro, ConcreteCostClass ConcreteUFast maxGates :=
  exists_concreteCostClass TwoOutputs maxGates

public theorem local_adder_law_conjecture (a b cin : Bool) :
    let cout := (a && b) || (a && cin) || (b && cin)
    inTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true :=
  localAdderLaw a b cin

public theorem relaxation_soundness_conjecture :
    ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      (∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
      ∀ out : TwoOutputs, ∃ w : BitVec k, satisfiesPolytope cs out w = false :=
  exists_relaxationSoundness

public theorem worst_case_volume_conjecture :
    ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      (∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  exists_worstCaseVolume

public theorem fast_tetra_unranker_conjecture :
    ∃ (UFast : UnrankerXoro) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnrankerXoro (hk ▸ makeXoroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  exists_fastTetraUnranker

theorem seedPair_toBits_injective :
    Function.Injective (RawBits.toBits : SeedPair → BitVec 128) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨rfl, rfl⟩ := BitVec.append_inj_iff.mp h
  rfl

def xoroshiroWiring : xoroshiroModel.RawWiring 128 128 where
  obsWire j := ⟨(j.val + 64) % 128, Nat.mod_lt _ (by norm_num)⟩
  extractObs_getLsbD o j := by
    have hj : j.val < 128 := length_xoroshiro_obs ▸ j.isLt
    simp only [xoroshiroModel, BitVec.getLsbD_cast]
    change (o.2 ++ o.1).getLsbD j = (o.1 ++ o.2).getLsbD ((j.val + 64) % 128)
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h : j.val < 64
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [h, show ¬ (j.val + 64 < 64) by omega]
    · rw [show (j.val + 64) % 128 = j.val - 64 by omega]
      simp [h, show j.val - 64 < 64 by omega]
  targetWire i :=
    Fin.cast length_xoroshiro_targets.symm ⟨(i.val + 64) % 128, Nat.mod_lt _ (by norm_num)⟩
  packTarget_getLsbD t i := by
    change (t.extractLsb' 0 64 ++ t.extractLsb' 64 64).getLsbD i = t.getLsbD ((i.val + 64) % 128)
    rw [BitVec.getLsbD_append]
    by_cases h : i.val < 64
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [h, Nat.add_comm]
    · rw [show (i.val + 64) % 128 = i.val - 64 by omega]
      simp [h, show i.val - 64 < 64 by omega]
  toBits_injective := seedPair_toBits_injective

lemma of_unranker {G N : Nat} [NeZero N]
    (h : ∃ U : VerifiedUnrankerXoro tetraWitness N, ConcreteUFastXoro G N 40 U.unrank) :
    JohnSeedBound (G + 2246) (N : ℝ) :=
  let ⟨U, hfast⟩ := h
  have hguess := haveToGuessXTimes_circuitDecoder xoroshiroWiring tetraCirc tetraCirc_check
    tetraCirc_guesses_len U hfast
  have hguess : HaveToGuessXTimes From2NextLongs (CircuitDecoder SeedPair TwoOutputs (G + 2246)) N := by
    rwa [tetraCirc_gateCost] at hguess
  let ⟨hDist3, hDist4⟩ := probabilistic_more_output hguess
  ⟨.of_haveToGuessXTimes hguess, hDist3, hDist4⟩

lemma tri3 : JohnSeedBound 2262 (27 * 2 ^ 34 : Nat) :=
  of_unranker (G := 16) exists_unranker_tri3

public theorem john_seed_2pow39_proof : JohnSeedBound 2262 (2 ^ 39) :=
  tri3.mono (by positivity) (by norm_num)

lemma coupled14 : JohnSeedBound 2284 (3969 * 2 ^ 26 : Nat) :=
  of_unranker (G := 38) exists_unranker_coupled14

public theorem john_seed_2pow38_proof : JohnSeedBound 2284 (2 ^ 38) :=
  coupled14.mono (by positivity) (by norm_num)

lemma coupled18 : JohnSeedBound 145101 (27 * 1311 * 2 ^ 22 : Nat) :=
  of_unranker (G := 142855) exists_unranker_coupled18

public theorem john_seed_almost37_proof : JohnSeedBound 145101 (2 ^ 37 * (35397 / 32768)) :=
  coupled18.mono (by positivity) (by norm_num)
