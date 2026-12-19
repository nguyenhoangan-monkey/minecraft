module

public import Minecraft.Computability.Statements
public import Minecraft.Xoroshiro.LinearCarry
public import Minecraft.Xoroshiro.Tetrahedron
import Mathlib.Tactic.Lemma
import Minecraft.Xoroshiro.Decomposition
import Minecraft.Xoroshiro.MaskSufficiency
import Minecraft.Xoroshiro.CarryCircuit
meta import Minecraft.Computability.CircuitIR
meta import Minecraft.Xoroshiro.CircuitSynth
meta import Minecraft.Xoroshiro.Definition


open scoped NNReal

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes,
powers of two `2^39` / `2^38`, and fractional exponents `2^37.11134` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
public structure JohnSeedBound (UFast : UnrankerXoro) (B : ℝ) : Prop where
  exists_guess : RecoveryBound From2NextLongs
      (PrunedXoro UFast) B
  not_secure_triple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast)
            next64TripleGen firstTwoOfThree) ε
  not_secure_quadruple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast)
            next64QuadrupleGen firstTwoOfFour) ε

public theorem JohnSeedBound.mono {UFast : UnrankerXoro} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := h.exists_guess.mono hle
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))

lemma probabilistic_more_output {Fast : DecoderXoro} {N : Nat} [NeZero N]
    (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure (SingleShotAdmissible Fast next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure (SingleShotAdmissible Fast next64QuadrupleGen firstTwoOfFour) ε) :=
  ⟨fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64TripleGen firstTwoOfThree N
    next64Triple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out3]; push_cast; norm_num)),
  fun ε hε => notSecure_of_guessBound From2NextLongs Fast next64QuadrupleGen firstTwoOfFour N
    next64Quadruple_proj hguess ε
    (hε.trans_eq (by dsimp only [advantageGap]; rw [card_In2, card_Out4]; push_cast; norm_num))⟩

set_option exponentiation.threshold 1024 in

/--
An explicit 40-bit mask synthesizes a checked circuit of guess length 40,
establishing the 40-bit baseline without exposing the concrete circuit as a `def`.
-/
theorem exists_40bit_circuit :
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
  have hget := Option.get_of_any_eq_true _ _ hvalid
  exact ⟨circOpt.get (Option.isSome_of_any hvalid), by simpa using hget⟩

/--
Any set `G` of `≤ k` linear combinations of seed and carry bits that uniquely
determines the state in our math model compiles into an executable `ast` decoder
that cracks Xoroshiro in at most `2^k` guesses.
-/
public theorem no_prune_LCS_realizability_conjecture
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) :=
  haveToGuessXTimes_of_solvesLCS k G hcard hsol

/--
Assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
of seed and carry bits that uniquely determines the state compiles into a
`PrunedXoro UFast` decoder that cracks Xoroshiro in at most `2^k` guesses.
-/
public theorem LCS_realizability_conjecture (UFast : UnrankerXoro) (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ k) :=
  ast_to_pruned xoroshiroModel hraw (haveToGuessXTimes_of_solvesLCS k G hcard hsol)

public theorem calibration_40_conjecture (UFast : UnrankerXoro) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ 40) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast) next64TripleGen firstTwoOfThree) ε) :=
  let ⟨circ, hcheck, hlen⟩ := exists_40bit_circuit
  have hast : HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ 40) :=
    hlen ▸ circuit_check_gives_haveToGuess circ hcheck
  have hpruned := ast_to_pruned xoroshiroModel hraw hast
  ⟨⟨circ.guesses, hlen.le, linearCarry_of_checkedCircuit xoroshiroSystem circ hcheck⟩,
    hast, hpruned, (probabilistic_more_output hpruned).1⟩

/--
All three representations are equivalent:
1. There exists any set `G` of at most `k` linear combinations of seed
   and carry bits that solves the carry system.
2. There exists a concrete `BitVec 768` mask selecting at most
   `k` active wires (excluding registers `7` and `11`) that solves the system.
3. There exists a verified `Circuit` with at most `k` guesses
   that passes `circ.check xoroshiroSystem`.

Restricting to masks loses no expressive power compared to arbitrary GF(2)
equations or general circuits, and every valid mask compiles directly into a
verified circuit.
-/
public theorem mask_sufficiency_conjecture (k : Nat) :
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask m) ∧
      (guessesFromMask m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask m) ∧
      (guessesFromMask m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) :=
  xoroshiroMaskSufficiency k

public theorem pruned_sub40_hook_conjecture (UFast : UnrankerXoro)
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnrankerXoro (hk ▸ mkXoroshiroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast) next64TripleGen firstTwoOfThree) ε) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, (probabilistic_more_output hguess).1⟩

public theorem pruned_hook_any_volume_conjecture (UFast : UnrankerXoro)
    (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnrankerXoro (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast) next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedXoro UFast) next64QuadrupleGen firstTwoOfFour) ε) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, probabilistic_more_output hguess⟩

public theorem concrete_cost_class_conjecture (maxGates : Nat) :
    ∃ ConcreteUFast : UnrankerXoro, ConcreteCostClass ConcreteUFast maxGates :=
  exists_concreteCostClass TwoOutputs maxGates

public theorem local_adder_law_conjecture (a b cin : Bool) :
    let cout := (a && b) || (a && cin) || (b && cin)
    inTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true :=
  localAdderLaw a b cin

/--
There exists a finite list `cs` of tetrahedron/triangle constraints in the
affine span of `(TwoOutputs, w)` such that every true 128-bit seed witness satisfies `cs`
(100% seed coverage — zero eligible seeds dropped).
-/
public theorem relaxation_soundness_conjecture :
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      ∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ mkXoroshiroSolution circ h).witness s) = true :=
  exists_relaxationSoundness

public theorem worst_case_volume_conjecture :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  exists_worstCaseVolume

public theorem fast_tetra_unranker_conjecture :
    ∃ (UFast : UnrankerXoro) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnrankerXoro (hk ▸ mkXoroshiroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ mkXoroshiroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  exists_fastTetraUnranker

theorem john_seed_theorem {maxGates : Nat} {B : ℝ}
    (h : JohnSeedBound (ConcreteUFastXoro maxGates) B) :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B :=
  ⟨ConcreteUFastXoro maxGates, concreteCostClass TwoOutputs maxGates, h⟩

lemma of_unranker {maxGates N : Nat} [NeZero N]
    (h : ∃ U : VerifiedUnrankerXoro tetraWitness N, ConcreteUFastXoro maxGates N 40 U.unrank) :
    JohnSeedBound (ConcreteUFastXoro maxGates) (N : ℝ) :=
  let ⟨U, hfast⟩ := h
  let ⟨hGuess, hAdv3, hAdv4⟩ := pruned_hook_any_volume_conjecture (ConcreteUFastXoro maxGates) N 40
    tetraCirc tetraCirc_check tetraCirc_guesses_len U hfast
  ⟨.of_haveToGuessXTimes hGuess, hAdv3, hAdv4⟩

/-! ## Certified `(maxGates, N)` Decompositions -/

lemma tri3 : JohnSeedBound (ConcreteUFastXoro 16) ((27 * 2 ^ 34 : Nat) : ℝ) :=
  have : NeZero (27 * 2 ^ 34) := ⟨by decide⟩
  of_unranker exists_unranker_tri3

lemma coupled14 : JohnSeedBound (ConcreteUFastXoro 32) ((3969 * 2 ^ 26 : Nat) : ℝ) :=
  have : NeZero (3969 * 2 ^ 26) := ⟨by decide⟩
  of_unranker exists_unranker_coupled14

lemma coupled18 : JohnSeedBound (ConcreteUFastXoro 64) ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) :=
  have : NeZero (27 * 1311 * 2 ^ 22) := ⟨by decide⟩
  of_unranker exists_unranker_coupled18

set_option exponentiation.threshold 50000 in
lemma tetraN148_le_two_rpow : ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) ≤ (2 : ℝ) ^ (37.11134 : ℝ) := by
  have h1 : (35397 : ℝ) ^ (2919 : ℝ) ≤ ((2 : ℝ) ^ ((44110 : ℝ) / 2919)) ^ (2919 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
    exact_mod_cast (by decide : 35397 ^ 2919 ≤ 2 ^ 44110)
  have h2 : (35397 : ℝ) ≤ (2 : ℝ) ^ (15.11134 : ℝ) :=
    ((Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)).mp h1).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  calc ((27 * 1311 * 2 ^ 22 : Nat) : ℝ)
      = (35397 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ (15.11134 : ℝ) * (2 : ℝ) ^ (22 : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (37.11134 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num

public theorem john_seed_2pow39_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 16 ∧
      JohnSeedBound UFast (2 ^ 39) :=
  john_seed_theorem (tri3.mono (by positivity) (by norm_num))

public theorem john_seed_2pow38_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 32 ∧
      JohnSeedBound UFast (2 ^ 38) :=
  john_seed_theorem (coupled14.mono (by positivity) (by norm_num))

public theorem john_seed_almost37_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 64 ∧
      JohnSeedBound UFast ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  john_seed_theorem (coupled18.mono (by positivity) tetraN148_le_two_rpow)
