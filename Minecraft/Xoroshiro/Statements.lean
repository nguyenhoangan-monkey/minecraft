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
The 3-output generator is not `ε`-secure against `Fast` single-shot distinguishers for any `ε`
below `1/B − 2⁻⁶⁴`. A recovery bound of `B` guesses supplies this: one guess finds the seed with
probability `1/B`, while a random 192-bit string lies in the generator's range of `2¹²⁸` outputs
with probability only `2⁻⁶⁴`.
-/
@[expose] public def next64TripleChallenge (Fast : DecoderXoro) (B : ℝ) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure (SingleShotAdmissible Fast next64TripleGen firstTwoOfThree) ε

/--
The 4-output version of `next64TripleChallenge`: a random 256-bit string lies in the range with
probability only `2⁻¹²⁸`, so the threshold is `1/B − 2⁻¹²⁸`.
-/
@[expose] public def next64QuadrupleChallenge (Fast : DecoderXoro) (B : ℝ) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
    ¬ next64QuadrupleGen.Secure (SingleShotAdmissible Fast next64QuadrupleGen firstTwoOfFour) ε

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes,
powers of two `2^39` / `2^38`, and stretched powers like `2^37 · (35397 / 32768)` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
public structure JohnSeedBound (UFast : UnrankerXoro) (B : ℝ) : Prop where
  exists_guess : RecoveryBound From2NextLongs
      (PrunedXoro UFast) B
  not_secure_triple : next64TripleChallenge (PrunedXoro UFast) B
  not_secure_quadruple : next64QuadrupleChallenge (PrunedXoro UFast) B

public theorem JohnSeedBound.mono {UFast : UnrankerXoro} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := h.exists_guess.mono hle
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))

/-- With 128 seed bits and 192 output bits, the gap is `1/N − 2⁻⁶⁴`. -/
lemma advantageGap_triple (N : Nat) :
    advantageGap SeedPair ThreeOutputs N = (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ := by
  dsimp only [advantageGap]; rw [card_In2, card_Out3]; push_cast; norm_num

/-- With 128 seed bits and 256 output bits, the gap is `1/N − 2⁻¹²⁸`. -/
lemma advantageGap_quadruple (N : Nat) :
    advantageGap SeedPair FourOutputs N = (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ := by
  dsimp only [advantageGap]; rw [card_In2, card_Out4]; push_cast; norm_num

section GuessBound

variable {Fast : DecoderXoro} {N : Nat} [NeZero N]

lemma next64TripleChallenge_of_guessBound (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64TripleChallenge Fast N :=
  fun ε hε => notSecure_of_guessBound (G := next64TripleGen) (proj := firstTwoOfThree) rfl hguess ε
    (hε.trans_eq (advantageGap_triple N).symm)

lemma next64QuadrupleChallenge_of_guessBound (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64QuadrupleChallenge Fast N :=
  fun ε hε => notSecure_of_guessBound (G := next64QuadrupleGen) (proj := firstTwoOfFour) rfl hguess ε
    (hε.trans_eq (advantageGap_quadruple N).symm)

lemma probabilistic_more_output (hguess : HaveToGuessXTimes From2NextLongs Fast N) :
    next64TripleChallenge Fast N ∧ next64QuadrupleChallenge Fast N :=
  ⟨next64TripleChallenge_of_guessBound hguess, next64QuadrupleChallenge_of_guessBound hguess⟩

end GuessBound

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
    next64TripleChallenge (PrunedXoro UFast) (2 ^ 40 : Nat) :=
  let ⟨circ, hcheck, hlen⟩ := exists_40bit_circuit
  have hast : HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ 40) :=
    hlen ▸ circuit_check_gives_haveToGuess circ hcheck
  have hpruned := ast_to_pruned xoroshiroModel hraw hast
  ⟨⟨circ.guesses, hlen.le, linearCarry_of_checkedCircuit xoroshiroSystem circ hcheck⟩,
    hast, hpruned, next64TripleChallenge_of_guessBound hpruned⟩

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
    next64TripleChallenge (PrunedXoro UFast) (2 ^ 39 : Nat) :=
  let hguess := haveToGuessXTimes_of_verifiedUnranker xoroshiroModel circ h hk U hfast
  ⟨hguess, next64TripleChallenge_of_guessBound hguess⟩

public theorem pruned_hook_any_volume_conjecture (UFast : UnrankerXoro)
    (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnrankerXoro (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedXoro UFast) N ∧
    next64TripleChallenge (PrunedXoro UFast) N ∧ next64QuadrupleChallenge (PrunedXoro UFast) N :=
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

lemma coupled14 : JohnSeedBound (ConcreteUFastXoro 38) ((3969 * 2 ^ 26 : Nat) : ℝ) :=
  have : NeZero (3969 * 2 ^ 26) := ⟨by decide⟩
  of_unranker exists_unranker_coupled14

lemma coupled18 : JohnSeedBound (ConcreteUFastXoro 142855) ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) :=
  have : NeZero (27 * 1311 * 2 ^ 22) := ⟨by decide⟩
  of_unranker exists_unranker_coupled18

public theorem john_seed_2pow39_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 16 ∧
      JohnSeedBound UFast (2 ^ 39) :=
  john_seed_theorem (tri3.mono (by positivity) (by norm_num))

public theorem john_seed_2pow38_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 38 ∧
      JohnSeedBound UFast (2 ^ 38) :=
  john_seed_theorem (coupled14.mono (by positivity) (by norm_num))

public theorem john_seed_almost37_proof :
    ∃ UFast : UnrankerXoro,
      ConcreteCostClass UFast 142855 ∧
      JohnSeedBound UFast (2 ^ 37 * (35397 / 32768)) :=
  john_seed_theorem (coupled18.mono (by positivity) (by norm_num))
