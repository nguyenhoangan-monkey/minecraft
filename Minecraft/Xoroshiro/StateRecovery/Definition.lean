module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.FinEnum
public import Cslib.Crypto.Primitives.PRG.Basic

public import Minecraft.Reference
public import Minecraft.Reconstructor

public abbrev SeedPair  := u64 × u64
public abbrev TwoOutputs := u64 × u64
public abbrev ThreeOutputs := u64 × u64 × u64
public abbrev FourOutputs := u64 × u64 × u64 × u64
public abbrev XoroshiroState := TwoOutputs

-- A 2-input to 2-output map is bijective, so every output pair has an input.
-- A third output guessed with no knowledge of the RNG is right with probability 1/2^64.
-- An efficient 2^40 search is right with probability 1/2^40, which does not separate
-- 2^39 from 2^40 - 1. A fourth output resolves that to one case, probability 1/2^64.


public def originalNext64Pair (s : SeedPair) : TwoOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    return (out1, out2)
  ).run' s
public theorem «next64Double_iff_From2NextLongs» :
  originalNext64Pair = From2NextLongs := by rfl

public def next64DoubleThenOne (s : SeedPair) : ThreeOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    return (out1, out2, out3)
  ).run' s
theorem next64Triple_fst : ∀ s,
    (next64DoubleThenOne s).1 = (originalNext64Pair s).1 ∧
    (next64DoubleThenOne s).2.1 = (originalNext64Pair s).2 :=
  fun _ => ⟨rfl, rfl⟩

public def next64DoubleThenTwo (s : SeedPair) : FourOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    let out4 ← next64
    return (out1, out2, out3, out4)
  ).run' s
theorem next64Quadruple_fst : ∀ s,
    (next64DoubleThenTwo s).1 = (originalNext64Pair s).1 ∧
    (next64DoubleThenTwo s).2.1 = (originalNext64Pair s).2 :=
  fun _ => ⟨rfl, rfl⟩

theorem next64Quadruple_extends_triple : ∀ s,
    (next64DoubleThenTwo s).1 = (next64DoubleThenOne s).1 ∧
    (next64DoubleThenTwo s).2.1 = (next64DoubleThenOne s).2.1 ∧
    (next64DoubleThenTwo s).2.2.1 = (next64DoubleThenOne s).2.2 :=
  fun _ => ⟨rfl, rfl, rfl⟩

public abbrev firstTwoOfThree (o : ThreeOutputs) : TwoOutputs := (o.1, o.2.1)
public abbrev firstTwoOfFour (o : FourOutputs) : TwoOutputs := (o.1, o.2.1)

public theorem next64Triple_proj (s : SeedPair) :
    firstTwoOfThree (next64DoubleThenOne s) = originalNext64Pair s := by rfl

public theorem next64Quadruple_proj (s : SeedPair) :
    firstTwoOfFour (next64DoubleThenTwo s) = originalNext64Pair s := by rfl


-- Civilian hypothesis: seed recovery in strictly fewer than 2^40 guesses.
public abbrev DecoderXoro :=
  perGuessCostClass SeedPair TwoOutputs

abbrev BoundedDecoderXoro
    (From2NextLongs : SeedPair → TwoOutputs) (Bound : DecoderXoro) (N : Nat) :=
  costBoundedReconstructor From2NextLongs Bound N

public def Hypothesis_Sub2pow40
    (From2NextLongs : SeedPair → TwoOutputs) (Fast : DecoderXoro) : Prop :=
  ∃ (N : Nat), 0 < N ∧ N < 2 ^ 40 ∧
    HaveToGuessXTimes From2NextLongs Fast N

public abbrev Hypothesis_2pow40_sub1
    (From2NextLongs : SeedPair → TwoOutputs) (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 40 - 1)

public abbrev Hypothesis_2pow39
    (From2NextLongs : SeedPair → TwoOutputs) (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 39)


open Cslib.Crypto.PRG
open Cslib.Probability.PMF
open scoped NNReal

-- CSlib `PRGToOneWay`: one guess `g : Fin N`, one `decode`, then test `G`.
noncomputable def singleGuessPrgToOneWay
    {Out : Type*} [DecidableEq Out]
    {N : Nat} [NeZero N]
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    (decode : TwoOutputs → Fin N → SeedPair) : Adversary Out :=
  fun out =>
    (uniformOfFintype (Fin N)).map fun g =>
      decide (G (decode (proj2 out) g) = out)

-- Single-shot distinguishers backed by a `Fast` decoder.
-- `Fast` bounds per-guess work (for example O(1) gates), not `N`,
-- so two guesses cannot hide a 2^48 precomputation.
public def SingleShotAdmissible
    {Out : Type*} [DecidableEq Out]
    (Fast : DecoderXoro)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs) : Adversary Out → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : TwoOutputs → Fin N → SeedPair),
    Fast N decode ∧ adv = singleGuessPrgToOneWay G proj2 decode


-- Military hypothesis: the same recovery bound, restricted to CSlib's cost model.

-- For any threshold below (1 / N) - (1 / 2^64)
-- there exists a fast single-guess distinguisher that tells
-- real 3-output sequences apart from random ones
-- with an advantage greater than that threshold.
public def Next64Twice
    (From3NextLongs : Generator SeedPair ThreeOutputs)
    (Fast : DecoderXoro) (N : Nat) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ From3NextLongs.Secure
        (SingleShotAdmissible Fast From3NextLongs (fun o => (o.1, o.2.1))) ε

public abbrev Next64Twice_2pow39
    (From3NextLongs : Generator SeedPair ThreeOutputs)
    (Fast : DecoderXoro) : Prop :=
  Next64Twice From3NextLongs Fast (2 ^ 39)

-- There exists a fast single-guess distinguisher that tells
-- real 4-output sequences apart from random ones
-- with an advantage strictly greater than 1 / 2^40
public def Next64Twice_2pow40_sub1
    (From4NextLongs : Generator SeedPair FourOutputs)
    (Fast : DecoderXoro) : Prop :=
  ¬ From4NextLongs.Secure
      (SingleShotAdmissible Fast From4NextLongs (fun o => (o.1, o.2.1)))
      ((2 ^ 40 : ℝ≥0)⁻¹)


@[expose] public def ProjectsTo {Out : Type*} (G : Generator SeedPair Out) (proj2 : Out → TwoOutputs) (f : SeedPair → TwoOutputs) : Prop :=
  ∀ s, proj2 (G s) = f s

def RecoversIn {N : Nat} (decode : TwoOutputs → Fin N → SeedPair) (f : SeedPair → TwoOutputs) : Prop :=
  ∀ s, ∃ g : Fin N, decode (f s) g = s

def RejectsOutOfRange
    {Seed Output : Type*} (G : Generator Seed Output) (adv : Adversary Output) : Prop :=
  ∀ out, out ∉ Set.range G → adv out true = 0

@[expose] public noncomputable def advantageGap (Out : Type*) [Fintype Out] (N : Nat) : ℝ :=
  (N : ℝ)⁻¹ - (Fintype.card SeedPair : ℝ) / (Fintype.card Out : ℝ)


/--
If we actually brute force or do whatever intelligent to reverse
the RNG, decode is guaranteed to return s for
at least one guess index of "bound", picking a guess g uniformly
at random hits go with probability 1/"bound"

> 1/"bounds of searched cases" ≤ probability
-/
theorem probability_gt_1_over_bound
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : SeedPair → TwoOutputs)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    {N : Nat} [NeZero N]
    (decode : TwoOutputs → Fin N → SeedPair)
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hrec : RecoversIn decode From2NextLongs) :
    (N : ℝ)⁻¹ ≤
      (G.realExperiment (singleGuessPrgToOneWay G proj2 decode) true).toReal := by
  have hpt : ∀ s : SeedPair,
      (N : ENNReal)⁻¹ ≤ singleGuessPrgToOneWay G proj2 decode (G s) true := by
    intro s
    obtain ⟨g₀, hg₀⟩ := hrec s
    rw [singleGuessPrgToOneWay, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ g₀)
    simp [hproj s, hg₀, uniformOfFintype_apply]
  have hENN : (N : ENNReal)⁻¹ ≤
      G.realExperiment (singleGuessPrgToOneWay G proj2 decode) true := by
    rw [Generator.realExperiment, Generator.outputDist, PMF.bind_map, PMF.bind_apply,
      ← one_mul (N : ENNReal)⁻¹, ← PMF.tsum_coe (uniformOfFintype SeedPair),
      ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun s => by gcongr; exact hpt s
  simpa using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hENN

/--
Any adversary that rejects all outputs outside `Set.range G` has ideal
acceptance probability at most `|Seed| / |Output|`.
This is a CSlib thing, see below for explanation that makes more sense
-/
theorem idealExperiment_le_of_support_range
    {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    (G : Generator Seed Output)
    (adv : Adversary Output)
    (hzero : RejectsOutOfRange G adv) :
    (Generator.idealExperiment adv true).toReal ≤
      (Fintype.card Seed : ℝ) / (Fintype.card Output : ℝ) := by
  have hpt : ∀ out : Output, adv out true ≤ G.rangeAdversary out true := fun out => by
    by_cases h : out ∈ Set.range G
    · simp [Generator.rangeAdversary, Generator.rangeTest,
        decide_eq_true (Set.mem_range.mp h), PMF.pure_apply, PMF.coe_le_one]
    · simp [hzero out h]
  calc (Generator.idealExperiment adv true).toReal
      ≤ (Generator.idealExperiment G.rangeAdversary true).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (by simp only [Generator.idealExperiment, PMF.bind_apply]
              exact tsum_le_tsum fun out => by gcongr; exact hpt out)
    _ = Nat.card (Set.range G) / (Fintype.card Output : ℝ) :=
        G.idealExperiment_rangeAdversary
    _ ≤ (Fintype.card Seed : ℝ) / (Fintype.card Output : ℝ) := by
        have : Nat.card (Set.range G) ≤ Fintype.card Seed := by
          simpa using Finite.card_range_le G
        gcongr

/--
If we think in terms of information, out is sampled uniformly from
the full output space. Thus, the probability upper bound is
"all the valid inputs"/"all outputs, including flawed", which is
an upper bound because the actual bound would be

> probability ≤ |valid outputs| / |all outputs|

though this depends on our proofs and invariants discovered
-/
theorem probability_lt_input_over_output
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    {N : Nat} [NeZero N]
    (decode : TwoOutputs → Fin N → SeedPair) :
    (Generator.idealExperiment (singleGuessPrgToOneWay G proj2 decode) true).toReal ≤
      (Fintype.card SeedPair : ℝ) / (Fintype.card Out : ℝ) := by
  refine idealExperiment_le_of_support_range G _ fun out hout => ?_
  rw [singleGuessPrgToOneWay, PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun g => by
    simp [show G (decode (proj2 out) g) ≠ out from fun heq => hout ⟨_, heq⟩]

/--
Isolates the pure information-theoretic math
(no complexity classes, no costBoundedReconstructor, no G.Secure,
no proof by contradiction). this makes the proof below much simpler.

Essentially it's a synthesis of:
> 1/"bounds of searched cases" ≤ probability
> probability ≤ "all the valid inputs"/"all the valid outputs"
-/
theorem advantage_singleGuess_ge
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : SeedPair → TwoOutputs)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    {N : Nat} [NeZero N]
    (decode : TwoOutputs → Fin N → SeedPair)
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hrec : RecoversIn decode From2NextLongs) :
    advantageGap Out N ≤
      G.advantage (singleGuessPrgToOneWay G proj2 decode) :=
  (sub_le_sub
    (probability_gt_1_over_bound From2NextLongs G proj2 decode hproj hrec)
    (probability_lt_input_over_output G proj2 decode)).trans (le_abs_self _)

/--
combining both, it mean that Having an guess bound N recovery algorithm
automatically means we found an advantage of
1/"bound" - "all the valid inputs"/"all outputs, including flawed"
-/
public theorem notSecure_of_guessBound
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : SeedPair → TwoOutputs)
    (Fast : DecoderXoro)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    (N : Nat) [NeZero N]
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hguess : HaveToGuessXTimes From2NextLongs Fast N)
    (ε : ℝ≥0)
    (hε : (ε : ℝ) < advantageGap Out N) :
    ¬ G.Secure (SingleShotAdmissible Fast G proj2) ε := by
  intro hsec
  obtain ⟨decode, -⟩ := hguess
  have hadv := advantage_singleGuess_ge From2NextLongs G proj2 decode.reconstruct hproj
    (fun s => ⟨decode.witness s, decode.complete s⟩)
  have hle := hsec _ ⟨N, inferInstance, decode.reconstruct, decode.complexity, rfl⟩
  exact (hε.trans_le hadv).not_ge hle

/--
for us it matters more in the contrapositive side:
if G is proven & secure against SingleShotAdmissible (so no admissible
single-shot adversary achieves advantage > E),
then no fast N -guess recovery algorithm exists.
-/
theorem not_haveToGuess_of_secure
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : SeedPair → TwoOutputs)
    (Fast : DecoderXoro)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    (N : Nat) [NeZero N]
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (ε : ℝ≥0)
    (hε : (ε : ℝ) < advantageGap Out N)
    (hsec : G.Secure (SingleShotAdmissible Fast G proj2) ε) :
    ¬ HaveToGuessXTimes From2NextLongs Fast N :=
  fun hguess =>
    notSecure_of_guessBound From2NextLongs Fast G proj2 N hproj hguess ε hε hsec


theorem fintypeCard_u64 : Fintype.card u64 = 2 ^ 64 := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]

public theorem card_In2 : Fintype.card SeedPair = 2 ^ 128 := by
  simp only [SeedPair, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out3 : Fintype.card ThreeOutputs = 2 ^ 192 := by
  simp only [ThreeOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out4 : Fintype.card FourOutputs = 2 ^ 256 := by
  simp only [FourOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

@[expose] public def next64TripleGen : Generator SeedPair ThreeOutputs := ⟨next64DoubleThenOne⟩
@[expose] public def next64QuadrupleGen : Generator SeedPair FourOutputs := ⟨next64DoubleThenTwo⟩

theorem notSecure_of_hypothesis_2pow39 (Fast : DecoderXoro) :
    Hypothesis_2pow39 originalNext64Pair Fast →
    Next64Twice_2pow39 next64TripleGen Fast := by
  intro hguess ε hε
  have : NeZero (2 ^ 39) := ⟨by norm_num⟩
  refine notSecure_of_guessBound
    originalNext64Pair Fast next64TripleGen firstTwoOfThree (2 ^ 39)
    next64Triple_proj hguess ε ?_
  rw [advantageGap, card_In2, card_Out3]
  push_cast at hε ⊢; norm_num at hε ⊢; linarith

theorem notSecure_of_hypothesis_below_2pow40 (Fast : DecoderXoro) :
    Hypothesis_Sub2pow40 originalNext64Pair Fast →
    Next64Twice_2pow40_sub1 next64QuadrupleGen Fast := by
  rintro ⟨N, hNpos, hNlt, hguess⟩
  have : NeZero N := ⟨by omega⟩
  refine notSecure_of_guessBound
    originalNext64Pair Fast next64QuadrupleGen firstTwoOfFour N
    next64Quadruple_proj hguess ((2 ^ 40 : ℝ≥0)⁻¹) ?_
  have hinv : (((2 ^ 40 - 1 : Nat) : ℝ))⁻¹ ≤ (N : ℝ)⁻¹ :=
    (inv_le_inv₀ (by norm_num) (Nat.cast_pos.mpr hNpos)).mpr
      (by exact_mod_cast (by omega : N ≤ 2 ^ 40 - 1))
  rw [advantageGap, card_In2, card_Out4]
  push_cast at hinv ⊢; norm_num at hinv ⊢; linarith

theorem notSecure_of_hypothesis_2pow40_sub_one (Fast : DecoderXoro) :
    Hypothesis_2pow40_sub1 originalNext64Pair Fast →
    Next64Twice_2pow40_sub1 next64QuadrupleGen Fast :=
  fun hguess => notSecure_of_hypothesis_below_2pow40 Fast
    ⟨2 ^ 40 - 1, by norm_num, by norm_num, hguess⟩
