module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.FinEnum
public import Cslib.Crypto.Primitives.PRG.Basic

public import Minecraft.Reference
public import Minecraft.Reconstructor

-- sugar
public abbrev In2  := u64 × u64
public abbrev Out2 := u64 × u64
public abbrev Out3 := u64 × u64 × u64
public abbrev Out4 := u64 × u64 × u64 × u64
public abbrev State := Out2

-- # 0. Definition and new types
-- since 2 input -> 2 output is bijective, this means that guessing
-- any given output pairs have an input. we want to "demostrate"
-- that our reversing algorithm is intelligent. if we ask the rng
-- to generate again, guessing correctly 3 outputs of 2 input
-- randomly without real knowledge of rng is 1/2^64, with a
-- resolution of 1 bit.

-- because our 2^40 solution is efficient, we would instead guess
-- with a probability of 1/2^40.

-- however it can't tell whether the solution is 2^39 or 1^40-1.
-- for 4 outputs of 2 inputs, the "resolution" of best lower bound is
-- better, down to 1/2^64 of 1 bit = one case


-- our OG algorithm
-- (a, b)
public def next64Double (s : In2) : Out2 :=
  (do
    let out1 ← next64
    let out2 ← next64
    return (out1, out2)
  ).run' s
public theorem «next64Double_iff_From2NextLongs» :
  next64Double = From2NextLongs := by rfl

-- triple is double + next64
-- (a, (b, c)))
public def next64Triple (s : In2) : Out3 :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    return (out1, out2, out3)
  ).run' s
theorem next64Triple_fst : ∀ s,
    (next64Triple s).1 = (next64Double s).1 ∧
    (next64Triple s).2.1 = (next64Double s).2 := by
  intro s
  exact ⟨rfl, rfl⟩

-- quadruple is double + next64 + next64
-- (a, (b, (c, d)))
public def next64Quadruple (s : In2) : Out4 :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    let out4 ← next64
    return (out1, out2, out3, out4)
  ).run' s
theorem next64Quadruple_fst : ∀ s,
    (next64Quadruple s).1 = (next64Double s).1 ∧
    (next64Quadruple s).2.1 = (next64Double s).2 := by
  intro s
  exact ⟨rfl, rfl⟩

-- quadruple is triple + next64  :D
theorem next64Quadruple_fst3 : ∀ s,
    (next64Quadruple s).1 = (next64Triple s).1 ∧
    (next64Quadruple s).2.1 = (next64Triple s).2.1 ∧
    (next64Quadruple s).2.2.1 = (next64Triple s).2.2 := by
  intro s
  exact ⟨rfl, rfl, rfl⟩

-- projections, help to shorten proofs significantly
public abbrev proj3to2 (o : Out3) : Out2 := (o.1, o.2.1)
public abbrev proj4to2 (o : Out4) : Out2 := (o.1, o.2.1)

public theorem next64Triple_proj (s : In2) :
    proj3to2 (next64Triple s) = next64Double s := by rfl

public theorem next64Quadruple_proj (s : In2) :
    proj4to2 (next64Quadruple s) = next64Double s := by rfl


-- # 0a. Hypothesis
-- there are many hypothesis variants here
-- the first is *civilian*, or the bound of a seed-recovery algorithm
-- of you guessing below 2^40 times
public abbrev DecoderXoro :=
  DecoderClass In2 Out2

abbrev BoundedDecoderXoro
    (From2NextLongs : In2 → Out2) (Bound : DecoderXoro) (N : Nat) :=
  BoundedReconstructor From2NextLongs Bound N

public def Hypothesis_Sub2pow40
    (From2NextLongs : In2 → Out2) (Fast : DecoderXoro) : Prop :=
  ∃ (N : Nat), 0 < N ∧ N < 2 ^ 40 ∧
    HaveToGuessXTimes From2NextLongs Fast N

public abbrev Hypothesis_2pow40_sub1
    (From2NextLongs : In2 → Out2) (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 40 - 1)

public abbrev Hypothesis_2pow39
    (From2NextLongs : In2 → Out2) (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 39)


-- then, this is the transition where you formalize this against
-- reasonable workarounds.
open Cslib.Crypto.PRG
open Cslib.Probability.PMF
open scoped NNReal

-- this is where you essentially make an "anticheat" by only allow
-- one guess `g : Fin N`, run `decode` once and check `G`.
-- More precisely this is the PRGToOneWay of CSlib
noncomputable def singleGuessAdversary
    {Out : Type*} [DecidableEq Out]
    {N : Nat} [NeZero N]
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    (decode : Out2 → Fin N → In2) : Adversary Out :=
  fun out =>
    (uniformOfFintype (Fin N)).map fun g =>
      decide (G (decode (proj2 out) g) = out)

-- single-shot distinguishers backed by a `Fast` decoder.
-- Fast bounds per-guess work (e.g. O(1) gates), NOT `N`
-- so you don't get situation where you offer 2 guesses
-- and precompute 2^48 times
public def SingleShotAdmissible
    {Out : Type*} [DecidableEq Out]
    (Fast : DecoderXoro)
    (G : Generator In2 Out)
    (proj2 : Out → Out2) : Adversary Out → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : Out2 → Fin N → In2),
    Fast N decode ∧ adv = singleGuessAdversary G proj2 decode


-- the second is *military*, or the more restricted bounds enforced
-- by the computational constraints in CSlib

-- For any threshold below (1 / N) - (1 / 2^64)
-- there exists a fast single-guess distinguisher that tells
-- real 3-output sequences apart from random ones
-- with an advantage greater than that threshold.
public def Next64Twice
    (From3NextLongs : Generator In2 Out3)
    (Fast : DecoderXoro) (N : Nat) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ From3NextLongs.Secure
        (SingleShotAdmissible Fast From3NextLongs (fun o => (o.1, o.2.1))) ε

public abbrev Next64Twice_2pow39
    (From3NextLongs : Generator In2 Out3)
    (Fast : DecoderXoro) : Prop :=
  Next64Twice From3NextLongs Fast (2 ^ 39)

-- There exists a fast single-guess distinguisher that tells
-- real 4-output sequences apart from random ones
-- with an advantage strictly greater than 1 / 2^40
public def Next64Twice_2pow40_sub1
    (From4NextLongs : Generator In2 Out4)
    (Fast : DecoderXoro) : Prop :=
  ¬ From4NextLongs.Secure
      (SingleShotAdmissible Fast From4NextLongs (fun o => (o.1, o.2.1)))
      ((2 ^ 40 : ℝ≥0)⁻¹)


@[expose] public def ProjectsTo {Out : Type*} (G : Generator In2 Out) (proj2 : Out → Out2) (f : In2 → Out2) : Prop :=
  ∀ s, proj2 (G s) = f s

def RecoversIn {N : Nat} (decode : Out2 → Fin N → In2) (f : In2 → Out2) : Prop :=
  ∀ s, ∃ g : Fin N, decode (f s) g = s

def RejectsOutOfRange
    {Seed Output : Type*} (G : Generator Seed Output) (adv : Adversary Output) : Prop :=
  ∀ out, out ∉ Set.range G → adv out true = 0

@[expose] public noncomputable def advantageGap (Out : Type*) [Fintype Out] (N : Nat) : ℝ :=
  (N : ℝ)⁻¹ - (Fintype.card In2 : ℝ) / (Fintype.card Out : ℝ)


-- # 1. why should we care?
-- if the civilian solution exists, then the military invariant exists
-- if the military invariant don't exist, then you can get rid of it
-- we need to link them together for the contrapositive
-- this is a glue theorem essentially

/--
If we actually brute force or do whatever intelligent to reverse
the RNG, decode is guaranteed to return s for
at least one guess index of "bound", picking a guess g uniformly
at random hits go with probability 1/"bound"

> 1/"bounds of searched cases" ≤ probability
-/
theorem probability_gt_1_over_bound
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : In2 → Out2)
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    {N : Nat} [NeZero N]
    (decode : Out2 → Fin N → In2)
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hrec : RecoversIn decode From2NextLongs) :
    (N : ℝ)⁻¹ ≤
      (G.realExperiment (singleGuessAdversary G proj2 decode) true).toReal := by
  have hpt : ∀ s : In2,
      (N : ENNReal)⁻¹ ≤ singleGuessAdversary G proj2 decode (G s) true := by
    intro s
    obtain ⟨g₀, hg₀⟩ := hrec s
    rw [singleGuessAdversary, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ g₀)
    simp [hproj s, hg₀, uniformOfFintype_apply]
  have hENN : (N : ENNReal)⁻¹ ≤
      G.realExperiment (singleGuessAdversary G proj2 decode) true := by
    rw [Generator.realExperiment, Generator.outputDist, PMF.bind_map, PMF.bind_apply,
      ← one_mul (N : ENNReal)⁻¹, ← PMF.tsum_coe (uniformOfFintype In2),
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
  have hpt : ∀ out : Output, adv out true ≤ G.rangeAdversary out true := by
    intro out
    by_cases h : out ∈ Set.range G
    · simp [Generator.rangeAdversary, Generator.rangeTest,
        decide_eq_true (Set.mem_range.mp h), PMF.pure_apply, PMF.coe_le_one]
    · simp [hzero out h]
  have hENN : Generator.idealExperiment adv true ≤
      Generator.idealExperiment G.rangeAdversary true := by
    simp only [Generator.idealExperiment, PMF.bind_apply]
    exact tsum_le_tsum fun out => by gcongr; exact hpt out
  calc (Generator.idealExperiment adv true).toReal
      ≤ (Generator.idealExperiment G.rangeAdversary true).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hENN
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
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    {N : Nat} [NeZero N]
    (decode : Out2 → Fin N → In2) :
    (Generator.idealExperiment (singleGuessAdversary G proj2 decode) true).toReal ≤
      (Fintype.card In2 : ℝ) / (Fintype.card Out : ℝ) := by
  refine idealExperiment_le_of_support_range G _ fun out hout => ?_
  rw [singleGuessAdversary, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun g => ?_
  have hne : G (decode (proj2 out) g) ≠ out := fun heq => hout ⟨_, heq⟩
  simp [hne]

/--
Isolates the pure information-theoretic math
(no complexity classes, no BoundedReconstructor, no G.Secure,
no proof by contradiction). this makes the proof below much simpler.

Essentially it's a synthesis of:
> 1/"bounds of searched cases" ≤ probability
> probability ≤ "all the valid inputs"/"all the valid outputs"
-/
theorem advantage_singleGuess_ge
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : In2 → Out2)
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    {N : Nat} [NeZero N]
    (decode : Out2 → Fin N → In2)
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hrec : RecoversIn decode From2NextLongs) :
    advantageGap Out N ≤
      G.advantage (singleGuessAdversary G proj2 decode) :=
  (sub_le_sub
    (probability_gt_1_over_bound From2NextLongs G proj2 decode hproj hrec)
    (probability_lt_input_over_output G proj2 decode)).trans (le_abs_self _)

/--
combining both, it mean that Having an guess bound N recovery algorithm
automatically means we found an advantage of
1/"bound" - "all the valid inputs"/"all outputs, including flawed"
-/
public theorem Bridge_NotSecureOfGuessBound
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : In2 → Out2)
    (Fast : DecoderXoro)
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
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
    (From2NextLongs : In2 → Out2)
    (Fast : DecoderXoro)
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    (N : Nat) [NeZero N]
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (ε : ℝ≥0)
    (hε : (ε : ℝ) < advantageGap Out N)
    (hsec : G.Secure (SingleShotAdmissible Fast G proj2) ε) :
    ¬ HaveToGuessXTimes From2NextLongs Fast N :=
  fun hguess =>
    Bridge_NotSecureOfGuessBound From2NextLongs Fast G proj2 N hproj hguess ε hε hsec


-- abstracting for CSlib's Generator
theorem card_u64 : Fintype.card u64 = 2 ^ 64 := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin,
      fun _ => rfl, fun _ => rfl⟩,
      Fintype.card_fin]

public theorem card_In2 : Fintype.card In2 = 2 ^ 128 := by
  simp only [In2, Fintype.card_prod, card_u64]; norm_num

public theorem card_Out3 : Fintype.card Out3 = 2 ^ 192 := by
  simp only [Out3, Fintype.card_prod, card_u64]; norm_num

public theorem card_Out4 : Fintype.card Out4 = 2 ^ 256 := by
  simp only [Out4, Fintype.card_prod, card_u64]; norm_num

@[expose] public def next64TripleGen : Generator In2 Out3 := ⟨next64Triple⟩
@[expose] public def next64QuadrupleGen : Generator In2 Out4 := ⟨next64Quadruple⟩

-- glue theorem that appllies our Bridge_NotSecureOfGuessBound
-- bound: <=2^39
theorem Bridge_2pow39 (Fast : DecoderXoro) :
    Hypothesis_2pow39 next64Double Fast →
    Next64Twice_2pow39 next64TripleGen Fast := by
  intro hguess ε hε
  have : NeZero (2 ^ 39) := ⟨by norm_num⟩
  refine Bridge_NotSecureOfGuessBound
    next64Double Fast next64TripleGen proj3to2 (2 ^ 39)
    next64Triple_proj hguess ε ?_
  rw [advantageGap, card_In2, card_Out3]
  push_cast at hε ⊢
  norm_num at hε ⊢
  linarith

-- glue theorem that applies our Bridge_NotSecureOfGuessBound
-- bound: <2^40
theorem Bridge_Sub2pow40 (Fast : DecoderXoro) :
    Hypothesis_Sub2pow40 next64Double Fast →
    Next64Twice_2pow40_sub1 next64QuadrupleGen Fast := by
  rintro ⟨N, hNpos, hNlt, hguess⟩
  have : NeZero N := ⟨by omega⟩
  refine Bridge_NotSecureOfGuessBound
    next64Double Fast next64QuadrupleGen proj4to2 N
    next64Quadruple_proj hguess ((2 ^ 40 : ℝ≥0)⁻¹) ?_
  have hN_le : (N : ℝ) ≤ ((2 ^ 40 - 1 : Nat) : ℝ) := by
    exact_mod_cast (show N ≤ 2 ^ 40 - 1 by omega)
  have hinv : (((2 ^ 40 - 1 : Nat) : ℝ))⁻¹ ≤ (N : ℝ)⁻¹ :=
    (inv_le_inv₀ (by norm_num) (Nat.cast_pos.mpr hNpos)).mpr hN_le
  rw [advantageGap, card_In2, card_Out4]
  push_cast at hinv ⊢
  norm_num at hinv ⊢
  linarith

-- glue theorem that applies our Bridge_NotSecureOfGuessBound
-- special: the exact proof for Bridge_Sub2pow40 can also be used
-- for 2 ^ 40 - 1 as it is the largest number smaller than 2^40
theorem Bridge_2pow40_sub1 (Fast : DecoderXoro) :
    Hypothesis_2pow40_sub1 next64Double Fast →
    Next64Twice_2pow40_sub1 next64QuadrupleGen Fast :=
  fun hguess => Bridge_Sub2pow40 Fast
    ⟨2 ^ 40 - 1, by norm_num, by norm_num, hguess⟩
