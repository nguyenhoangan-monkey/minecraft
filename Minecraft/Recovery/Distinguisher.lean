module

public import Cslib.Crypto.Primitives.PRG.Defs
import Cslib.Crypto.Primitives.PRG.Basic

public import Minecraft.Recovery.Bound

namespace Recovery

open Cslib.Crypto.PRG
open Cslib.Probability.PMF
open scoped NNReal

variable {State Obs : Type}

-- CSlib `PRGToOneWay`: one guess `g : Fin N`, one `decode`, then test `G`.
open Classical in
noncomputable def singleGuessPrgToOneWay
    {Out : Type*}
    {N : Nat} [NeZero N]
    (G : Generator State Out)
    (proj : Out → Obs)
    (decode : Obs → Fin N → State) : Adversary Out :=
  fun out =>
    (uniformOfFintype (Fin N)).map fun g =>
      decide (G (decode (proj out) g) = out)

-- Single-shot distinguishers backed by a `Fast` decoder.
-- `Fast` bounds per-guess work (for example O(1) gates), not `N`,
-- so two guesses cannot hide a 2^48 precomputation.
public def SingleShotAdmissible
    {Out : Type*}
    (Fast : perGuessCostClass State Obs)
    (G : Generator State Out)
    (proj : Out → Obs) : Adversary Out → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : Obs → Fin N → State),
    Fast N decode ∧ adv = singleGuessPrgToOneWay G proj decode

public abbrev ProjectsTo {Out : Type*} (G : Generator State Out) (proj : Out → Obs)
    (f : State → Obs) : Prop :=
  ∀ s, proj (G s) = f s

def RecoversIn {N : Nat} (decode : Obs → Fin N → State) (f : State → Obs) : Prop :=
  ∀ s, ∃ g : Fin N, decode (f s) g = s

def RejectsOutOfRange
    {Seed Output : Type*} (G : Generator Seed Output) (adv : Adversary Output) : Prop :=
  ∀ out, out ∉ Set.range G → adv out true = 0

public noncomputable abbrev advantageGap (State Out : Type*) [Fintype State] [Fintype Out]
    (B : ℝ) : ℝ :=
  B⁻¹ - (Fintype.card State : ℝ) / (Fintype.card Out : ℝ)

/--
If we actually brute force or do whatever intelligent to reverse
the RNG, decode is guaranteed to return s for
at least one guess index of "bound", picking a guess g uniformly
at random hits go with probability 1/"bound"

> 1/"bounds of searched cases" ≤ probability
-/
lemma probability_gt_1_over_bound
    [Fintype State] [Nonempty State]
    {Out : Type*} [Fintype Out] [Nonempty Out]
    (f : State → Obs)
    (G : Generator State Out)
    (proj : Out → Obs)
    {N : Nat} [NeZero N]
    (decode : Obs → Fin N → State)
    (hproj : ProjectsTo G proj f)
    (hrec : RecoversIn decode f) :
    (N : ℝ)⁻¹ ≤
      (G.realExperiment (singleGuessPrgToOneWay G proj decode) true).toReal := by
  have hpt : ∀ s : State,
      (N : ENNReal)⁻¹ ≤ singleGuessPrgToOneWay G proj decode (G s) true := by
    intro s
    obtain ⟨g₀, hg₀⟩ := hrec s
    rw [singleGuessPrgToOneWay, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ g₀)
    simp [hproj s, hg₀, uniformOfFintype_apply]
  have hENN : (N : ENNReal)⁻¹ ≤
      G.realExperiment (singleGuessPrgToOneWay G proj decode) true := by
    rw [Generator.realExperiment, Generator.outputDist, PMF.bind_map, PMF.bind_apply,
      ← one_mul (N : ENNReal)⁻¹, ← PMF.tsum_coe (uniformOfFintype State),
      ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun s => by gcongr; exact hpt s
  simpa using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hENN

/--
Any adversary that rejects all outputs outside `Set.range G` has ideal
acceptance probability at most `|Seed| / |Output|`.
This is a CSlib thing, see below for explanation that makes more sense
-/
lemma idealExperiment_le_of_support_range
    {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output)
    (adv : Adversary Output)
    (hzero : RejectsOutOfRange G adv) :
    (Generator.idealExperiment adv true).toReal ≤
      (Fintype.card Seed : ℝ) / (Fintype.card Output : ℝ) := by
  classical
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
lemma probability_lt_input_over_output
    [Fintype State] [Nonempty State]
    {Out : Type*} [Fintype Out] [Nonempty Out]
    (G : Generator State Out)
    (proj : Out → Obs)
    {N : Nat} [NeZero N]
    (decode : Obs → Fin N → State) :
    (Generator.idealExperiment (singleGuessPrgToOneWay G proj decode) true).toReal ≤
      (Fintype.card State : ℝ) / (Fintype.card Out : ℝ) := by
  refine idealExperiment_le_of_support_range G _ fun out hout => ?_
  rw [singleGuessPrgToOneWay, PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun g => by
    simp [show G (decode (proj out) g) ≠ out from fun heq => hout ⟨_, heq⟩]

/--
Isolates the pure information-theoretic math
(no complexity classes, no costBoundedReconstructor, no G.Secure,
no proof by contradiction). this makes the proof below much simpler.

Essentially it's a synthesis of:
> 1/"bounds of searched cases" ≤ probability
> probability ≤ "all the valid inputs"/"all the valid outputs"
-/
lemma advantage_singleGuess_ge
    [Fintype State] [Nonempty State]
    {Out : Type*} [Fintype Out] [Nonempty Out]
    (f : State → Obs)
    (G : Generator State Out)
    (proj : Out → Obs)
    {N : Nat} [NeZero N]
    (decode : Obs → Fin N → State)
    (hproj : ProjectsTo G proj f)
    (hrec : RecoversIn decode f) :
    advantageGap State Out N ≤
      G.advantage (singleGuessPrgToOneWay G proj decode) :=
  (sub_le_sub
    (probability_gt_1_over_bound f G proj decode hproj hrec)
    (probability_lt_input_over_output G proj decode)).trans (le_abs_self _)

/--
combining both, it mean that Having an guess bound N recovery algorithm
automatically means we found an advantage of
1/"bound" - "all the valid inputs"/"all outputs, including flawed"
-/
public theorem notSecure_of_guessBound
    [Fintype State] [Nonempty State]
    {Out : Type*} [Fintype Out] [Nonempty Out]
    (f : State → Obs)
    (Fast : perGuessCostClass State Obs)
    (G : Generator State Out)
    (proj : Out → Obs)
    (N : Nat) [NeZero N]
    (hproj : ProjectsTo G proj f)
    (hguess : HaveToGuessXTimes f Fast N)
    (ε : ℝ≥0)
    (hε : (ε : ℝ) < advantageGap State Out N) :
    ¬ G.Secure (SingleShotAdmissible Fast G proj) ε := by
  intro hsec
  obtain ⟨decode, -⟩ := hguess
  have hadv := advantage_singleGuess_ge f G proj decode.reconstruct hproj
    (fun s => ⟨decode.witness s, decode.complete s⟩)
  have hle := hsec _ ⟨N, inferInstance, decode.reconstruct, decode.complexity, rfl⟩
  exact (hε.trans_le hadv).not_ge hle

public theorem notSecure_of_recoveryBound
    [Fintype State] [Nonempty State]
    {Out : Type*} [Fintype Out] [Nonempty Out]
    {f : State → Obs} {Fast : perGuessCostClass State Obs} {B : ℝ}
    (G : Generator State Out) (proj : Out → Obs)
    (hproj : ProjectsTo G proj f)
    (h : RecoveryBound f Fast B)
    (ε : ℝ≥0) (hε : (ε : ℝ) < advantageGap State Out B) :
    ¬ G.Secure (SingleShotAdmissible Fast G proj) ε :=
  let ⟨N, hpos, hN, hguess⟩ := h
  have : NeZero N := ⟨hpos.ne'⟩
  notSecure_of_guessBound f Fast G proj N hproj hguess ε
    (hε.trans_le (sub_le_sub_right (inv_anti₀ (by exact_mod_cast hpos) hN) _))

end Recovery
