module

public import Cslib.Crypto.Primitives.PRG.Defs
import Cslib.Crypto.Primitives.PRG.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

public structure GuessInversion {Secret Obs : Type} (f : Secret → Obs) (Guess : Type) where
  reconstruct : Obs → Guess → Secret
  witness     : Secret → Guess
  complete    : ∀ s : Secret, reconstruct (f s) (witness s) = s

public abbrev perGuessCostClass (Seed Obs : Type*) :=
  ∀ (N : Nat), (Obs → Fin N → Seed) → Prop

@[expose] public def HaveToGuessXTimes
    {Seed Obs : Type} (f : Seed → Obs) (Fast : perGuessCostClass Seed Obs) (N : Nat) : Prop :=
  ∃ R : GuessInversion f (Fin N), Fast N R.reconstruct

open Cslib.Crypto.PRG
open Cslib.Probability.PMF
open scoped NNReal

def RejectsOutOfRange
    {Seed Out : Type*} (G : Generator Seed Out) (adv : Adversary Out) : Prop :=
  ∀ out, out ∉ Set.range G → adv out true = 0

lemma realExperiment_ge_of_pointwise
    {Seed Out : Type*} [Fintype Seed] [Nonempty Seed]
    (G : Generator Seed Out) (adv : Adversary Out) (p : ENNReal)
    (hpt : ∀ s : Seed, p ≤ adv (G s) true) :
    p.toReal ≤ (G.realExperiment adv true).toReal := by
  have hENN : p ≤ G.realExperiment adv true := by
    rw [Generator.realExperiment, Generator.outputDist, PMF.bind_map, PMF.bind_apply,
      ← one_mul p, ← PMF.tsum_coe (uniformOfFintype Seed), ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun s => by gcongr; exact hpt s
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hENN

lemma idealExperiment_mono
    {Out : Type*} [Fintype Out] [Nonempty Out]
    {adv₁ adv₂ : Adversary Out}
    (hpt : ∀ out : Out, adv₁ out true ≤ adv₂ out true) :
    (Generator.idealExperiment adv₁ true).toReal ≤
      (Generator.idealExperiment adv₂ true).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (by
      simp only [Generator.idealExperiment, PMF.bind_apply]
      exact tsum_le_tsum fun out => by gcongr; exact hpt out)

lemma idealExperiment_le_of_rejectsOutOfRange
    {Seed Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Out] [Nonempty Out]
    (G : Generator Seed Out)
    (adv : Adversary Out)
    (hzero : RejectsOutOfRange G adv) :
    (Generator.idealExperiment adv true).toReal ≤
      (Fintype.card Seed : ℝ) / (Fintype.card Out : ℝ) := by
  classical
  have hle : ∀ out : Out, adv out true ≤ G.rangeAdversary out true := fun out => by
    by_cases h : out ∈ Set.range G
    · simp [Generator.rangeAdversary, Generator.rangeTest,
        decide_eq_true (Set.mem_range.mp h), PMF.pure_apply, PMF.coe_le_one]
    · simp [hzero out h]
  have hrange : (Generator.idealExperiment adv true).toReal ≤
      Nat.card (Set.range G) / (Fintype.card Out : ℝ) := by
    rw [← G.idealExperiment_rangeAdversary]
    exact idealExperiment_mono hle
  have hcard : Nat.card (Set.range G) ≤ Fintype.card Seed := by
    simpa using Finite.card_range_le G
  exact hrange.trans (by gcongr)


open Classical in
noncomputable def singleGuessAdversary
    {Seed Obs : Type} {Out : Type*}
    {N : Nat} [NeZero N]
    (G : Generator Seed Out)
    (proj : Out → Obs)
    (decode : Obs → Fin N → Seed) : Adversary Out :=
  fun out =>
    (uniformOfFintype (Fin N)).map fun g =>
      decide (G (decode (proj out) g) = out)

public def SingleShotAdmissible
    {Seed Obs : Type} {Out : Type*}
    (Fast : perGuessCostClass Seed Obs)
    (G : Generator Seed Out)
    (proj : Out → Obs) : Adversary Out → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : Obs → Fin N → Seed),
    Fast N decode ∧ adv = singleGuessAdversary G proj decode

public noncomputable abbrev advantageGap (Seed : Type) [Fintype Seed] (Out : Type*) [Fintype Out]
    (N : Nat) : ℝ :=
  (N : ℝ)⁻¹ - (Fintype.card Seed : ℝ) / (Fintype.card Out : ℝ)

section Experiment

variable {Seed Obs : Type} [Fintype Seed] [Nonempty Seed]
  {Out : Type*} [Fintype Out] [Nonempty Out]
  (G : Generator Seed Out) (proj : Out → Obs)
  {N : Nat} [NeZero N]

omit [Fintype Out] [Nonempty Out] in
lemma realExperiment_singleGuess_ge (R : GuessInversion (proj ∘ G) (Fin N)) :
    (N : ℝ)⁻¹ ≤
      (G.realExperiment (singleGuessAdversary G proj R.reconstruct) true).toReal := by
  have hpt : ∀ s : Seed,
      (N : ENNReal)⁻¹ ≤ singleGuessAdversary G proj R.reconstruct (G s) true := by
    intro s
    have hs : R.reconstruct (proj (G s)) (R.witness s) = s := R.complete s
    rw [singleGuessAdversary, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ (R.witness s))
    simp [hs, uniformOfFintype_apply]
  simpa using realExperiment_ge_of_pointwise G _ (N : ENNReal)⁻¹ hpt

lemma idealExperiment_singleGuess_le (decode : Obs → Fin N → Seed) :
    (Generator.idealExperiment (singleGuessAdversary G proj decode) true).toReal ≤
      (Fintype.card Seed : ℝ) / (Fintype.card Out : ℝ) := by
  have hrej : RejectsOutOfRange G (singleGuessAdversary G proj decode) := by
    intro out hout
    rw [singleGuessAdversary, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun g => by
      simp [show G (decode (proj out) g) ≠ out from fun heq => hout ⟨_, heq⟩]
  exact idealExperiment_le_of_rejectsOutOfRange G _ hrej

lemma advantage_singleGuess_ge (R : GuessInversion (proj ∘ G) (Fin N)) :
    advantageGap Seed Out N ≤
      G.advantage (singleGuessAdversary G proj R.reconstruct) := by
  let adv := singleGuessAdversary G proj R.reconstruct
  have hreal : (N : ℝ)⁻¹ ≤ (G.realExperiment adv true).toReal :=
    realExperiment_singleGuess_ge G proj R
  have hideal : (Generator.idealExperiment adv true).toReal ≤
      (Fintype.card Seed : ℝ) / (Fintype.card Out : ℝ) :=
    idealExperiment_singleGuess_le G proj R.reconstruct
  have hsub : advantageGap Seed Out N ≤
      (G.realExperiment adv true).toReal - (Generator.idealExperiment adv true).toReal :=
    sub_le_sub hreal hideal
  exact hsub.trans (le_abs_self _)

variable {G proj} in
public theorem notSecure_of_guessBound {f : Seed → Obs} {Fast : perGuessCostClass Seed Obs}
    (hproj : proj ∘ G = f) (hguess : HaveToGuessXTimes f Fast N) :
    ∀ ε : ℝ≥0, (ε : ℝ) < advantageGap Seed Out N →
      ¬ G.Secure (SingleShotAdmissible Fast G proj) ε := by
  subst hproj
  intro ε hε hsec
  obtain ⟨R, hfast⟩ := hguess
  let adv := singleGuessAdversary G proj R.reconstruct
  have hadm : SingleShotAdmissible Fast G proj adv :=
    ⟨N, inferInstance, R.reconstruct, hfast, rfl⟩
  have hge : advantageGap Seed Out N ≤ G.advantage adv :=
    advantage_singleGuess_ge G proj R
  have hle : G.advantage adv ≤ (ε : ℝ) :=
    hsec adv hadm
  exact (hε.trans_le hge).not_ge hle

end Experiment
