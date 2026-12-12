module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.FinEnum
import Cslib.Crypto.Primitives.PRG.Basic

import Minecraft.Reference
import Minecraft.Reconstructor

-- sugar
abbrev Out2  := u64 × u64
abbrev Out3  := u64 × u64 × u64
abbrev Out4  := u64 × u64 × u64 × u64
abbrev In2   := u64 × u64
abbrev State := Out2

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
def next64Double (s : In2) : Out2 :=
  (do
    let out1 ← next64
    let out2 ← next64
    return (out1, out2)
  ).run' s
theorem «next64Double_iff_From2NextLongs» :
  next64Double = From2NextLongs := by rfl

-- triple is double + next64
-- (a, (b, c)))
def next64Triple (s : In2) : Out3 :=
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
def next64Quadruple (s : In2) : Out4 :=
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



-- # 0a. Hypothesis
-- there are many hypothesis variants here
-- the first is *civilian*, or the bound of a seed-recovery algorithm
-- of you guessing below 2^40 times
abbrev DecoderXoro :=
  DecoderClass In2 Out2

abbrev BoundedDecoderXoro
    (From2NextLongs : In2 → Out2) (Bound : DecoderXoro) (N : Nat) :=
  BoundedReconstructor From2NextLongs Bound N

def Hypothesis_Sub2pow40
    (From2NextLongs : In2 → Out2) (Fast : DecoderXoro) : Prop :=
  ∃ (N : Nat), 0 < N ∧ N < 2 ^ 40 ∧
    HaveToGuessXTimes From2NextLongs Fast N

def Hypothesis_2pow40_sub1
    (From2NextLongs : In2 → Out2) (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 40 - 1)

def Hypothesis_2pow39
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
def SingleShotAdmissible
    {Out : Type*} [DecidableEq Out]
    (Fast : DecoderXoro)
    (G : Generator In2 Out)
    (proj2 : Out → Out2) : Adversary Out → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : Out2 → Fin N → In2),
    Fast N decode ∧ adv = singleGuessAdversary G proj2 decode


-- the second is *military*, or the more restricted bounds enforced
-- by the computational constraints in CSlib

-- For any threshold below (1 / 2^39) - (1 / 2^64)
-- there exists a fast single-guess distinguisher that tells
-- real 3-output sequences apart from random ones
-- with an advantage greater than that threshold.
def Next64Twice_2pow39
    (From3NextLongs : Generator In2 Out3)
    (Fast : DecoderXoro) : Prop :=
  ∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ From3NextLongs.Secure
        (SingleShotAdmissible Fast From3NextLongs (fun o => (o.1, o.2.1))) ε

-- There exists a fast single-guess distinguisher that tells
-- real 4-output sequences apart from random ones
-- with an advantage strictly greater than 1 / 2^40
def Next64Twice_2pow40_sub1
    (From4NextLongs : Generator In2 Out4)
    (Fast : DecoderXoro) : Prop :=
  ¬ From4NextLongs.Secure
      (SingleShotAdmissible Fast From4NextLongs (fun o => (o.1, o.2.1)))
      ((2 ^ 40 : ℝ≥0)⁻¹)


-- # 1. why should we care?
-- if the civilian solution exists, then the military invariant exists
-- if the military invariant don't exist, then you can get rid of it
-- we need to link them together for the contrapositive
-- this is a glue theorem essentially

/-- General quantitative link: any `N`-guess recovery bound on `From2NextLongs`
    breaks `G.Secure` on an expanding `G` at advantage `1 / N - |In2| / |Out|`. -/
theorem Bridge_NotSecureOfGuessBound
    {Out : Type*} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (From2NextLongs : In2 → Out2)
    (Fast : DecoderXoro)
    (G : Generator In2 Out)
    (proj2 : Out → Out2)
    (N : Nat) [NeZero N] :
  (∀ s, proj2 (G s) = From2NextLongs s) →
  HaveToGuessXTimes From2NextLongs Fast N →
  ∀ ε : ℝ≥0,
    (ε : ℝ) < (N : ℝ)⁻¹ - (Fintype.card In2 : ℝ) / (Fintype.card Out : ℝ) →
    ¬ G.Secure (SingleShotAdmissible Fast G proj2) ε := by sorry



-- abstracting for CSlib's Generator
def next64TripleGen : Generator In2 Out3 := ⟨next64Triple⟩
def next64QuadrupleGen : Generator In2 Out4 := ⟨next64Quadruple⟩

-- specific lowering
theorem Bridge_2pow39 (Fast : DecoderXoro) :
  Hypothesis_2pow39 next64Double Fast →
  Next64Twice_2pow39 next64TripleGen Fast := by sorry

theorem Bridge_2pow40_sub1 (Fast : DecoderXoro) :
  Hypothesis_2pow40_sub1 next64Double Fast →
  Next64Twice_2pow40_sub1 next64QuadrupleGen Fast := by sorry

theorem Bridge_Sub2pow40 (Fast : DecoderXoro) :
  Hypothesis_Sub2pow40 next64Double Fast →
  Next64Twice_2pow40_sub1 next64QuadrupleGen Fast := by sorry


-- 2.
