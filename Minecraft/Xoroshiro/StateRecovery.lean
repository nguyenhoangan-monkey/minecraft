module

import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.LinearCarry
import Minecraft.Xoroshiro.StateRecovery.Pruning
import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron
import Minecraft.Xoroshiro.StateRecovery.Unranker
import Minecraft.Xoroshiro.StateRecovery.CounterExamples
public import Minecraft.Xoroshiro.StateRecovery.Bounds


open scoped NNReal

public section

/--
Any set `G` of `≤ k` linear combinations of seed and carry bits that uniquely
determines the state in our math model compiles into an executable `ast` decoder
that cracks Xoroshiro in at most `2^k` guesses.
-/
theorem conjecture1a_noprune_proof
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs ast (2 ^ k) :=
  haveToGuessXTimes_of_solvesLCS k G hcard hsol

/--
Assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
of seed and carry bits that uniquely determines the state compiles into a
`PrunedCircuitIRFast UFast` decoder that cracks Xoroshiro in at most `2^k` guesses.
-/
theorem conjecture1a_proof (UFast : UnrankerClass) (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ k) :=
  haveToGuessXTimes_pruned_of_solvesLCS UFast hraw k G hcard hsol

theorem conjecture1b_proof (UFast : UnrankerClass) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs ast (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) :=
  calibration40 UFast hraw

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
theorem conjecture1c_proof (k : Nat) :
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

theorem conjecture1d_proof (UFast : UnrankerClass)
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) :=
  prunedSub40Hook UFast circ h hk U hfast

theorem conjecture1e_proof (UFast : UnrankerClass)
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
  generalPrunedHook UFast N k circ h hk U hfast

theorem conjecture2b_proof (maxGates : Nat) :
    ∃ ConcreteUFast : UnrankerClass, Conjecture2b_ConcreteCostClass ConcreteUFast maxGates :=
  exists_concreteCostClass maxGates

theorem conjecture3a_proof (a b cin : Bool) :
    let cout := (a && b) || (a && cin) || (b && cin)
    InTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true :=
  localAdderLaw a b cin

/--
There exists a finite list `cs` of tetrahedron/triangle constraints in the
affine span of `(TwoOutputs, w)` such that every true 128-bit seed witness satisfies `cs`
(100% seed coverage — zero eligible seeds dropped).
-/
theorem conjecture3b_proof :
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      ∀ s : SeedPair,
        SatisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ mkXoroshiroSolution circ h).witness s) = true :=
  exists_relaxationSoundness

theorem conjecture4a_proof :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => SatisfiesPolytope cs out w = true).card ≤ N :=
  exists_worstCaseVolume

theorem conjecture4b_proof :
    ∃ (UFast : UnrankerClass) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N),
        (∀ s : SeedPair,
          SatisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ mkXoroshiroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => SatisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ SatisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  exists_fastTetraUnranker

theorem john_seed_sub2pow40_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      Hypothesis_Sub2pow40 From2NextLongs (PrunedCircuitIRFast UFast) ∧
      Next64Twice_2pow40_sub1 next64QuadrupleGen (PrunedCircuitIRFast UFast) :=
  ⟨ConcreteUFast tetraMaxGates, concreteCostClass tetraMaxGates, JohnSeedBound.sub2pow40⟩

theorem john_seed_tier1_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedBound UFast tetraN :=
  JohnSeedBound.tier1.exists_concrete

theorem john_seed_2pow39_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedBound UFast (2 ^ 39) :=
  JohnSeedBound.bound_2pow39.exists_concrete

theorem john_seed_tier2_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedBound UFast tetraN38 :=
  JohnSeedBound.tier2.exists_concrete

theorem john_seed_2pow38_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedBound UFast (2 ^ 38) :=
  JohnSeedBound.bound_2pow38.exists_concrete

theorem john_seed_tier3_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates148 ∧
      JohnSeedBound UFast tetraN148 :=
  JohnSeedBound.tier3.exists_concrete

theorem john_seed_almost37_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates148 ∧
      JohnSeedBound UFast ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  JohnSeedBound.almost37.exists_concrete

end
