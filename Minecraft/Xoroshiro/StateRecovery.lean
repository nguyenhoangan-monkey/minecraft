module

public import Minecraft.Xoroshiro.StateRecovery.Statements
public import Minecraft.Xoroshiro.StateRecovery.LinearCarry
public import Minecraft.Xoroshiro.StateRecovery.Pruning
public import Minecraft.Xoroshiro.StateRecovery.Tetrahedron
public import Minecraft.Xoroshiro.StateRecovery.Unranker
public import Minecraft.Xoroshiro.StateRecovery.Counterexamples
public import Minecraft.Xoroshiro.StateRecovery.Bounds


open scoped NNReal

public section

/--
Any set `G` of `≤ k` linear combinations of seed and carry bits that uniquely
determines the state in our math model compiles into an executable `ast` decoder
that cracks Xoroshiro in at most `2^k` guesses.
-/
theorem no_prune_LCS_realizability_conjecture
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (ast xoroshiroSystem xoroshiroModel) (2 ^ k) :=
  haveToGuessXTimes_of_solvesLCS k G hcard hsol

/--
Assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
of seed and carry bits that uniquely determines the state compiles into a
`PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast` decoder that cracks Xoroshiro in at most `2^k` guesses.
-/
theorem LCS_realizability_conjecture (UFast : UnrankerClass TwoOutputs) (hraw : AllowsRawUnrank UFast)
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ k) :=
  haveToGuessXTimes_pruned_of_solvesLCS UFast hraw k G hcard hsol

theorem calibration_40_conjecture (UFast : UnrankerClass TwoOutputs) (hraw : AllowsRawUnrank UFast) :
    SolvesNamedMask xoroshiroSystem 40 ∧
    HaveToGuessXTimes From2NextLongs (ast xoroshiroSystem xoroshiroModel) (2 ^ 40) ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ 40) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) :=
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
theorem mask_sufficiency_conjecture (k : Nat) :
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

theorem pruned_sub40_hook_conjecture (UFast : UnrankerClass TwoOutputs)
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = 40)
    (U : VerifiedUnranker From2NextLongs (hk ▸ mkXoroshiroSolution circ h).witness (2 ^ 39))
    (hfast : UFast (2 ^ 39) 40 U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) :=
  prunedSub40Hook UFast circ h hk U hfast

theorem pruned_hook_any_volume_conjecture (UFast : UnrankerClass TwoOutputs)
    (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker From2NextLongs (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast xoroshiroSystem xoroshiroModel UFast) next64QuadrupleGen firstTwoOfFour) ε) :=
  generalPrunedHook UFast N k circ h hk U hfast

theorem concrete_cost_class_conjecture (maxGates : Nat) :
    ∃ ConcreteUFast : UnrankerClass TwoOutputs, ConcreteCostClass ConcreteUFast maxGates :=
  exists_concreteCostClass TwoOutputs maxGates

theorem local_adder_law_conjecture (a b cin : Bool) :
    let cout := (a && b) || (a && cin) || (b && cin)
    inTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true :=
  localAdderLaw a b cin

/--
There exists a finite list `cs` of tetrahedron/triangle constraints in the
affine span of `(TwoOutputs, w)` such that every true 128-bit seed witness satisfies `cs`
(100% seed coverage — zero eligible seeds dropped).
-/
theorem relaxation_soundness_conjecture :
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      ∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ mkXoroshiroSolution circ h).witness s) = true :=
  exists_relaxationSoundness

theorem worst_case_volume_conjecture :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  exists_worstCaseVolume

theorem fast_tetra_unranker_conjecture :
    ∃ (UFast : UnrankerClass TwoOutputs) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnranker From2NextLongs (hk ▸ mkXoroshiroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ mkXoroshiroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  exists_fastTetraUnranker

theorem john_seed_2pow39_proof :
    ∃ UFast : UnrankerClass TwoOutputs,
      ConcreteCostClass UFast 16 ∧
      JohnSeedBound UFast (2 ^ 39) :=
  john_seed_theorem (JohnSeedBound.tri3.mono (by positivity) (by norm_num))

theorem john_seed_2pow38_proof :
    ∃ UFast : UnrankerClass TwoOutputs,
      ConcreteCostClass UFast 32 ∧
      JohnSeedBound UFast (2 ^ 38) :=
  john_seed_theorem (JohnSeedBound.coupled14.mono (by positivity) (by norm_num))

theorem john_seed_almost37_proof :
    ∃ UFast : UnrankerClass TwoOutputs,
      ConcreteCostClass UFast 64 ∧
      JohnSeedBound UFast ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  john_seed_theorem (JohnSeedBound.coupled18.mono (by positivity) JohnSeedBound.tetraN148_le_two_rpow)

end
