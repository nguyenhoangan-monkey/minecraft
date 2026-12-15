module

public import Minecraft.Xoroshiro.StateRecovery.Definition
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open NNReal

@[expose] public section

/--
Assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
of seed and carry bits that uniquely determines the state in our math model
compiles into an executable `ast` decoder that cracks Xoroshiro
in at most `2^k` guesses
-/
def Conjecture1a_NoPrune_LCSRealizability : Prop :=
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes originalNext64Pair ast (2 ^ k)

def Conjecture1a_LCSRealizability (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) (2 ^ k)

def Conjecture1b_Calibration40 (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  SolvesNamedMask xoroshiroSystem 40 ∧
  HaveToGuessXTimes originalNext64Pair ast (2 ^ 40) ∧
  HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε)

/--
All of them are equivilent:
1. There exists any set `G` of at most `k` linear combinations of seed
   and carry bits that solves the carry system.
2. There exists a concrete `BitVec 768` mask selecting at most
   `k` active wires (excluding registers `7` and `11`) that solves the system.
3. There exists a verified `Circuit` with at most `k` guesses
   that passes `circ.check xoroshiroSystem`.

> If any 39-bit solution exists at all, it can already be expressed
as a 768-bit register mask—restricting to masks loses no expressive power
compared to arbitrary GF(2) equations or general circuits,
and every valid mask compiles directly into a verified circuit.

In short, later, I'll show that a 39-bit solution cannot be
found by linear manipulation alone under this mask representation,
and therefore requires selective pruning
-/
def Conjecture1c_MaskSufficiency : Prop :=
  ∀ (k : Nat),
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessIndicesExceptRegs7And11 m) ∧
      (guessIndicesExceptRegs7And11 m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessIndicesExceptRegs7And11 m) ∧
      (guessIndicesExceptRegs7And11 m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k))

def Conjecture1d_PrunedSub40Hook (UFast : UnrankerClass) : Prop :=
  ∀ (U : VerifiedUnranker explicitSol.witness (2 ^ 39)),
    UFast (2 ^ 39) 40 U.unrank →
    HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε)

def prunedHook_anyCertifiedVolume (UFast : UnrankerClass) : Prop :=
  ∀ (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N),
    UFast N k U.unrank →
    HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) N ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε)

/--
No 39-bit mask solves `xoroshiroSystem`. Combined with `Conjecture1c_MaskSufficiency`,
this proves that *no* set of ≤ 39 arbitrary GF(2)-linear equations can solve the
carry system without nonlinear pruning. (Not on the critical path to the John Seed Theorems.)
-/
def Conjecture2a_StaticWall : Prop :=
  ¬ SolvesNamedMask xoroshiroSystem 39 ∧
  ∀ (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ 39 → ¬ SolvesLCS xoroshiroSystem G

def Conjecture2b_ConcreteCostClass
    (ConcreteUFast : UnrankerClass) (maxGates : Nat) : Prop :=
  AllowsRawUnrank ConcreteUFast ∧
  ∀ (N k : Nat) (spec : AffineLUTSpec N k),
    spec.gateCost ≤ maxGates → ConcreteUFast N k spec.eval

def Conjecture3a_LocalAdderLaw : Prop :=
  ∀ (a b cin : Bool),
    let cout := (a && b) || (a && cin) || (b && cin)
    InTetrahedron (a ^^ cout) (b ^^ cout) (cin ^^ cout) = true

/--
There exists a finite list `cs` of tetrahedron/triangle constraints in the
affine span of `(TwoOutputs, w)` such that every true 128-bit seed witness satisfies `cs`
(100% seed coverage — zero eligible seeds dropped).
-/
def Conjecture3b_RelaxationSoundness
    {k : Nat} (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)) : Prop :=
  ∀ s : SeedPair,
    SatisfiesPolytope cs (Xoroshiro s) ((hk ▸ mkXoroshiroSolution circ h).witness s) = true

def Conjecture4a_WorstCaseVolume
    {k : Nat} (cs : List (TetrahedronConstraint k)) (N : Nat) : Prop :=
  ∀ out : TwoOutputs,
    (Finset.univ.filter fun w : BitVec k => SatisfiesPolytope cs out w = true).card ≤ N

def Conjecture4b_FastTetraUnranker (UFast : UnrankerClass) (N : Nat) : Prop :=
  ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (cs : List (TetrahedronConstraint k))
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N),
    Conjecture3b_RelaxationSoundness circ h hk cs ∧
    Conjecture4a_WorstCaseVolume cs N ∧
    (∀ out w, U.valid out w ↔ SatisfiesPolytope cs out w = true) ∧
    UFast N k U.unrank

def JohnSeedTheorem_Sub2pow40 (UFast : UnrankerClass) : Prop :=
  Hypothesis_Sub2pow40 originalNext64Pair (PrunedCircuitIRFast UFast) ∧
  Next64Twice_2pow40_sub1 next64QuadrupleGen (PrunedCircuitIRFast UFast)

def JohnSeedTheorem_2pow39 (UFast : UnrankerClass) : Prop :=
  Hypothesis_2pow39 originalNext64Pair (PrunedCircuitIRFast UFast) ∧
  Next64Twice_2pow39 next64TripleGen (PrunedCircuitIRFast UFast)

abbrev Hypothesis_2pow38
    (From2NextLongs : SeedPair → TwoOutputs)
    (Fast : DecoderXoro) : Prop :=
  HaveToGuessXTimes From2NextLongs Fast (2 ^ 38)

abbrev Next64Twice_2pow38
    (From3NextLongs : Cslib.Crypto.PRG.Generator SeedPair ThreeOutputs)
    (Fast : DecoderXoro) : Prop :=
  Next64Twice From3NextLongs Fast (2 ^ 38)

def JohnSeedTheorem_2pow38 (UFast : UnrankerClass) : Prop :=
  Hypothesis_2pow38 originalNext64Pair (PrunedCircuitIRFast UFast) ∧
  Next64Twice_2pow38 next64TripleGen (PrunedCircuitIRFast UFast)

def JohnSeedTheorem_2powAlmost37 (UFast : UnrankerClass) : Prop :=
  (∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ (2 : ℝ) ^ (37.11134 : ℝ) ∧
    HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) N) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 : ℝ) ^ (37.11134 : ℝ))⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 : ℝ) ^ (37.11134 : ℝ))⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
    ¬ next64QuadrupleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε)

/--
General form for any certified worst-case volume `N` achieved by intersecting
coupled tetrahedra (such as crayon muncher's ~2^35.5 geometry).
-/
def JohnSeedTheorem_Tight (UFast : UnrankerClass) (N : Nat) : Prop :=
  0 < N ∧ N < 2 ^ 40 ∧
  HaveToGuessXTimes originalNext64Pair (PrunedCircuitIRFast UFast) N ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε)
end
