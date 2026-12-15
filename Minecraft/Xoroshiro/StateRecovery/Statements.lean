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
    HaveToGuessXTimes From2NextLongs ast (2 ^ k)

def Conjecture1a_LCSRealizability (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ k)

def Conjecture1b_Calibration40 (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  SolvesNamedMask xoroshiroSystem 40 ∧
  HaveToGuessXTimes From2NextLongs ast (2 ^ 40) ∧
  HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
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
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε)

def prunedHook_anyCertifiedVolume (UFast : UnrankerClass) : Prop :=
  ∀ (N k : Nat) [NeZero N]
    (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N),
    UFast N k U.unrank →
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N ∧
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
    SatisfiesPolytope cs (From2NextLongs s) ((hk ▸ mkXoroshiroSolution circ h).witness s) = true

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

def tetraN : Nat := 27 * 2 ^ 34
def tetraMaxGates : Nat := 16
def tetraN38 : Nat := 3969 * 2 ^ 26
def tetraMaxGates38 : Nat := 32
def tetraN148 : Nat := 27 * 1311 * 2 ^ 22
def tetraMaxGates148 : Nat := 64

/--
A certified state-recovery bound of at most `B` guesses (real-valued, so exact volumes
`tetraN`, powers of two `2^39` / `2^38`, and fractional exponents `2^37.11134` share one
statement), together with the implied 3-output and 4-output PRG distinguishing bounds.
-/
structure JohnSeedBound (UFast : UnrankerClass) (B : ℝ) : Prop where
  exists_guess : ∃ N : Nat, 0 < N ∧ (N : ℝ) ≤ B ∧
    HaveToGuessXTimes From2NextLongs (PrunedCircuitIRFast UFast) N
  not_secure_triple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen firstTwoOfThree) ε
  not_secure_quadruple :
    ∀ ε : ℝ≥0, (ε : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹ →
      ¬ next64QuadrupleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64QuadrupleGen firstTwoOfFour) ε

theorem JohnSeedBound.mono {UFast : UnrankerClass} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ where
  exists_guess := let ⟨N, hpos, hN, hg⟩ := h.exists_guess; ⟨N, hpos, hN.trans hle, hg⟩
  not_secure_triple ε hε :=
    h.not_secure_triple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))
  not_secure_quadruple ε hε :=
    h.not_secure_quadruple ε (lt_of_lt_of_le hε (sub_le_sub_right (inv_anti₀ hB₁ hle) _))

theorem JohnSeedBound.toSub2pow40 {UFast : UnrankerClass} {B : ℝ}
    (h : JohnSeedBound UFast B) (hB : B < ((2 ^ 40 : Nat) : ℝ))
    (hadv : (((2 ^ 40 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < B⁻¹ - ((2 ^ 128 : Nat) : ℝ)⁻¹) :
    Hypothesis_Sub2pow40 From2NextLongs (PrunedCircuitIRFast UFast) ∧
    Next64Twice_2pow40_sub1 next64QuadrupleGen (PrunedCircuitIRFast UFast) :=
  let ⟨N, hpos, hN, hg⟩ := h.exists_guess
  ⟨⟨N, hpos, by exact_mod_cast hN.trans_lt hB, hg⟩, h.not_secure_quadruple _ hadv⟩
end
