module

public import Minecraft.Xoroshiro.Is39Bits.Model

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
    HaveToGuessXTimes next64Double ast (2 ^ k)



def Conjecture1a_LCSRealizability (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2))),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ k)


def Conjecture1b_Calibration40 (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  SolvesNamedMask xoroshiroSystem 40 ∧
  HaveToGuessXTimes next64Double ast (2 ^ 40) ∧
  HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen proj3to2) ε)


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
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k))


def Conjecture1d_PrunedSub40Hook (UFast : UnrankerClass) : Prop :=
  ∀ (U : VerifiedUnranker explicitSol.witness (2 ^ 39)),
    UFast (2 ^ 39) 40 U.unrank →
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen proj3to2) ε)

end
