module

public import Minecraft.Xoroshiro.Statements
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Minecraft.Xoroshiro.StateRecovery.Unranker
import Minecraft.Xoroshiro.StateRecovery.Bounds
import Minecraft.Xoroshiro.StateRecovery.Pruning
import Minecraft.Xoroshiro.StateRecovery.Counterexamples
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

open scoped NNReal

namespace JohnSeedBound

public theorem of_recoveryBound {UFast : UnrankerClass} {B : ℝ}
    (h : Recovery.RecoveryBound From2NextLongs (PrunedCircuitIRFast UFast) B) :
    JohnSeedBound UFast B :=
  ⟨h, notSecure_triple_of_recoveryBound h, notSecure_quadruple_of_recoveryBound h⟩

public theorem iff_recoveryBound {UFast : UnrankerClass} {B : ℝ} :
    JohnSeedBound UFast B ↔ Recovery.RecoveryBound From2NextLongs (PrunedCircuitIRFast UFast) B :=
  ⟨exists_guess, of_recoveryBound⟩

public theorem mono {UFast : UnrankerClass} {B₁ B₂ : ℝ}
    (h : JohnSeedBound UFast B₁) (_hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) :
    JohnSeedBound UFast B₂ :=
  of_recoveryBound (h.exists_guess.mono hle)

lemma of_unranker {maxGates N : Nat} [NeZero N]
    (h : ∃ U : VerifiedUnranker tetraWitness N, ConcreteUFast maxGates N 40 U.unrank) :
    JohnSeedBound (ConcreteUFast maxGates) (N : ℝ) :=
  let ⟨U, hfast⟩ := h
  of_recoveryBound (.of_haveToGuess (Recovery.haveToGuessXTimes_of_verifiedUnranker
    xoroshiroModel tetraCirc tetraCirc_check tetraCirc_guesses_len U hfast))

/-! ## Certified `(maxGates, N)` Decompositions -/

public lemma tri3 : JohnSeedBound (ConcreteUFast 16) ((27 * 2 ^ 34 : Nat) : ℝ) :=
  have : NeZero (27 * 2 ^ 34) := ⟨by decide⟩
  of_unranker exists_unranker_tri3

public lemma coupled14 : JohnSeedBound (ConcreteUFast 32) ((3969 * 2 ^ 26 : Nat) : ℝ) :=
  have : NeZero (3969 * 2 ^ 26) := ⟨by decide⟩
  of_unranker exists_unranker_coupled14

public lemma coupled18 : JohnSeedBound (ConcreteUFast 64) ((27 * 1311 * 2 ^ 22 : Nat) : ℝ) :=
  have : NeZero (27 * 1311 * 2 ^ 22) := ⟨by decide⟩
  of_unranker exists_unranker_coupled18

end JohnSeedBound

public theorem john_seed_theorem {maxGates : Nat} {B : ℝ}
    (h : JohnSeedBound (ConcreteUFast maxGates) B) :
    ∃ UFast : UnrankerClass,
      ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B :=
  ⟨ConcreteUFast maxGates, concreteCostClass maxGates, h⟩

public theorem johnSeed_iff_xoroshiroSeedTheorem {maxGates : Nat} {B : ℝ} :
    (∃ UFast : UnrankerClass, ConcreteCostClass UFast maxGates ∧ JohnSeedBound UFast B) ↔
      XoroshiroSeedTheorem maxGates B :=
  (exists_congr fun _ => and_congr_right fun _ => JohnSeedBound.iff_recoveryBound).trans
    (Recovery.seedRecoveryTheorem_unrankerCost_iff (D := PrunedCircuitIRFast)).symm

public theorem john_seed_2pow39_proof :
    ∃ UFast : UnrankerClass,
      ConcreteCostClass UFast 16 ∧
      JohnSeedBound UFast (2 ^ 39) :=
  john_seed_theorem (JohnSeedBound.tri3.mono (by positivity) (by norm_num))

public theorem john_seed_2pow38_proof :
    ∃ UFast : UnrankerClass,
      ConcreteCostClass UFast 32 ∧
      JohnSeedBound UFast (2 ^ 38) :=
  john_seed_theorem (JohnSeedBound.coupled14.mono (by positivity) (by norm_num))

public theorem john_seed_almost37_proof :
    ∃ UFast : UnrankerClass,
      ConcreteCostClass UFast 64 ∧
      JohnSeedBound UFast ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  john_seed_theorem (JohnSeedBound.coupled18.mono (by positivity) JohnSeedBound.tetraN148_le_two_rpow)

public theorem xoroshiro_seed_2pow39 : XoroshiroSeedTheorem 16 (2 ^ 39) :=
  johnSeed_iff_xoroshiroSeedTheorem.mp john_seed_2pow39_proof

public theorem xoroshiro_seed_2pow38 : XoroshiroSeedTheorem 32 (2 ^ 38) :=
  johnSeed_iff_xoroshiroSeedTheorem.mp john_seed_2pow38_proof

public theorem xoroshiro_seed_almost37 : XoroshiroSeedTheorem 64 ((2 : ℝ) ^ (37.11134 : ℝ)) :=
  johnSeed_iff_xoroshiroSeedTheorem.mp john_seed_almost37_proof
