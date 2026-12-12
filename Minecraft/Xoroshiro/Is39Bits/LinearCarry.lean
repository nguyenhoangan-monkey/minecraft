module
import Cslib.Crypto.Primitives.PRG.Basic

import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth

public import Minecraft.Xoroshiro.Is39Bits.Definition

-- # 2. ok, so turns out we can decompose xoroshiro of
-- # and also show the number "768 bits" isn't random

instance : Fintype u64 :=
  Fintype.ofEquiv (Fin (2 ^ 64))
    ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

open CircuitIR
open scoped NNReal

-- 2a. Lift CircuitIR.LinearCarrySystem to F2^nCols and state Named-Row Optimality
abbrev F2 := ZMod 2

def bvToVec {n : Nat} (v : BitVec n) : Fin n → F2 :=
  fun i => if v.getLsbD i.val then 1 else 0

def rowVec (sys : LinearCarrySystem) (r : Nat) : Fin sys.nCols → F2 :=
  bvToVec (sys.row r)

def namedRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  (Finset.range sys.nRows).image (rowVec sys)

def obsRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  sys.obs.toFinset.image (rowVec sys)

def targetRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  sys.targets.toFinset.image (rowVec sys)

def carryPreRows (sys : LinearCarrySystem) :
    CarryRel → Finset (Fin sys.nCols → F2)
  | .carry2 _ x y     => {rowVec sys x, rowVec sys y}
  | .carry3 _ x y cin => {rowVec sys x, rowVec sys y, rowVec sys cin}

def carryDstRow (sys : LinearCarrySystem) :
    CarryRel → (Fin sys.nCols → F2)
  | .carry2 dst _ _   => rowVec sys dst
  | .carry3 dst _ _ _ => rowVec sys dst

def carryInBounds (nRows : Nat) : CarryRel → Prop
  | .carry2 dst x y     => dst < nRows ∧ x < nRows ∧ y < nRows
  | .carry3 dst x y cin => dst < nRows ∧ x < nRows ∧ y < nRows ∧ cin < nRows

def SystemWellFormed (sys : LinearCarrySystem) : Prop :=
  (∀ r ∈ sys.obs, r < sys.nRows) ∧
  (∀ r ∈ sys.targets, r < sys.nRows) ∧
  (∀ rel ∈ sys.carries, carryInBounds sys.nRows rel)

def fireSubspace (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2))
    (seq : List CarryRel) : Submodule F2 (Fin sys.nCols → F2) :=
  seq.foldl
    (fun W rel => W ⊔ Submodule.span F2 ({carryDstRow sys rel} : Set (Fin sys.nCols → F2)))
    W0

inductive ValidFiring (sys : LinearCarrySystem) :
    Submodule F2 (Fin sys.nCols → F2) → List CarryRel → Prop
  | nil (W) : ValidFiring sys W []
  | cons {W rel rest}
      (hmem : rel ∈ sys.carries)
      (hpre : Submodule.span F2 (carryPreRows sys rel : Set (Fin sys.nCols → F2)) ≤ W)
      (hrest : ValidFiring sys
        (W ⊔ Submodule.span F2 ({carryDstRow sys rel} : Set (Fin sys.nCols → F2))) rest) :
      ValidFiring sys W (rel :: rest)

def SolvesLCS (sys : LinearCarrySystem)
    (G : Finset (Fin sys.nCols → F2)) : Prop :=
  ∃ seq,
    let W0 := Submodule.span F2 ((obsRows sys ∪ G : Finset _) : Set (Fin sys.nCols → F2))
    ValidFiring sys W0 seq ∧
    Submodule.span F2 (targetRows sys : Set (Fin sys.nCols → F2)) ≤ fireSubspace sys W0 seq

def SolvesNamedIndices (sys : LinearCarrySystem) (gs : List Nat) : Prop :=
  (∀ r ∈ gs, r < sys.nRows) ∧
  SolvesLCS sys (gs.toFinset.image (rowVec sys))

def SolvesNamedMask (sys : LinearCarrySystem) (k : Nat) : Prop :=
  ∃ gs : List Nat, gs.length ≤ k ∧ SolvesNamedIndices sys gs

theorem xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  sorry

theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  sorry

theorem decomposition_invariance
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (extraRows G : Finset (Fin sys.nCols → F2))
    (_ : G ⊆ namedRows sys ∪ extraRows)
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card :=
  named_mask_optimal_of_linear_guess sys hwf G hsol

-- 2b. Equivalence with Circuit.check and realization into Stage 0 (CircuitIRFast)
theorem lcs_to_checked_circuit
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  sorry

theorem checked_circuit_to_lcs
    (sys : LinearCarrySystem) (circ : Circuit)
    (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  sorry

def maskGuessIndices (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

def CircuitIRFast : DecoderXoro :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (mkXoroshiroSolution circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ circ.guesses.length) := by
  sorry

-- 2c. Conjecture 1: LCS realizability, 40-bit calibration, and 3-way mask sufficiency
def Conjecture1a_LCSRealizability : Prop :=
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → F2)),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ k)

def Conjecture1b_Calibration40 : Prop :=
  SolvesNamedMask xoroshiroSystem 40 ∧
  HaveToGuessXTimes next64Double CircuitIRFast (2 ^ 40) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible CircuitIRFast next64TripleGen proj3to2) ε)

def Conjecture1c_MaskSufficiency : Prop :=
  ∀ (k : Nat),
    (∃ G : Finset (Fin xoroshiroSystem.nCols → F2),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k) ∧
    ((∃ m : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k))


theorem conjecture1a_holds : Conjecture1a_LCSRealizability := by
  sorry

theorem conjecture1b_holds : Conjecture1b_Calibration40 := by
  sorry

theorem conjecture1c_holds : Conjecture1c_MaskSufficiency := by
  sorry
