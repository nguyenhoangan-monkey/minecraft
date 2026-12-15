module

import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.LinearCarry
import Minecraft.Xoroshiro.StateRecovery.Pruning
import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron
import Minecraft.Xoroshiro.StateRecovery.Unranker
import Minecraft.Xoroshiro.StateRecovery.CounterExamples
public import Minecraft.Xoroshiro.StateRecovery.Bounds


public section

theorem conjecture1a_noprune_proof : Conjecture1a_NoPrune_LCSRealizability :=
  haveToGuessXTimes_of_solvesLCS

theorem conjecture1a_proof (UFast : UnrankerClass) : Conjecture1a_LCSRealizability UFast :=
  haveToGuessXTimes_pruned_of_solvesLCS UFast

theorem conjecture1b_proof (UFast : UnrankerClass) : Conjecture1b_Calibration40 UFast :=
  calibration40 UFast

theorem conjecture1c_proof : Conjecture1c_MaskSufficiency :=
  xoroshiroMaskSufficiency

theorem conjecture1d_proof (UFast : UnrankerClass) : Conjecture1d_PrunedSub40Hook UFast :=
  prunedSub40Hook UFast

theorem conjecture1e_proof (UFast : UnrankerClass) : prunedHook_anyCertifiedVolume UFast :=
  generalPrunedHook UFast

theorem conjecture2b_proof (maxGates : Nat) :
    ∃ ConcreteUFast : UnrankerClass, Conjecture2b_ConcreteCostClass ConcreteUFast maxGates :=
  exists_concreteCostClass maxGates

theorem conjecture3a_proof : Conjecture3a_LocalAdderLaw :=
  localAdderLaw

theorem conjecture3b_proof :
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)),
      Conjecture3b_RelaxationSoundness circ h hk cs :=
  exists_relaxationSoundness

theorem conjecture4a_proof :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4a_WorstCaseVolume cs N :=
  exists_worstCaseVolume

theorem conjecture4b_proof :
    ∃ (UFast : UnrankerClass) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4b_FastTetraUnranker UFast N :=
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
