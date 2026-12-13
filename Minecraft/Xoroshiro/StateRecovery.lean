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
  solvesLCS_iff_mask_iff_circuit

theorem conjecture1d_proof (UFast : UnrankerClass) : Conjecture1d_PrunedSub40Hook UFast :=
  prunedSub40Hook UFast

theorem conjecture1e_proof (UFast : UnrankerClass) : Conjecture1e_GeneralPrunedHook UFast :=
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

theorem john_seed_theorem_sub2pow40_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_Sub2pow40 UFast :=
  exists_john_seed_theorem_sub2pow40

theorem john_seed_theorem_2pow39_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_2pow39 UFast :=
  exists_john_seed_theorem_2pow39

theorem john_seed_theorem_2pow38_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedTheorem_2pow38 UFast :=
  exists_john_seed_theorem_2pow38

theorem john_seed_theorem_tight_proof :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates ∧
      JohnSeedTheorem_Tight UFast N :=
  exists_john_seed_theorem_tight

theorem john_seed_theorem_tight38_proof :
    ∃ (UFast : UnrankerClass) (N : Nat),
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates38 ∧
      JohnSeedTheorem_Tight UFast N :=
  exists_john_seed_theorem_tight38

theorem john_seed_theorem_2powAlmost37_proof :
    ∃ UFast : UnrankerClass,
      Conjecture2b_ConcreteCostClass UFast tetraMaxGates148 ∧
      JohnSeedTheorem_2powAlmost37 UFast :=
  exists_JohnSeedTheorem_2powAlmost37

end
