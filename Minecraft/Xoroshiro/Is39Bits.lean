module

public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry
public import Minecraft.Xoroshiro.Is39Bits.Pruning
public import Minecraft.Xoroshiro.Is39Bits.AntiCheat
public import Minecraft.Xoroshiro.Is39Bits.Tetrahedron


@[expose] public section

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

end
