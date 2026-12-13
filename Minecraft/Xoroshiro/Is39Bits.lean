module

public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry


@[expose] public section

theorem conjecture1a_noprune_proof : Conjecture1a_NoPrune_LCSRealizability :=
  haveToGuessXTimes_of_solvesLCS

theorem conjecture1a_proof : Conjecture1a_LCSRealizability
    (UFast : UnrankerClass) := sorry

theorem conjecture1b_proof : Conjecture1b_Calibration40
    (UFast : UnrankerClass) := sorry

theorem conjecture1c_proof : Conjecture1c_MaskSufficiency :=
  solvesLCS_iff_mask_iff_circuit

theorem conjecture1d_proof : Conjecture1d_PrunedSub40Hook
    (UFast : UnrankerClass) := sorry


end
