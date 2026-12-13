module

public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry


@[expose] public section

theorem conjecture1a_noprune_proof : Conjecture1a_NoPrune_LCSRealizability :=
  haveToGuessXTimes_of_solvesLCS

theorem conjecture1c_proof : Conjecture1c_MaskSufficiency :=
  solvesLCS_iff_mask_iff_circuit

end
