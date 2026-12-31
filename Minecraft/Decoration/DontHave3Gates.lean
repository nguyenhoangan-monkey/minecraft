module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates.ObsCerts
public import Minecraft.Decoration.DontHave3Gates.OddParity
public import Minecraft.Decoration.DontHave3Gates.EvenSlack

/-!
# Impossibility of 3-Gate `2 ^ 58`-Guess Decoration Seed Inverters

This umbrella module re-exports the 3-gate impossibility proof for `DecorationSeedTheorem` with
budget `2 ^ 58`, organized into seven focused layers under `Minecraft/Decoration/DontHave3Gates/`:

1. `RadixForcing`: Mixed-radix digit-forcing combinatorics (`digitWidth_of_prod_eq_two_pow`,
   `digitBits_pair_forcing`, `digitBits_three_forcing`).
2. `CircuitModel`: GF(2) inverter circuit abstraction (`WireClass`, `InvCircuit`, `BinGate`,
   `S_guess_local_clear_forces_guess_zero`, `earliestMixGate_inputs`, `gate1_mixed_decomp`, and the
   five slack-regime structures).
3. `ObsCerts`: Observation-function obstruction interfaces (`HighBitObsProps`, `OddParityObsProps`,
   `EvenParityObsProps`, `DecorationObsProps`), general low-bit copy lemmas (`decorationObs_low4`,
   `decorationObs_low5`), and kernel-checked empirical certificates for `(1, 0)` and `(1, 1)`.
4. `OddParity`: Complete odd-parity (`chunkX + chunkZ` odd) impossibility proof
   (`oddParity_3_2pow58_impossible`, `example_1_0`).
5. `EvenBarriers`: Unified even-parity (`chunkX, chunkZ` same parity) barrier algebra (`Obs1`,
   `EvenShape`, `evenShape_bin_ne_highBit`, `ObsDepth2`, `classify_circuit_even`, `PinnedAtom`,
   `outputFirst_narrow_impossible`, `mixFirst_narrow_impossible`).
6. `EvenCovered`: Even-parity 0-slack (`EvenCovered`) impossibility split into four structural
   cases on the earliest mixed gate.
7. `EvenSlack`: Even-parity 1-slack and 2-slack impossibility (`evenParity_3_2pow58_impossible`,
   `example_1_1`).
-/
