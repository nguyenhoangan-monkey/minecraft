# `circuit_wire_layer`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`, Layer 3.

This layer classifies wires and gates by whether their support meets the 64
observation inputs or the guess inputs. It does not use `DecObsProps`. Later
regime proofs only need the shapes recorded here: mixed gate 0 is one
observation bit combined with one guess bit; mixed gate 1 is a `Gate1Pair`;
an obs-only gate with a small cone has `SmallObsConeShape`.
