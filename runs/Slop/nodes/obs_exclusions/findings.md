# `obs_exclusions`

Status: the lemmas in this node are proved in
`Minecraft/Decoration/Example_1_0.lean`, in the abstract `DecObsProps` section.

These exclusions never mention a circuit. They say which Boolean combinations of
observation bits and seed bits are impossible once `DecObsProps obs` holds.
Later circuit lemmas only have to reduce a gate to one of these combinations.

The extra-wire lemmas `gate0_extra_wire`, `gate1_extra_wire`, and
`obs_extra_wire_pair_impossible` are the Layer-2 interface used by
`mixed_allThree_impossible`. The covered-gate lemmas
`gate1_covered_and_impossible` and `gate1_covered_xor_impossible` are the
interface used by card-58 Subregime B2.
