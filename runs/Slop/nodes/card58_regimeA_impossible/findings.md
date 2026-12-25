# `card58_regimeA_impossible`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

Subregime A of the card-58 mixed regime: `S_obs = {0,1,2,3,4}`, one obs-only
gate, one mixed gate, no guess-only gate, and one mixed output. The mixed gate
combines a guess-input high bit with either an observation bit or bit 4, which
contradicts `highBit_ne_bin_obs_or_w4`.
