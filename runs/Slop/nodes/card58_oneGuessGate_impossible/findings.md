# `card58_oneGuessGate_impossible`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

Subregime B3: one guess-only gate, two mixed gates, and both mixed gates are
outputs. Clearing every bit of `S_guess` clears the guess-only gate and every
guess digit, so the earliest mixed gate contradicts
`obs_bin_zeroOnLow_ne_highBit`.
