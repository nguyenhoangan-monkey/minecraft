# Blueprint: `card58_oneGuessGate_impossible`

The gate counts force `G_const = G_obs = ∅`. The unique guess-only gate `γ` is
`boolBin` of two guess inputs. Because `|S_guess| = digitWidth rs`, any seed
that clears every bit of `S_guess` clears every guess digit and the value of
`γ`.

Let `r₀` be the earliest mixed gate, and let `a` be its output. Then `a ≥ 4`,
and every bit of `S_guess` is high and distinct from `a`.

Each argument of `r₀` is either an observation input, or obs-free and equal to
`γ` or a guess input. The mixed gate uses both an observation wire and a guess
wire, so one argument is an observation bit `o_i` and the other vanishes
whenever `S_guess` is clear. The output bit `a` is therefore
`boolBin isXor o_i Y` with `Y` vanishing on that low family, contradicting
`obs_bin_zeroOnLow_ne_highBit`.
