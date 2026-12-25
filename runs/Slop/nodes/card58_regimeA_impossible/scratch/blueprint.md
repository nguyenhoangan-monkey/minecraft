# Blueprint: `card58_regimeA_impossible`

Bit 4 is an obs-only output, so it is the unique obs-only gate `ro`. The unique
mixed output `b` is at least 5, and the unique mixed gate `rm` produces it.

Because there is no guess-only gate and `|S_guess| = digitWidth rs`, every guess
input is some guess-only output. In particular the guess digit used by `rm`
equals some high seed bit `w_m` with `m ≠ b`.

`regimeA_arg_classify` says each argument of `rm` is either a guess input, or
guess-free and, if it uses observation bits, either an observation input or the
gate `ro` that outputs bit 4. The mixed gate uses both an observation wire and
a guess wire, so one argument is a guess input and the other is an observation
bit or bit 4.

The mixed output therefore has the form `w_b = boolBin isXor w_m Y`, where `Y`
is an observation bit or bit 4. That contradicts `highBit_ne_bin_obs_or_w4`.
