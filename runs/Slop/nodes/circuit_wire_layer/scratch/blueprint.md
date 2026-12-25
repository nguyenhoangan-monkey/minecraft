# Blueprint: circuit / wire layer

## Partitions

`wireUsesObs` / `wireUsesGuess` ask whether a wire's input support meets
indices `< 64` or `≥ 64`. Gates split into

- `G_const`: neither observation nor guess
- `G_obs`: observation only
- `G_guess`: guess only
- `G_mix`: both

Outputs split the same way into `S_obs`, `S_guess`, and `S_mix`. Outputs whose
support is empty are excluded once inversion is known.
`guessInIndices c` is the set of guess-input indices that appear as outputs.

The four gate classes partition `Fin c.size`, and the three output classes
partition `Fin 64` when every output has nonempty support.

## Inversion witness

`InvWitness` stores a chosen guess for each seed. Its accessors recover the
environment, the trace of a wire, and a guess digit. If an output is a gate,
the trace of that gate equals the corresponding seed bit. If a guess-only
output is a guess input, that digit equals the corresponding seed bit.

## Gate shapes

A GF(2) gate is either a constant with empty support, or `boolBin` of two
earlier wires. A guess-free gate therefore reads only observation inputs and
earlier constant or obs-only gates.

If an obs-only gate has at most one earlier constant/obs-only gate, its value
has `SmallObsConeShape`: an obs-affine form of length at most 3, an AND with
an observation bit, or `(o_i ∧ o_j) ⊕ o_l`.

A mixed gate of index 0 can only read inputs, so it is `boolBin` of one
observation bit and one guess bit (`gate0_mixed_shape`). A mixed gate of index
1 decomposes into a `Gate1Decomp` whose arguments are gate 0, an observation
input, or a guess input (`gate1_mixed_decomp`).

When `|S_guess| = digitWidth rs` and there is no guess-only gate, every guess
input is some guess-only output (`S_guess_covers_guess_inputs`).

## One guess-only gate

If `G_guess = {γ}` and `G_const = ∅`, then `γ` is `boolBin` of two guess
inputs. If `|S_guess| = digitWidth rs`, clearing every bit of `S_guess` clears
every guess digit and the value of `γ` (`oneGuessGate_zero_on_S_guess`).
