# Blueprint: `circuitInverts_basic`

`CircuitInverts obs rs c` says that for every seed `w` there is a guess `g`
such that the circuit, fed `obs w` and the mixed-radix bits of `g`, outputs `w`.
`InvWitness` chooses one such guess function and packages the trace and digit
accessors used by later proofs.

## Injective outputs

If two outputs named the same wire, they compute the same bit of every seed.
The seed `2^{k1}` has bit `k1` set and every other bit clear, so the two output
indices coincide.

## Nonempty supports

A wire with empty support is constant. Evaluating the inversion on `0` and on
`allOnes` would force that constant to be both `false` and `true`.

## Guess capacity

Guess-only outputs ignore the observation bits. For a fixed dummy observation,
the map from guesses to the `|S_guess|` output bits is surjective: prescribe
those bits on a seed, take an inverting guess, and read the same bits back.
There are `2 ^ |S_guess|` Boolean assignments and only `rs.prod` guesses, so
`2 ^ |S_guess| ≤ rs.prod`.

`scratch/toy_check.py` enumerates small inverting circuits and checks the three
conclusions.
