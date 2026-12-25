# Blueprint: decoration_seed_1_1_3_2pow58_impossible

## Statement

Prove `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`.

A decoder of affine-LUT cost at most 3 that reconstructs every world seed
from `decorationObs 1 1` with at most `2 ^ 58` guesses cannot exist.

## Strategy

Follow the four layers of the rewritten `(1, 0)` proof. Rebuild the
declarations locally. Do not import `Example_1_0`.

The `(1, 1)` observation already copies seed bits `0..4`, so those five
outputs can be direct wires. The remaining work is to show that three gates
cannot finish the other bits when at most 58 guess bits are available.

## Layer 1. Bits and mixed radix

Prove the bit lemmas used later: `boolBin` is commutative, bit `k` of `2^k`
is set, a list mask `obsMask L` has weight at most `L.length`.

If `rs.prod = 2 ^ M`, then `digitWidth rs = M`. If `J` has size `M`,
`rs.prod ≤ 2 ^ (M + 1)`, and every guess in some fibre sets every bit of
`J`, then either the encoding width is at most `M + 1` or every bit outside
`J` is clear on that fibre.

## Layer 2. Observation certificate

Define `seed64` as in `(1, 0)`. Define `DecObsProps obs` with:

- `low5`;
- weight-`≤ 6` linear independence of observation bits, `1`, and `v_hi` on
  the 64 test seeds;
- the high-5 table facts listed in `findings.md`.

Prove `low5` from `decorationSeed_xor_mask_setWidth` with mask `32`.
Evaluate `decorationObs 1 1` on the 64 seeds in four batches of 16. Check
the table facts on the stored table. Check linear independence from the
dual rows in `findings.md`.

Then prove the abstract exclusions: an observation bit is not a high seed
bit; an affine observation form of small weight is not a high seed bit;
AND/XOR shapes of observation bits miss a high seed bit; a mixed gate
needs an extra guess wire.

## Layer 3. Circuits

Define `CircuitInverts`, `InvWitness`, and the partitions `G_*` / `S_*`.
Prove:

- outputs of an inverting circuit are injective and non-constant;
- `2 ^ |S_guess| ≤ rs.prod`;
- mixed outputs are mixed gates, so `|S_mix| ≤ |G_mix|`;
- a gate of size at most 3 has one of the small shapes already classified
  in `(1, 0)`.

## Layer 4. Regimes

Unpack a hypothetical decoder to a circuit of size `≤ 3`. Obtain
`DecObsProps (decorationObs 1 1)`. Then `|S_guess| ≤ 58`.

Because bits `0..4` may be direct observation wires, `|S_obs|` can be 5
with no gates spent. Split on `|S_guess|`:

- `58`: every remaining output is guess-only or mixed, and the mixed gates
  are constrained by all-ones forcing;
- `57`: one extra output is obs-only or mixed;
- `56`: bits `0..4` are the five obs-only outputs, and all three gates
  reconstruct high bits.

Close each case with a short orchestrator. The main theorem only unpacks
the decoder and dispatches these cases.

## What not to do

Do not enumerate 3-gate truth tables in Lean. Do not certify a 128-seed
inverse matrix unless a named exclusion fails on the 64-seed table. Do not
inline the four-way partition in the main theorem. Do not raise
`maxHeartbeats` for the whole file.
