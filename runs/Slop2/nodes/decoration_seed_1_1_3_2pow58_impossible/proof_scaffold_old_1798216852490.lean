-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

/-!
# `decoration_seed_1_1_3_2pow58_impossible`

Prove `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)` in the same four-layer style as
the rewritten `Minecraft/Decoration/Example_1_0.lean`. Copy that architecture.
Do **not** import `Example_1_0`: its internal lemmas stay private, and the
`(1, 0)` observation interface is the wrong one here.

The rewritten `(1, 0)` proof is about 3,600 lines, down from about 5,000. The
previous Slop2 plan rebuilt a second, longer argument: a 128-seed inverse
matrix, a full all-ones fiber classification, 3-gate truth-table enumeration,
and five huge obstruction lemmas whose glue already filled 1,100 lines of
inlined case splits. Aim for a readable `(1, 1)` proof of about 3,000 lines.
A shorter file is not an improvement if the mathematical steps disappear.

## What changes at `(1, 1)`

`16 * 1 + 16 * 1 = 32`, so `decorationSeed_xor_mask_setWidth` at `k = 0` gives
`(decorationObs 1 1 w).getLsbD j = w.getLsbD j` for every `j < 5`. Bits
`0..4` of the observation are free wires. All three gates remain available,
and `|S_guess|` can be `56`, `57`, or `58`.

Do **not** reuse the `(1, 0)` `DecObsProps` fields `low_lt4` / `low_eq4`, or
the table facts that assume bits `≥ 4` are the high half. On seeds `0..15`,
bit 4 is clear, so `o_4` is identically false there.

The 64 test seeds

```
seed64 r = if r < 32 then r else allOnes ^^^ (r - 32)
```

are enough for a dual-basis certificate:

- the 64 observation columns have GF(2) rank 64;
- the constant-1 column is the XOR of 28 observation bits
  (`0x3f5b2c08dc204ae4`);
- the high-half column `v_hi` (`0xffffffff00000000`) is the XOR of 35
  observation bits (`0x7128f21c65f8eef5`);
- `(v_a ∧ v_b) ⊕ v_hi` needs at least 18 observation bits.

A weight-`≤ 6` linear-independence field is therefore available, as in
`(1, 0)`, once the dual rows are written down. Prefer that certificate to a
full inverse matrix applied at every call site.

## Layer 1. Pure `BitVec` / `Bool` / `Fin` / mixed-radix

Write the bit lemmas first, with no circuits and no `decorationSeed`:
`boolBin`, `twoPow` bit tests, `obsMask`, and the mixed-radix facts
`digitWidth_of_prod_eq_two_pow` and `digitBits_allOnes_forcing`.

`rs.prod = 2 ^ M` implies `digitWidth rs = M`. Do not treat `digitBits` as a
bijection unless that hypothesis is present: `rs.prod ≤ 2 ^ 58` does not
imply `digitWidth rs ≤ 58`.

Use `digitBits_allOnes_forcing` as the capacity lemma. Introduce a full
all-ones fiber classification (`k = |F_1| ∈ {1,2,3,4}` and the active extra
bits) only if a surviving regime actually needs those extra bits.

## Layer 2. `DecObsProps` and the 64-seed certificate

Keep an abstract `DecObsProps obs` and prove the circuit lower bound from it.
Isolate every evaluation of `decorationObs 1 1` in this layer.

Suggested fields, adapted from `(1, 0)`:

- `low5`: bits `0..4` of `obs w` equal those of `w`;
- `lin_indep`: a weight-`≤ 6` combination of observation bits, the constant
  `1`, and `v_hi` cannot vanish on the 64 test seeds;
- table facts with the high half starting at bit `5`: every observation bit
  is set on some seed in `0..31`, clear on some `seedTop` seed, and the pair
  facts that the later exclusions actually use.

Certify the table in batches of 16 seeds with `decide +kernel`. Check the
remaining facts on the precomputed `obsTable` by `orMaskList` or an equally
cheap pass, then transport along `obsTable_eq`. Prove linear independence
from dual rows, as in `obsTable_lin_indep`.

From `DecObsProps`, prove named exclusions (`obs_ne_highBit`, affine forms,
AND/XOR shapes, gate-0 / gate-1 extra-wire lemmas). Each later regime should
cite one of those exclusions.

## Layer 3. Circuit and wire partitions

Rebuild, locally, the `(1, 0)` circuit vocabulary:

- `wireUsesObs` / `wireUsesGuess`;
- gate classes `G_const`, `G_obs`, `G_guess`, `G_mix`;
- output classes `S_obs`, `S_guess`, `S_mix`;
- `CircuitInverts` and `InvWitness`;
- gate-shape lemmas (`gf2_gate_cases`, small obs cones, mixed gate 0 / 1).

Give repeated arguments one named lemma. Do not re-prove injectivity of
outputs, the four-way partition, or `program_wire_gate_lt` inside the main
theorem.

## Layer 4. Thin regime orchestrators

Reduce a decoder to a `Gf2Circuit` of size `≤ 3` with
`circuitDecoder_bitVec_iff` and `concreteUFast_gf2Fast`. Then:

1. bound obs-only outputs, using `low5` so bits `0..4` may be direct
   observation wires;
2. use `2 ^ |S_guess| ≤ rs.prod ≤ 2 ^ 58` to get `|S_guess| ≤ 58`;
3. split on `|S_guess| ∈ {56, 57, 58}` and on the gate classes;
4. close each surviving regime with a short orchestrator that cites Layers
   1–3.

The main theorem should read like `example_1_0`: unpack the decoder, obtain
`DecObsProps`, apply the bound lemma, and dispatch the regimes.

## Guardrails

- No `native_decide`. No `bv_decide` on `mix64` or `xoroshiro128++`.
- No Lean enumeration of 3-gate truth tables.
- Prefer `rw`, `decide` tautologies, and named lemmas to bare `simp` /
  `simpa` / `simp_all`.
- Keep `maxHeartbeats` at the default unless a single declaration needs more.
- Independent numerical checks live in `runs/Slop2/scratch/`.
-/
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- Prefer a direct four-layer proof over the previous five-lemma split.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) := by
  sorry
-- [END_PROOF]
