# `runs/Slop2`

Fresh plan for `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`, rewritten to follow
the four-layer architecture of `Minecraft/Decoration/Example_1_0.lean`.

The previous run decomposed the theorem into five large obstruction lemmas
and a 1,100-line glue sketch. That plan copied none of the `(1, 0)` internals
— which is still the rule — but it also ignored the later rewrite: named
bit lemmas, a 64-seed dual-basis certificate, `InvWitness`, `G_*` / `S_*`
partitions, and thin regime orchestrators. The old graph is retired.

This run does **not** import `Example_1_0`. The `(1, 1)` proof should rebuild
the same layers locally, with `low5` in place of the flipped bit-4 interface,
and stay near 3,000 lines.

## Files

- `problem.lean` — statement and proof guidance
- `proof_graph.json` — unproved root node
- `nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean` —
  empty scaffold with the same guidance
- `nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md` —
  informal four-layer plan
- `nodes/decoration_seed_1_1_3_2pow58_impossible/findings.md` — numerical
  facts for `decorationObs 1 1`

## Independent checks

These scripts re-check numerical facts. They are not LEAP nodes.

- `scratch/verify_empirical.py` — 64-seed table, rank, dual weights, and
  high-5 table facts for `decorationObs 1 1`
- `scratch/test_digitBits.py` — mixed-radix width and all-ones forcing
