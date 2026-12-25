# `runs/Slop`

LEAP rerun of the companion statement for the already-proved theorem
`example_1_0` in `Minecraft/Decoration/Example_1_0.lean`.

The graph has one node, `example_1_0_statement`. LEAP proved it by citing
`example_1_0`:

```lean
theorem example_1_0_statement :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
by
  exact example_1_0
```

The source of truth is `Minecraft/Decoration/Example_1_0.lean`. That file
keeps the four-layer proof private except for the public theorem
`example_1_0`. Later work on `(1, 1)`, the uniform `WorldBorder` bound, and
the single-bit match lemma cannot import those internal lemmas until they
are extracted.

## Files kept from the rerun

- `problem.lean` — companion statement
- `proof_graph.json` — proved graph
- `nodes/example_1_0_statement/proof_scaffold.lean` — accepted LEAP proof
- `assembled/final_proof.lean` — assembled copy of the same proof

## Independent checks

These scripts re-check numerical facts used by the Lean proof. They are not
LEAP nodes.

- `scratch/verify_empirical.py` — 64-seed table, dual certificate, and
  `DecObsProps` witnesses for `decorationObs 1 0`
- `scratch/test_digitBits.py` — mixed-radix all-ones forcing
- `scratch/toy_circuitInverts.py` — toy-scale `circuitInverts_basic`
