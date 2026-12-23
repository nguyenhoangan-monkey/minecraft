# Findings: `decorationSeed_forward_circuit`

## lemma_informal_prover — subagent `08970ff3-30b4-4dcd-8c2a-86938ef82fbb`, recorded `planned`
Plan of record: `scratch/blueprint.md`, steps `[s1]` `synthesis_bvAdd`, `[s2]` `synthesis_bvMulConst`, `[s3]` `synthesis_xSetSeed`, `[s4]` `synthesis_nextLongJ_step`, then composition `[s5]` and lifting `[s6]`.

- **No crux.** This is circuit construction; it has no cryptanalytic or probabilistic hypothesis.
- **Lifting preserves cost.** Build the circuit in `Cslib.Circuits.Synthesis gf2Interp`, then lift each `Gf2Op` to `AffineLUTOp.gate op`. Since `affineLUTCost (.gate _) = 1`, the lifted `LUTCircuit` costs exactly the `Gf2Circuit.size`. Rotations, shifts, truncations, concatenations and constants are wiring and cost nothing.
- **Primitive costs.** Ripple-carry addition costs `addCost 0 = 0`, `addCost 1 = 1` and `addCost w = 5w − 6` for `w ≥ 2`. Radix-8 constant multiplication with precomputed `x, 3x, 5x, 7x` costs `4,362` at width 64 and `3,887` at width 60.
- **Stage costs.** One `mix64` costs `3·64 + 2·4,362 = 8,916`. `xSetSeed` costs `64 + 2·8,916 + 314 = 18,210`. One `next64` costs `2·314 + 3·64 = 820`. One `nextLongJ` costs `2·820 + 154 = 1,794`.
- **Sign extension.** `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (hi32 + signMask) ++ lo32`, where `signMask` is all ones when `lo32.getLsbD 31` holds and zero otherwise. This makes the combine step one 32-bit addition.
- **Total.** `2 + 18,210 + 2·1,794 + 2·3,887 + 294 + 64 = 29,932 ≤ 31,000`, a margin of 1,068.

Evidence, from an executable model rather than Lean proofs: `scratch/verify_forward_circuit.py`. It exhaustively checks addition, shifted addition and radix-8 multiplication at widths 0–5, and checks all 64 sign-extension boundary pairs. It also samples full 64-bit evaluations: 9 coordinate patterns × 40 seeds, all matching the reference. Actual gate counts are 22,828–28,888, all below the 29,932 bound.

## Out-of-band notes (not written by a LEAP agent)
- This file was rewritten by hand on 2026-12-23. The section above is reconstructed from the blueprint, the reason recorded in `proof_graph.json` and a re-run of the script, not from the agent's original text.
- `scratch/blueprint.md` was revised by hand to Revision 2, "clean, current-API version".
- The root's prover notes and reviewer cite 29,812 gates for this circuit; this plan gives 29,932. Both are within the 31,000 interface bound, which is the only figure the parent uses.
- `scratch/verify_forward_circuit.py` was re-run on 2026-12-23, and every check passes.
