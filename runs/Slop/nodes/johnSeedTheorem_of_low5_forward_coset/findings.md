# Findings: `johnSeedTheorem_of_low5_forward_coset`

## lemma_informal_prover — subagent `9120096c-c55b-4411-97c6-1f12e5c738ef`, recorded `planned`
Plan of record: `scratch/blueprint.md`, children `[s1]` `cosetDecode_complete`, `[s2]` `exists_cosetPrep_circuit`, `[s3]` `exists_cosetSelect_circuit`.

- **No crux.** Only `[s1]` uses `hf_low` and `hu`, and it is pure combinatorics. `[s2]` and `[s3]` are generic circuit constructions that never mention `f`.
- **Why `hu` suffices.** Every coset `rrefCoset a u1 u2` contains `a`, `a ^^^ D1`, `a ^^^ D2` and `a ^^^ D1 ^^^ D2`. They differ in bits 5–6, so they are pairwise distinct. If at most two of them map to `o`, then whenever the decoder's first two candidates miss, its fallback candidate is the target.
- **`hu` is necessary for this decoder.** With three colliding coset elements, `cosetDecode` reaches only 2 of the 3 across both selector values.
- **Off-range observations.** `[s3]` compares full 64-bit words, so the circuit equals `cosetDecode` for every `o`, including `o ∉ Set.range f`.
- **Cost.** `[s2]` ≤ 384 (budget 400). `[s3]` ≤ 514 + 384 = 898 (budget 1000). Two copies of the forward circuit ≤ 62,000. Total ≤ 63,400 ≤ 65,536, margin 2,136. Exact totals on the sampled masks range from 62,526 to 62,986.

Evidence, from executable models rather than Lean proofs: `scratch/verify_coset_decoder.py` and `scratch/stage_audit.py`. These checks are exhaustive: all 32 selector truth-table rows and all 16 collision patterns allowed by `card ≤ 2`. These cases are sampled: degenerate and alternating `(u1, u2)` masks, `o ∉ range f`, `g = 0` and `g = 2^58 − 1`.

## Out-of-band notes (not written by a LEAP agent)
- This file was rewritten by hand on 2026-12-23. The section above is reconstructed from the blueprint, the reason recorded in `proof_graph.json` and a re-run of the scripts, not from the agent's original text.
- `recoverLow5`, `cosetBase` and `cosetDecode` exist only in the hand-edited root `proof_scaffold.lean`. The graph's recorded root definitions are `bvUniv`, `rrefD1`, `rrefD2` and `rrefCoset`. The blueprint's Revision 2 assumes the hand-edited definitions.
- `notInto` / `eval_notInto` were renamed to `xorConstInto true` / `eval_xorConstInto` after this node was planned. The blueprint uses the new names.
- Both evidence scripts were re-run on 2026-12-23, and every check passes.

## lemma_formal_prover — direct complete proof

Proved `johnSeedTheorem_of_low5_forward_coset` outright with empty `-- [START_SUBGOALS]` and empty `-- [START_DEFINITIONS]`, verified cleanly with `lean_verifier_tool_bin` (`is_valid: true`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`).

- **Divergence**: The blueprint planned three child subgoals (`[s1]` `cosetDecode_complete`, `[s2]` `exists_cosetPrep_circuit`, `[s3]` `exists_cosetSelect_circuit`) assuming `recoverLow5`, `cosetBase`, and `cosetDecode` in the root context. Because those three definitions are absent from `-- [START_IMMUTABLE_CONTEXT]` and all three pieces are compact and self-contained, we kept `-- [START_DEFINITIONS]` and `-- [START_SUBGOALS]` empty and discharged the entire blueprint directly inside `-- [START_PROOF]`:
  - `[s1]` (the only step using `hf_low` and `hu`; blueprint marks no `[CRUX]`) is proved in `hcosetDecode_complete` via pairwise distinctness on bits 5–6, the 3-element subset contradiction `hno3`, canonical base `a`, and the four `(b5, b6)` cases.
  - `[s2]` (`cPrep`, `hcPrep_cost`, `hcPrep_eval`) and `[s3]` (`cFin`, `hcFin_cost`, `hcFin_eval`) are realized directly over `AffineLUTOp.lut` gates using a local `hlutVec` combinator (matching `lutLayer` with exact per-table `lutCost` bounds) and a local `handAll` conjunction tree, avoiding manual gate-by-gate wiring while tightening total cost to `0 + 320 + 62000 + 834 = 63154 ≤ 65536`.
  - `[s4]`–`[s7]` (`adaptInputs`, `evalBoth`, `fullCirc`, `hfast`, and `JohnSeedTheorem` packaging) match the blueprint verbatim.
