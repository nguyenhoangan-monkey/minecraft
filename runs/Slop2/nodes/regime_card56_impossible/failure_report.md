# Failure Report: `regime_card56_impossible`

Every rejected submission for this node, newest last. A parent backtracking off this subgoal should read this to understand what actually blocked it.

## Proof attempt 1 — 2026-12-26 15:05:03

```
Invalid file target. Expected path ending strictly in '*proof_scaffold.lean'. Found: 'recovered_proof_clean.lean'.
ACTION REQUIRED: Do not rename scaffold files. Please re-run the command pointing to the correct scaffold file.
```

## Proof attempt 2 — 2026-12-26 15:05:33

```
Rejected: '-- [START_DEFINITIONS]' contains proved statements, not definitions.

OFFENDING:
  - lemma pair_pattern_lo
  - lemma pair_pattern_hi
  - lemma digitBits_support_bound
  - lemma card56_structure
  - lemma mixed_gate_semantics
  - lemma gate_step_extra_wire
  - lemma card56_final_count

WHY: the definitions block is hoisted into the shared header for every node in the tree, and the header is append-only -- it can never be edited, reordered or taken back. Anything you put there is compiled into every other node's environment for the rest of the run, including after this branch is abandoned. So it holds only the vocabulary a sibling cannot state its own goal without: 'abbrev', 'class', 'def', 'inductive', 'instance', 'structure'.

A 'theorem' or a 'lemma' is a proof step, and a proof step has an owner. Putting one here makes it nobody's: it is not reviewed, it is not attributed, it cannot be retracted when the branch that wrote it dies, and it re-elaborates on every build forever.

ACTION REQUIRED: Pick exactly one for each offending declaration.
  (a) Only you need it -- prove it inline in your own proof body, where it costs nothing and disappears with you.
  (b) A sibling needs it -- move it to '-- [START_SUBGOALS]' as '<name> : <statement> := sorry'. It becomes a tracked node with its own prover, and that is also the only form that can be retracted later.
  Keep the definitions here and resubmit.
```
