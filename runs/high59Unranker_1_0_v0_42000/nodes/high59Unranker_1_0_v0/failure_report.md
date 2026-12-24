# Failure Report: `high59Unranker_1_0_v0`

Every rejected submission for this node, newest last. A parent backtracking off this subgoal should read this to understand what actually blocked it.

## Decomposition attempt 1 — 2026-12-24 11:54:41

```
Rejected: The proof depends on disallowed axioms: ['candidate_cosetIndex._native.bv_decide.ax_1_10✝', 'candidate_inj._native.bv_decide.ax_1_13✝', 'candidate_inj._native.bv_decide.ax_1_8✝', 'cosetRep_x0_pinned._native.bv_decide.ax_1_8✝', 'worldOf_candidate._native.bv_decide.ax_1_10✝', 'worldOf_decorationSeed._native.bv_decide.ax_1_6✝', 'worldOf_getLsbD_low._native.bv_decide.ax_1_11✝', 'worldOf_getLsbD_low._native.bv_decide.ax_1_16✝', 'worldOf_getLsbD_low._native.bv_decide.ax_1_21✝', 'worldOf_getLsbD_low._native.bv_decide.ax_1_26✝', 'worldOf_getLsbD_low._native.bv_decide.ax_1_6✝', 'worldOf_high59._native.bv_decide.ax_1_6✝'].
Allowed axioms are: ['Classical.choice', 'Quot.sound', 'propext'].
ACTION REQUIRED: Tactics such as 'native_decide' discharge goals by trusting the compiler instead of the Lean kernel and are not accepted here. Replace them with a kernel-checked proof (e.g. 'decide', 'norm_num', or an explicit argument).
```
