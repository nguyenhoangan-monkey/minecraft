# Reviewer Log: obsGates_three_high_card_le_one

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9 signatures + glue, §10, findings.md, DecObsProps definition (Minecraft/Slop.lean)
- [x] [PHASE 3: LEMMAS] one line per child
- [x] [PHASE 4: CHECKS]
- [ ] [PHASE 5: VERDICT]

## 2. Findings
- [TRIGGER] commit gate
- [LEMMA] obsGate_cone_output_four — existing shared node (also cited by parent obsOnly_gate_bounds glue); DAG edge, statement verbatim. One-gate local classification; plausible (only survivor o_4 xor const-line 1 = w_4). Much easier than target.
- [LEMMA] obsGate_after_w4_not_high — well-formed; true: atoms are o_i (obs inputs, forced by hr), w_4 = o_4 xor 1 (low_eq4 is universal), const b. xor case -> lin_indep with chi=true, weight <= 4 <= 6; and with o_i -> not_one_B1_16 (bits >= 4 of allOnes^^^r0 are 1); and with w_4 -> twoPow k witness; constants -> 0 vs allOnes. Single-gate atom table, much easier.
- [CHECK] Glue compiled; both children consumed in `key` (s4 at lower gate, s5 at upper gate); no decorative bindings. hsmall supplied from ra.val <= 1; index pinning by omega; const-line fact (f) proved inline; hargs built from hord.
- [CHECK] Divergence: blueprint s1 (program_trace_gate_lines) inlined in glue (hsupp, hord); documented in findings.md. No [CRUX] marked; DecObsProps content lives in s4/s5. Fine.
- [CHECK] Evidence §4 exhaustive search on real obs + structural audit + small instances; §5 ten adversarial cases incl. c.size < 3. Adequate.
- [CHECK] No parameter-value splitting, no guessed constants, no ancestor restatement, no re-proof of §10 lemmas.
- [VERDICT] approved
