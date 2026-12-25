# Reviewer Log: obsOnly_gate_bounds

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] Read "Why you were called" in §2 — commit gate
- [x] [PHASE 2: READ] §2 target, §3 ancestry, blueprint.md, §9 child signatures + glue, §10; definitions in Minecraft/Slop.lean (DecObsProps, wireUses*, G_*, S_*, CircuitInverts)
- [x] [PHASE 3: LEMMAS] One verdict line per child
- [x] [PHASE 4: CHECKS] Worked every check
- [x] [PHASE 5: VERDICT] approved, success: true

## 2. Findings
- [TRIGGER] commit gate; no §6 (first decomposition).
- [LEMMA] circuitInverts_basic — well-formed, true (twoPow witness for injectivity; 0 vs allOnes for nonempty support via trace_congr; guess-only outputs give surjection Fin rs.prod -> (S_guess -> Bool)). No DecObsProps; much easier.
- [LEMMA] obsInput_output_lt_four — true: k>=5 killed by lin_indep(e_i, false, true) using seed bit k = decide(32<=r); k=4 killed by lin_indep(e_i^e_4, true, false) via low_eq4. Weight <= 3. Single-wire fact; much easier.
- [LEMMA] obsGate_cone_output_four — true: r in G_obs has only obs inputs / gates in G_const∪G_obs below r; hsmall forces one helper s whose args are obs inputs (or s is a const op). Every row of the blueprint's 10-row table checked against E1 (lin_indep), E2 (not_one_B1_16), E3 (pair_not_imp_hi/w4); only xor(o_l, const b) / and(const,const) reach k=4 and then s in G_const, s<r holds. Local one-gate lemma; much easier.
- [LEMMA] output_class_card_bounds — true, pure Finset counting against the actual filter definitions (input wire singleton support cannot be both obs and guess; T outputs must be gates by hlow). Much easier.
- [LEMMA] obsGates_three_high_card_le_one — true: n_c+n_o=3=size; two high obs outputs r1<r2 force (via s4) r1=1, k1=4, kappa=0 const op, r2=2; gate 2's atoms {o_i, w_4, b} killed by E1/E2/twoPow k (s5). Only multi-gate step, bookkeeping given s4/s5.
- [CHECK 0] Blueprint s2,s3,s4,s6,s7 realized verbatim; s1, s5 deferred to s4/s7 planners with exact statements, documented as Divergence in findings.md. No [CRUX] declared; DecObsProps content explicitly located in s3/s4/s5. Not a dodge.
- [CHECK 0B] §4 has numeric checks (532,610 cones, 1,042,816 program/gate pairs, 8 surviving configurations); §5 has 12 adversarial probes. Adequate.
- [CHECK 1] Glue re-derived by hand: Case A omega 64 <= 5+58+0 contradiction; B1 forces 5/58/1 with n_c=n_o=n_m=1; B2 splits 58 vs 57 regimes. Closes.
- [CHECK 1B] Every child consumed (hinj/hne/hcap, hlow, hsum.., hT1, hC1). s4 used by glue and by s7 -> legitimate shared DAG node, not flattened chain. s5 correctly pushed under s7.
- [CHECK 5/5B/7/8/9] No overlap with §10; no recycling; no ancestor restatement; no parameter-value splitting; constants (4, 5, 57, 58) derived from definitions.
- [VERDICT] approved
