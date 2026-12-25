# Reviewer Log: obsGate_cone_output_four

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, findings, §9 child + glue, §10
- [x] [PHASE 3: LEMMAS] one line per child
- [x] [PHASE 4: CHECKS]
- [ ] [PHASE 5: VERDICT]

## 2. Findings
- [TRIGGER] commit gate, first decomposition, no §6.
- [LEMMA] obsGate_small_cone_shapes — well-formed; true (checked A1-A3 case table by hand: every argument of r is an obs input or a gate in F; any gate in F has only obs-input arguments or is constant, else its own gate argument would be a second element of F; all 2x2x2 rows land in S-aff/S-and/S-ax; b = true only via an atom-C gate, which is in G_const and < r); obs-free, hinv-free, DecObsProps-free, so strictly easier.
- [CHECK 0] Divergence entry present: s3/s4/s5 discharged inline in the glue (hE1/hE2/hE3), s1 left to the child. No [CRUX] marked; remaining difficulty lives in the named child. Not a dodge.
- [CHECK 0B] §4 has exhaustive brute force (559,552 pairs, 0 violations), controls showing both hypotheses needed, semantic check on real obsTable; §5 has 10 adversarial cases. Adequate.
- [CHECK 1/1B] Glue rcases on the child's three shapes and consumes each; S-aff -> hE1 (lin_indep weights <= 5), S-and -> hE2, S-ax -> hE3. Closes target.
- [CHECK 4] One-child split with named reduction (semantic -> purely syntactic). Child has a full route (A1-A3) using proved card57_gf2_gate_cases.
- [CHECK 5] Minor: hE2 inline re-derives card57_obs_and_highBit (proved, §10). 5-line duplication in glue, not a child; not worth a replan.
- [CHECK 6-10] No off-by-one, no parameter-value split, no ancestor restatement, no guessed constants.
- [VERDICT] approved
