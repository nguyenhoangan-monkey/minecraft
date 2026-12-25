# Reviewer Log: mixed_regime_card58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint.md, findings.md, §9 signatures + glue, §10, Minecraft/Slop.lean defs
- [x] [PHASE 3: LEMMAS] one line per child below
- [x] [PHASE 4: CHECKS]
- [x] [PHASE 5: VERDICT] approved, success

## 2. Findings
- [TRIGGER] commit gate, no §6 history.
- [LEMMA] wire_class_facts — well-formed, true (filters partition by two Props; input wire support {idx}; injection rho: S_mix -> G_mix \ R). obs-free bookkeeping; massively easier. Items 1-3 unused by the glue but intended for s6-s9 reuse (shared DAG node); not decorative as a child.
- [LEMMA] card58_regimeA_impossible — true: output 4 is input (o_i = w_4 killed by lin_indep, c1=true) or gate r_obs; r_mix = u_j(=w_m, m>=5, m!=b) op (o_i | gate r_obs); and: twoPow b; xor/o_i: B0[:16] + not_zero_B0_16; xor/r_obs: twoPow b. Easier (one config).
- [LEMMA] card58_firstMixedOutput_impossible — true: S3 (mask e_i^M a^M m nonzero in all position cases, weight<=5), and G_obs-gate case forces S_obs={0..3}, a,m>=4, r' = o_p op o_q, killed by S4 (i=j via twoPow a) / S5 (pair_and_not_zero_B0, not_one_B0_hi16). Verified each leaf.
- [LEMMA] card58_oneGuessGate_impossible — true: Step Z sub-cases checked (6 leaves, contradictory or u_j0 determined and false under Z); main step and/xor leaves via twoPow a and B0[:16]. hbij genuinely unnecessary.
- [LEMMA] card58_secondGateOutput_impossible — true: cases (a),(b),(c) each leaf checked (twoPow a, B0[:16], B1[:16] not_one_B1_16, S4).
- [CHECK] Glue: omega arithmetic verified by hand for all four branches (hcount=6, G_guess!=0 -> 1/2/0/0, hidden r0 -> G_mix=3, S_mix=2, S_obs=4, gate 1 output via R={r0,r1}). Glue compiled.
- [CHECK] Check 0: s1,s3,s4,s5 deferred under s6-s9 with Divergence entry (chain discipline); no CRUX tag, difficulty distributed across s6-s9, documented.
- [CHECK] 0B: §4 has script output + worked instances; §5 has 10 adversarial probes incl. necessity of 4<=a,m in S4.
- [CHECK] No parameter-value explosion (finite configuration split), no magic constants, no re-proof of §10, no ancestor restatement.
- [VERDICT] approved
