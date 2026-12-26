# Reviewer Log: card57_allMix_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9 signatures + glue, §10, findings, DecObsProps11 definition in scaffold
- [x] [PHASE 3: LEMMAS] one line per child below
- [x] [PHASE 4: CHECKS]
- [ ] [PHASE 5: VERDICT]

## 2. Findings
- [TRIGGER] commit gate (no §6 history).
- [LEMMA] card57_allMix_gate0Out_D58_impossible (s3) — well-formed; true: wires before gate 1 are {o_i, w_m (m≠b), w_a, U=w_a⊕o_i0} (uniqueness of α0 from D≤58, |J|=57); r_b=1: AND killed by Helper A, XOR by linear barrier (lin_indep weight ≤ 4+1+1); r_b=2: AND forces u2=v2=g1, XOR+XOR linear |L|≤4, XOR+AND collapses on B0∪{2^b} to 5 refuted shapes (incl. i=j=l degeneracies). Easier: fixed config, gate 0 solved.
- [LEMMA] card57_allMix_out12_inJ_impossible (s4) — true: Step A all 10 pairs checked (mixedness excludes (O,O),(M,M)); Step B forces XOR and α1 = w_a ⊕ u1; forcing branch killed on B1; D≤58 branch collapses gate 2 on B0∪{2^b} to {false,o_p,o_p⊕o_q,o_p∧o_q}. Easier.
- [LEMMA] card57_allMix_out12_outJ_D58_and_impossible (s6) — true: 6 mixed XOR pairs enumerated correctly; surviving (O,A) and (G0,M) cases closed at gate 2 by B1, 2^a, 2^a⊕2^b, B0∪{2^b}, linear barrier; each seed computation re-checked. Easier.
- [LEMMA] card57_allMix_out12_outJ_D58_xor_impossible (s7) — true: gate-1 survivors put every pre-gate-2 wire in WireShape6 (all linear |L|≤2, T ⊆ {a,m}, ≠ b); gate 2 XOR by linear barrier, AND by 6 factor refutations (S4 p=q handled). Easier.
- [CHECK] lin_indep field in DecObsProps11 is exactly mask-weight + c1 + chi ≤ 6 over seed64 with chi && decide(32≤r); seed64 bit k≥5 = decide(32≤r). obs_linear_ne_highBit sketch is valid with this field.
- [CHECK] Glue consumes all 4 children; case split r_a=0 vs (1,2,size 3) exhaustive; s2 and s5 inline (divergence documented in findings.md, no CRUX tag; difficulty spread).
- [CHECK] No parameter-value explosion (finite gate-index split under size ≤ 3), no recycling, no §10 overlap, no ancestor restatement.
- [VERDICT] approved
