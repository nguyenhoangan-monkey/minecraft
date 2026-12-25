# Reviewer Log: mixed_regime_card57_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9 signatures + glue, §10, DecObsProps definition in parent scaffold
- [x] [PHASE 3: LEMMAS] one line per child below
- [x] [PHASE 4: CHECKS]
- [x] [PHASE 5: VERDICT] approved, success

## 2. Findings
- [TRIGGER] commit gate
- [LEMMA] card57_obs_and_highBit — true: not_one_B1_16 gives w in B1[:16] with o_i(w)=0, while w_x=1 for x>=4 (r<16). Small.
- [LEMMA] card57_obs_eq_highBits — true: p=4 via ne_w4_B0; p>=5 via not_zero_B0_16; XOR part: one index 4 reduces to ne_w4_B0 (other bit 0 on B0), both >=5 gives 0 on B0[:16] vs not_zero_B0_16. Small.
- [LEMMA] card57_obs_pair_highBits — true: i0=i1 refuted at twoPow a; a,b>=5 mask e_i0^e_i1 weight 2 with relation identically 0 on seed64 (w_a=w_b=d) so lin_indep forces mask=0; a=4 uses mask e_i0^e_i1^e_4, c1=chi=true, low_eq4, weight<=5, lin_indep forces c1=false. Works also if i0 or i1 = 4 (linearity). Needs local IP1/IP2 re-proofs (noted). Moderate.
- [LEMMA] card57_gf2_gate_cases — true generic Cslib program fact (const has empty support; xor/and of earlier wires, support union). Moderate formal bookkeeping, route given.
- [LEMMA] card57_output_structure — true: 3 mixed outputs injectively hit gates (inputs cannot be mixed), 3 gates so every gate is hit; guess-using outputs are not in S_obs={0..3} so index>=4; 57<=|J| is the parent's own hJcard argument.
- [LEMMA] card57_gate0_extra — true: AND by hAnd; XOR with j in J gives o_i = w_a^w_m (m!=a) refuted by hTwo; else alpha0=j.
- [LEMMA] card57_gate1_extra — true: checked all 9 (d,d') shapes; AND with gate0 refuted at twoPow b using a!=b; both-W refuted at twoPow b (needs m!=b, supplied by glue hJb); obs+W via hTwo; impossible shapes ruled out by hobsUse/hguessUse.
- [LEMMA] card57_close — true: Case A |J^c|<=1 forces alpha0=alpha1, then hOne or hPair; Case B at B1 witness for i0 all J wires read 1 so U alpha0=0 but h0 gives 1.
- [CHECK] 0: children match blueprint s1-s8 verbatim; no CRUX declared, difficulty distributed and stated; findings say no divergence.
- [CHECK] 0B: §4 numerical checks on real obs table + hand instances; §5 has 11 adversarial cases. Adequate.
- [CHECK] 1/1B: glue compiles with only the 8 sorries; every child consumed (s1,s2 via s6/s7/s8 hypotheses, s3 in s8, s4 twice, s5, s6, s7, s8). No decorative bindings.
- [CHECK] 2/4: each child is a local fact; balanced split.
- [CHECK] 5/5B/7/8/9/10: no overlap with §10; no recycling (first decomposition); no ancestor restatement; no parameter-value splitting; constants 57/58 come from hypotheses; Option/Sum descriptor in s7 is a light abstraction that removes case work.
- [VERDICT] approved
