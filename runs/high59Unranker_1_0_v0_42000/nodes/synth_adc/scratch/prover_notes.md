# Prover notes: synth_adc

Idea: invariant along the ripple-carry chain (blueprint Section 3, followed as written but proved inline).

1. Full adder (5 gates) from {a,b,c}: g1 = b^c, sm = a^g1, u = b&c, v = a&g1, mj = u^v.
   sm = a ^^ (b ^^ c) definitionally; mj = atLeastTwo a b c by 8-case Bool check
   (b = c: b ^^ false = b = majority; b != c: false ^^ a = a = majority).
2. Invariant P(k), k <= w: from S = wordBits A ∪ wordBits B ∪ {cin}, cost 5k, produce
   T_k = {carry k} ∪ {sum_j | j < k}.
   - k = 0: carry 0 = cin ∈ S (BitVec.carry_zero); no j < 0. Cost 0.
   - k -> k+1 (k < w): a_k ∈ wordBits A, b_k ∈ wordBits B, carry k ∈ T_k. Full adder on
     these gives sm_k, mj_k for 5 more gates (Synthesis.comp). carry (k+1) = mj_k
     (BitVec.carry_succ), sum_k = sm_k (BitVec.getLsbD_add_add_bool, needs k < w),
     sum_j for j < k already in T_k.
3. At k = w: every target bit sum_i, i < w, is in T_w. Cost 5w.
