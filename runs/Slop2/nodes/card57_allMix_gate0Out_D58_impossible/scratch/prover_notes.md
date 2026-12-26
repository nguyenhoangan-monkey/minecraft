# Prover notes: card57_allMix_gate0Out_D58_impossible

Idea: invariant/shape classification. Every wire before gate 1 has one of three shapes (IsC0):
o_i, w_m (5 <= m != b; includes gate 0 = w_a), w_a xor o_{i0} (unique digit outside J since
|J| = 57, alpha0 notin J, D <= 58). Three barriers (all verified in blueprint s2, s4, s5 with
every sub-case written out):

1. AND-factor: IsC0 f -> not (w_b = f && Y). Test words B1 r (pair_00_B1 / pair_11_B1) and 2^b.
2. Linear: GoodLin n f (f = <M, obs> xor h, wt M <= n, h = p && [32<=r] on seed64, h(2^b) = 0),
   closed under xor, atoms o_i (wt 1), w_m (wt 0). n <= 5 -> w_b != f: on seed64 r,
   [32<=r] = G xor (p && v) gives premise G xor false xor (!p && v) = 0, lin_indep -> M = 0,
   then at 2^b: true = 0 xor 0.
3. S_b (B0 r and 2^b): IsC0 shapes are 0 or o_p there; (f1 && g1) xor e = w_b refuted by
   pair_11_B0 / pair_01_B0 / 2^b (p = q = l case: (x&&x) xor x = 0 at 2^b).

Key lemma K: one gate over two IsC0 shapes never equals w_b (AND -> 1; XOR -> 2 with n=2).
Case r_b = 1: K. Case r_b = 2: gate 1 = boolBin X1 f1 g1 with f1,g1 IsC0; gate 2 args are IsC0
or gate 1. AND: one arg IsC0 -> barrier 1; both gate 1 -> G1 && G1 = G1 -> K.
XOR: both IsC0 -> K; both gate 1 -> 0 at 2^b; one gate 1 + e IsC0: X1 = XOR -> linear n=3;
X1 = AND -> S_b barrier.
