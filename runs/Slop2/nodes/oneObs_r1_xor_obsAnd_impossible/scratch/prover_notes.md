# Prover notes: oneObs_r1_xor_obsAnd_impossible

Idea: restrict to the test set T = B0 ∪ {t}, t = 2^b (representation change: evaluate on a small
point set where seed bits k ≥ 5, k ≠ b vanish).

1. Bit facts. (F1) ofNat r, r < 32, bit k ≥ 5 is 0 (r < 2^5 ≤ 2^k, testBit_lt_two_pow).
   (F2) bit b of 2^b is 1. (F3) bit m ≠ b of 2^b is 0.
2. (K) For k ≥ 5, k ≠ b, w ∈ T: w_k = 0. Cases ofNat (F1) / t (F3).
3. Collapse. Each wire h on T is Z (=0), O i (=o_i), or A (=o_p ∧ o_q):
   o_i -> O i; A -> A; w_m (m≥5, m≠b) -> Z by (K); w_a ⊕ Y0 -> Y0 on T by (K) with k=a
   (ha, hab), then Y0 = o_{i0} -> O i0, Y0 = A -> A.
4. hval at ofNat r: bit b = 0 (F1, hb), so f ⊕ g = 0 on B0. At t: f t ⊕ g t = 1 (F2).
5. Table (each leaf closed):
   ZZ: at t, 0 ⊕ 0 = 1 false.  AA: at t, x ⊕ x = 1 false.
   Z,O j / O i,Z: pair_11_B0 j j gives r with o_j = 1, B0 gives 1 = 0.
   Z,A / A,Z: pair_11_B0 p q gives r with o_p=o_q=1, B0 gives 1 = 0.
   O i,O j: i=j -> at t self-cancel. i≠j -> pair_01_B0 i j: o_i=0,o_j=1, B0: 1=0.
   O l,A / A,O l: p≠l -> pair_01_B0 p l: o_p=0,o_l=1 -> 1 ⊕ 0 = 1 ≠ 0.
     p=l, q≠l -> pair_01_B0 q l: o_q=0, o_l=1 -> 1 ⊕ (1∧0) = 1.
     p=q=l -> at t: o ⊕ (o ∧ o) = 0 ≠ 1.
Closed.
