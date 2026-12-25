# Prover notes: regime_card56_impossible

Idea: rigid-shape forcing (cardinality) + an "extra fresh digit per mixed gate" invariant
(known-wire class closed off from w_t) + a capacity count (strict hsupp half / pigeonhole bijection).
The blueprint's four children are separate results (syntactic counting; one-gate semantics;
Boolean-function step lemma; mixed-radix count). I realize them as subgoals and prove the
assembly s5 here.

## Assembly (s5), closed
1. card56_structure gives c.size = 3, G_mix = univ, S_obs = {0..4}, every gate r is the output
   of some out r in S_mix, and J (|J| = 56) with the two-way correspondence to S_guess.
2. choose G with hG (hinv). T1: trace(outputs k) = w_k (getLsbD_ofFnLE on hG w). T2: trace of
   input (natAdd 64 j) = digitBits (G w) j. Hence output k = input (natAdd 64 j) gives
   digitBits (G w) j = w_k for all w.
3. S_obs, S_guess, S_mix are pairwise disjoint (definitions). k not in S_obs = {0..4} gives
   5 <= k. out is injective (outputs (out r) = gate r and gate injective).
   r0, r1, r2 with vals 0,1,2; a,b,e := out r0, out r1, out r2: distinct, >= 5, not in S_guess.
4. Certificates: for k >= 5, k != t, the function w |-> w_k is 0 on lower seeds (r < 32 < 2^k),
   0 at 2^t, and constantly true on upper seeds. For w |-> w_b ^^ w_a: 0, 0, and constantly
   false.
5. Gate 0: s2 at r0 (q < 0 impossible, so Gs = empty), s3 with K = J, t = a -> alpha0 notin J,
   U alpha0 = w_a ^^ o_i0 (Gs branch empty).
   Gate 1: s2 at r1 (q < 1 means q = r0, out q = a, Gs = {a}), s3 with K = insert alpha0 J,
   t = b; alpha0 is known via s = w_a with obs part i0. -> alpha1 with w_b ^^ o or w_b ^^ w_a.
   Gate 2: s2 at r2 (q < 2: q = r0 or r1, Gs = {a, b}), s3 with K = insert alpha1 (insert alpha0 J),
   t = e; alpha1 known via s = w_b (+ o_i1) or s = w_b ^^ w_a. -> alpha2.
6. card56_final_count closes with Sg = S_guess c.
