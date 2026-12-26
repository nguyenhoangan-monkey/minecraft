# Prover notes: card57_oneObs_circuit_extract

Idea: support-class classification of gates (an invariant/elimination argument on a 3-line
straight-line program). Follows blueprint s1-s9 exactly.

1. Counting: |G_const|+|G_obs|+|G_guess|+|G_mix| = size <= 3, |G_obs| = 1, |G_mix| >= |S_mix| = 2
   (S_mix outputs are mixed gates, injectively). Hence G_const = G_guess = {} and |G_mix| = 2,
   and the image of S_mix under outputs equals the image of G_mix under gate (equal cards).
2. gate_class: every gate k is in G_mix, or equals r_o (G_obs = {r_o}) and is obs-only:
   case on (usesObs, usesGuess); the (no,yes),(no,no) cells are G_guess/G_const = {}.
3. r_o = binop(vo, vo'), each wire an earlier wire whose support is inside supp(r_o) (union).
   An argument is: obs input (ok); guess input (then r_o uses guess, contra); gate k < r_o:
   k mixed => supp(k) has a guess index inside supp(r_o), contra; k = r_o contradicts k < r_o.
4. J = guessInIndices: S_guess outputs are guess inputs (G_guess = {}), bijection => |J| = 57.
   Each j in J copies seed bit m in S_guess, so m >= 5 (not in S_obs = {0..4}) and m != a, b
   (a, b in S_mix, disjoint from S_guess).
5. Order G_mix = {r0 < r1}; a, b the outputs of r0, r1 (honto), a != b, a, b >= 5.
6. r0 = binop(x, y), gates before r0 are r_o (not mixed). Classify x, y as obs input /
   guess input / r_o (support < 64). Since r0 uses obs (t < 64) and guess (t' >= 64), the 3x3
   table leaves exactly (O,G),(G,O),(G,R),(R,G); commute with boolBin_comm when needed.
7. r1 = binop(u, v); each argument: obs input -> disj 1; guess input j in J -> seed bit m
   (disj 3), j notin J -> disj 4; gate k < r1: k mixed => k = r0 => trace = w_a (disj 3, m = a,
   a != b); k = r_o => disj 2.
Closed; no gaps.
