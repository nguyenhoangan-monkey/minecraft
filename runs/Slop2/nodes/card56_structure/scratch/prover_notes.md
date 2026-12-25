# Prover notes: card56_structure

Idea: pure cardinality (pigeonhole) on output classes; follows blueprint s1-s10 exactly.

1. |S_obs| <= 5 (subset of {0..4}), |G_mix| <= size <= 3, |S_mix| <= |G_mix|, and
   |S_obs| + 56 + |S_mix| = 64 => |S_obs| + |S_mix| = 8 => |S_obs| = 5, |S_mix| = |G_mix| = size = 3.
2. G_mix = univ (card = Fintype.card), S_obs = {0..4} (subset with card >=).
3. Input wire support is {idx}: it is obs-using iff idx < 64, guess-using iff 64 <= idx.
   So a mixed output is a gate. Image of S_mix under outputs (injective, card 3) sits in the
   3 gate wires, hence equals them: every gate is some mixed output.
4. Guess-only output: if it were gate r, r in G_mix = univ makes it obs-using, contradiction.
   So it is input idx with 64 <= idx < 64 + D, idx = natAdd 64 (idx - 64).
5. J := filter of j with some guess output = input(natAdd 64 j). Clause 1 by filter, clause 2
   from 4. card J = card S_guess by card_bij k |-> chosen j (injective via hinj, surjective via
   Wire.input.inj and natAdd injectivity).
