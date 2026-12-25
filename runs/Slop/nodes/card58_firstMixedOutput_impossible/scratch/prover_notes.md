# Prover notes: card58_firstMixedOutput_impossible

Idea: evaluate the circuit on the inversion witness (representation change: wires = Boolean functions
of w). Gate r0 = first mixed gate = u_j op Y; u_j is itself a guess-only output m, so evaluates to w_m;
output a evaluates to w_a. So w_a = w_m op T(w), T = value of Y.

Closed argument (blueprint s9, with s2..s8 as black boxes):
- F0 G_guess = ∅. F1: any gate k < r0 does not use guess (else it is in G_mix -> r0 <= k, or in G_guess = ∅).
- F2 shape lemma (s4): isXor, j, Y with Y obs input or obs-only gate r' < r0, trace identity.
- F3 cover lemma (s2): m ∈ S_guess with outputs m = input (natAdd 64 j).
- F4 a ∈ S_mix (ha + hr0), a ∉ S_obs (uses guess), m ∉ S_obs (S_guess: no obs), a ≠ m (gate ≠ input).
- F5 for each w, witness x (s3): x(natAdd j) = trace x (outputs m) = w_m; trace x (gate r0) = w_a.
- F6 |G_mix| ≤ 3 → |S_mix| ≤ 3 → |S_obs| ≥ 3.
Cases:
- and: w = twoPow a: w_a = true, w_m = false (a ≠ m) → true = false && T. Contradiction.
- xor, Y = obs input i: T = o_i(w), so o_i = w_a ^^ w_m for all w (xor cancellation).
  If a, m < 4 then insert a (insert m S_obs) ⊆ {0,1,2,3}, card = |S_obs| + 2 ≥ 5 > 4. So 4 ≤ a ∨ 4 ≤ m; s6.
- xor, Y = gate r' ∈ G_obs: |G_obs| ≥ 1 → |G_obs| = 1, |G_const| = 0, |G_mix| = 2 (hsum3, hGmix2), so
  |S_mix| ≤ 2, |S_obs| ≥ 4, S_obs = {0,1,2,3}; a, m ∉ S_obs → a, m ≥ 4.
  No gate k < r': k < r0 so no guess; not const (G_const = ∅) so obs → k ∈ G_obs, card ≤ 1 → k = r'.
  s5: T = o_p op' o_q. xor': s7 (p,q,a,m); and': s8 (p,q,a,m).
