# Prover notes: card58_oneGuessGate_impossible

Idea: semantic evaluation of every wire through one fixed inversion witness `g` (choose on hinv),
then (Step Z) vanishing of all guess-side wires under Z(w) := "all S_guess bits of w are 0", then
the minimal mixed gate r0 (an output a >= 4) is `o_i op Y` with Y guess-side; `and` dies at
twoPow 64 a, `xor` dies on B0[:16] by not_zero_B0_16 i.

Notation: X w := inputWires rs (obs w) (g w); U w j := digitBits rs (g w) j; V t w := trace (X w) t.
Facts: V (outputs k) w = w_k (hbit), V (input castAdd i) w = o_i(w), V (input natAdd j) w = U w j.

Class facts (G_const = G_obs = empty, G_guess = {γ}):
 every gate r: if r uses no obs, r = γ (¬obs∧¬guess ⇒ G_const; ¬obs∧guess ⇒ G_guess); if r uses obs
 then it uses guess (else G_obs) so r ∈ G_mix.

Shape of γ: gate-cases lemma (existing node card57_gf2_gate_cases). Constant branch: empty support,
contradicts guess use. Binary: each argument t: gate k (k<γ) ⇒ k ≠ γ ⇒ k ∈ G_mix uses obs, and
supp k ⊆ supp γ contradicts ¬obs γ; input castAdd i ⇒ index <64 in supp γ, contradiction; so
t = input natAdd j. Hence V γ w = op(U w p, U w q) for all w.

Coverage: for T ⊆ Fin 64 whose outputs are guess inputs, |T| ≤ |Cov T| where
Cov T = {j | ∃ k∈T, outputs k = input natAdd j}: T.image outputs ⊆ (Cov T).image ι, both images
injective (hinj, ι injective).

Step Z (w with Z(w)). Every k ∈ S_guess has outputs k a guess input or gate γ (wire_class_facts).
 (i) γ not an output: T = S_guess, |T| = D ⇒ Cov = univ ⇒ every j has k ∈ S_guess with
     U w' j = w'_k for all w' ⇒ U w j = 0. V γ w = op(0,0) = 0.
 (ii) γ = outputs k0: k0 ∈ S_guess (same predicate). T = S_guess.erase k0 (others are guess inputs
     by injectivity), |T|+1 = D ⇒ |univ \ Cov| ≤ 1. Covered j: U w' j = w'_m with m ∈ S_guess,
     m ≠ k0 ("C j"). Fix j. If covered, U w j = w_m = 0. Else every j' ≠ j is covered.
     Let e = twoPow 64 k0: e_{k0}=1, and C j' ⇒ U e j' = e_m = 0 (m≠k0), U w j' = 0.
     Identity: x_{k0} = op(U x p, U x q) for all x (V γ x = x_{k0}).
     and: at e, 1 = U e p && U e q ⇒ neither p nor q covered ⇒ p = q = j; at w,
          0 = w_{k0} = U w j && U w j = U w j.
     xor: p≠j,q≠j: at e 1 = 0^0 contra. p=q=j: at e 1 = U^U = 0 contra.
          p=j,q≠j: at w 0 = U w j ^ 0 ⇒ U w j = 0. q=j,p≠j: symmetric.
     V γ w = w_{k0} = 0.

Main: r0 = min' G_mix, a with outputs a = gate r0 (hhit). a ∈ S_mix ⇒ a ∉ S_obs = {0,1,2,3} ⇒
 a ≥ 4; a ∉ S_guess. k ∈ S_guess ⇒ k ∉ S_obs ⇒ k ≥ 4. Shape of r0: constant branch contradicts obs
 use. Binary: each argument t (gates < r0): gate k ⇒ k ∉ G_mix (minimality) ⇒ k = γ: guess-side
 (no obs index; V=0 under Z). input castAdd i: obs input (no index ≥64). input natAdd j:
 guess-side. Obs use of r0 ⇒ some arg obs input; guess use ⇒ some arg guess-side. Both obs or both
 guess-side contradict; mixed: w_a = op(o_i(w), Y w), Y=0 under Z (up to commutativity).
 and: w = twoPow 64 a: Z holds (k ≠ a), w_a = 1 but rhs = o && 0 = 0.
 xor: r with o_i(ofNat r) = 1, r<16; w = ofNat r: Z holds (k ≥ 4, r < 2^k), w_a = 0,
      rhs = 1 ^ 0 = 1. Contradiction.
