# Prover notes: card57_allMix_impossible (attempt 2)

Plan: realize blueprint s1, s2, s8 inline; s3-s7 become subgoals (blueprint [LEMMA] steps).

## Glue (s1 + s2 + s8), closed argument
Let W be the choice witness from hinv, J := guessInIndices c.
1. Gate partition + hGc/hGo/hGg give |G_mix| = c.size, so G_mix = univ.
   S_mix ↪ G_mix (outputs injective, mixed outputs are gates), so 2 ≤ c.size ≤ 3.
2. G_guess = ∅ so each k ∈ S_guess is a guess input; card_bij gives |J| = 57.
3. S_mix = {x, y}; both are gates rx ≠ ry (injectivity), both ≥ 5 (not in S_obs = {0..4}
   because they use guess). Order them: a, b with ra < rb. Since rb < c.size ≤ 3:
   ra = 0, or (ra, rb) = (1, 2) with c.size = 3.
4. J-spec: for j ∈ J, output m = input(natAdd j): m uses guess, so m ∉ S_obs, so m ≥ 5;
   m ≠ a, b since those outputs are gates; W.digit w j = w_m by tracing output m.
5. Gate 0 is mixed; its two args are strictly before gate 0, hence inputs; being mixed one
   is obs i₀ and the other guess α₀; with boolBin_comm, g0 = boolBin X₀ o_{i₀} (digit α₀).
6. Case ra = 0: w_a = boolBin X₀ o_{i₀} U.
   - X₀ = false: at B1 r with o_{i₀} = 0 (pair_00_B1), RHS false, w_a = true. Contra.
   - So U = w_a ⊕ o_{i₀}. If α₀ ∈ J, U = w_m, at B0 r with o_{i₀}=1 (pair_11_B0):
     0 = 0 ⊕ 1. Contra. So α₀ ∉ J.
   - hforce1 J: all-ones branch: at B1 r with o_{i₀} = 0, all j∈J digits = w_m = 1, so
     U = false, but U = 1 ⊕ 0 = true. Contra. D ≤ 58 branch: child s3.
7. Case (1,2): α₀ ∈ J → child s4 (U = w_{m₀}); α₀ ∉ J: all-ones → s5; D ≤ 58: X₀ false → s6,
   X₀ true → s7.

Children s3–s7 were each re-checked case by case against the blueprint (see findings).
