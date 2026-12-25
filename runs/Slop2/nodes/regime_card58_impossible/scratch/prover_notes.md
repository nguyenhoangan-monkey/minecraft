# Prover Notes: `regime_card58_impossible`

## 1. Mathematical Idea & Decomposition Structure

We are given `obs : u64 → u64` satisfying `DecObsProps11 obs`, a mixed-radix list `rs : List ℕ` with `digitWidth rs = 58`, and a `Gf2Circuit (64 + digitWidth rs) 64` circuit `c` with `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, nonempty output supports, output partition `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `(S_mix c).card ≤ (G_mix c).card`, `S_obs c ⊆ {0, 1, 2, 3, 4}`, and `(S_guess c).card = 58`. We must derive `False`.

The proof follows the Plan of Record (`scratch/blueprint.md`) directly, using two core mathematical mechanisms (a finite equal-cardinality bijection with zero-preservation on obs-free wires, and a covered-guess mixed-gate algebraic exclusion) organized across an orthogonal 2×2 regime partition plus the standalone bijection engine:

1. **Gate partition identity (inline `[ELEM]`):** Every gate `r : Fin c.size` falls into exactly one of `G_const c`, `G_obs c`, `G_guess c`, `G_mix c` according to the two booleans `(wireUsesObs c (.gate r), wireUsesGuess c (.gate r))`. Since these four finsets are pairwise disjoint and their union is `Finset.univ : Finset (Fin c.size)`, we have
   `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.

2. **Output counting (inline `[ELEM]`):**
   - From `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}`, `(S_obs c).card ≤ 5`.
   - From `hsum` and `hcard58`, `(S_obs c).card + (S_mix c).card = 6`.
   - Thus either:
     - `(S_obs c).card = 5`: then `S_obs c = {0, 1, 2, 3, 4}` (by `Finset.eq_of_subset_of_card_le`) and `(S_mix c).card = 1`.
     - `(S_obs c).card ≠ 5`: then `(S_obs c).card ≤ 4` and `2 ≤ (S_mix c).card`.
   - Sub-splitting each branch on `(G_guess c).card = 0` vs `1 ≤ (G_guess c).card`:
     - When `(S_obs c).card ≠ 5` and `1 ≤ (G_guess c).card`: since `(S_mix c).card ≤ (G_mix c).card` (`hmixle`) and `(G_guess c).card + (G_mix c).card ≤ c.size ≤ 3` (by the gate partition identity), we get `(S_mix c).card ≤ 2`, forcing `(S_mix c).card = 2` and `(S_obs c).card = 4`.

3. **Five independent subgoals matching `scratch/blueprint.md` (`[s1]`–`[s5]`):**
   - **`[s1]` `card58_guessOnly_zero_on_S_guess`** (`[LEMMA]`): Pure finite bijection + strong induction on gate index. Assuming `CircuitInverts obs rs c`, `(S_guess c).card = digitWidth rs`, and `G_const c = ∅`, define `Φ : (Fin D → Bool) → (S_guess c → Bool)` evaluating `c.outputs k` (`k ∈ S_guess c`) on zero-padded observation inputs. `CircuitInverts` makes `Φ` surjective between finite types of equal cardinality `2^D`, hence injective. Since `G_const c = ∅`, every gate in `c` has nonempty wire support and is therefore `Gf2Op.xor` or `Gf2Op.and` (never `Gf2Op.const b`), so by strong induction on gate index every wire evaluates to `false` on the all-`false` input, giving `Φ(0) = 0`. Thus if `w` clears all bits in `S_guess c` and `g` inverts `w`, then `Φ(digitBits rs g) = 0 = Φ(0)`, so `digitBits rs g = 0` and every obs-free wire evaluates to `false`.
   - **`[s2]` `card58_obs5_noGuessGate_impossible`** (`[LEMMA]` `[CRUX]`): `S_obs c = {0,1,2,3,4}`, `(S_mix c).card = 1`, `(G_guess c).card = 0`. Every guess input is directly covered by a unique `m ∈ S_guess c` (`m ≥ 5, m ≠ b` where `S_mix c = {b}`, `b ≥ 5`). Splits on the number of earlier `G_mix` gates before `r_out`:
     - Block B1 (0 earlier mixed gates read): `w_b = boolBin isXor u w_m` (`and` fails at `2^b`; `xor` gives a 5-shape obs-cone formula equal to `w_b ^^ w_m`, refuted by `lin_indep`, `pair_pattern_lo`, `triple_and_xor_not_zero`, `obs_pair_and_ne_obs`, and `triple_and_sep6` + `sep6`).
     - Block B2 (1 unique earlier mixed gate `g_mix` read): subcases for `v ∈ G_const` vs `v ∈ {o_l, w_{m_2}, g_obs, g_mix}` (order-independent since `g_obs` cannot read `g_mix` and has no room for another gate before `r_out ≤ 2`), refuted by `2^b`, `0`, `pair_pattern_lo/hi`, `lin_indep`, and `obs_pair_and_ne_obs`.
     - Block B3 (both gates `0, 1` before `r_out = 2` are in `G_mix`): explicit case split on `(isXor, isXor_1, isXor_0)` and inputs of `g_1, r_out`, refuted by `2^b`, `pair_pattern_lo/hi`, `lin_indep` (H4-alg), `pair_not_imp_hi_b`, and `obs_pair_and_ne_obs`.
   - **`[s3]` `card58_obs5_hasGuessGate_impossible`** (`[LEMMA]`): `S_obs c = {0,1,2,3,4}`, `(S_mix c).card = 1`, `1 ≤ (G_guess c).card`, plus `hzero` instantiated from `[s1]`.
     - Case 3A (`|G_const| = 1`): forces `|G_const| = |G_guess| = |G_mix| = 1, G_obs = ∅`. Splits on whether `γ ∈ G_guess` is an output (handling both two-guess-input `γ` via direct zero-forcing on the unique uncovered index `j*`, and `const`-plus-guess-input `γ` yielding `w_m` or `¬ w_{k_0}`).
     - Case 3B (`G_const = ∅`): `hzero rfl` forces every obs-free wire to `false` on `2^b` and `0..31`; remaining profiles `(|G_obs|, |G_mix|) ∈ {(0, 1), (1, 1), (0, 2)}` (explicitly checking both `r_out = r_0` and `r_out = r_1` in `(0, 2)`) are refuted by `2^b` and `pair_pattern_lo/hi`.
   - **`[s4]` `card58_obsLt5_hasGuessGate_impossible`** (`[LEMMA]`): `S_obs c ⊆ {0..4}`, `(S_obs c).card = 4`, `(S_mix c).card = 2`, `1 ≤ (G_guess c).card`, plus `hzero` from `[s1]`. Rigidly forces `c.size = 3, G_const = G_obs = ∅, |G_guess| = 1, |G_mix| = |S_mix| = 2`, both mixed gates `r_0 < r_1` being outputs `a ≠ b`. Let `u` be the unique element of `{0..4} \ S_obs c`. Case 4A (`u ∈ S_guess c`): `a, b ≥ 5`, refuted at `r_0` using `2^a` and `pair_pattern_lo u i false true` + `low5` + `hzero`. Case 4B (`u ∉ S_guess c`): all `k ∈ S_guess c` have `k ≥ 5`; if `a ≥ 5`, refuted at `r_0` by (H5-alg); if `a < 5`, then `a = u`, `b ≥ 5`, `r_0` evaluates to `o_u`, and `r_1` outputs `w_b` from `{o_i, o_u, obs-free v}`, refuted by (H5-alg) / `pair_pattern_lo/hi` / `2^b`.
   - **`[s5]` `card58_obsLt5_noGuessGate_impossible`** (`[LEMMA]`): `S_obs c ⊆ {0..4}`, `(S_obs c).card + (S_mix c).card = 6`, `2 ≤ (S_mix c).card`, `(S_mix c).card ≤ (G_mix c).card`, `(G_guess c).card = 0`. All 58 guess inputs are covered by `S_guess c`. Let `r_0 = min G_mix c`.
     - Subcase 5A (`r_0` is an output `a`): `w_a = boolBin isXor w_m Y` (`Y = o_i` killed for all `a ≠ m`, including both `< 5` when `|S_obs| = 3`, by odd-weight `lin_indep`; `Y = r' ∈ G_obs` forces `|S_obs| = 4` so `a ≥ 5 ∨ m ≥ 5`, killed by `pair_pattern_lo`, `lin_indep`, or `pair_not_imp_hi_b`).
     - Subcase 5B (`r_0` is not an output): forces `c.size = 3, G_mix = univ, |S_obs| = 4, r_1 → a, r_2 → b`. Refutes all forms of `r_1` except the sole surviving exception `a < 5, r_0 = o_a ^^ w_{m_0}, r_1 = o_a`, where `b ≥ 5` and all `m ∈ S_guess` have `m ≥ 5, m ≠ b`, and `r_2` outputting `w_b` over semantic inputs `{o_p, w_m, r_0}` (explicitly including syntactic `(o_i, r_1)` and `(r_1, r_1)` as `(o_p, o_q)`) is refuted in all cases.

## 2. 4-Point Semantic Self-Audit

1. **Boundary & Counterexample**:
   - `[s1]`: `D = 0` holds vacuously; `G_const c = ∅` is strictly necessary (counterexample: `const 1` + `xor` inverting a bit at `D = 2`).
   - `[s2]`–`[s5]`: `c.size = 0` impossible since `|S_mix| ≥ 1 ⟹ |G_mix| ≥ 1`; `c.size ∈ {1, 2, 3}` all covered; every `pair_pattern_lo/hi` application checks index distinctness explicitly; `[s5]` explicitly closes the syntactic-vs-semantic `(o_i, r_1)` case and the `|S_obs| = 3` two-low-bit case.
2. **Hypothesis Completeness**:
   - Every hypothesis needed by each child is explicit in its Lean signature; in `[s2]`–`[s5]`, pairwise disjointness of `S_obs, S_guess, S_mix` and their sum `= 64` imply they partition `Fin 64` (so `hne` is automatic), and `hinj` gives `(S_mix c).card ≤ (G_mix c).card`.
3. **Anti-Tautology & Genuine Progress**:
   - Five orthogonal, strictly simpler subgoals (one pure bijection lemma without `DecObsProps11` or `c.size ≤ 3`, plus four disjoint regime lemmas); no restatement, no quantifier swap, no unused child (all 5 are directly invoked in `-- [START_PROOF]`).
4. **Strict Typing**:
   - Zero `Nat` subtraction or division in any subgoal signature or in the top-level proof.
