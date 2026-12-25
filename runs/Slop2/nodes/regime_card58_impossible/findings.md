# Findings: regime_card58_impossible

## Verified Mathematical Findings (Informal Phase, Revision 1)

Independent verification script: `nodes/regime_card58_impossible/scratch/verify_card58.py`.

1. **Clean 5-Child Orthogonal Decomposition**:
   With `|S_guess| = 58 = digitWidth rs`, `|S_obs| + |S_mix| = 6`, `S_obs ⊆ {0, 1, 2, 3, 4}`, and `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3`, the problem splits cleanly into five mutually independent subgoals:
   - `card58_guessOnly_zero_on_S_guess`: pure equal-cardinality bijection (`Φ : (Fin D → Bool) → (S_guess c → Bool)`) + strong induction under `G_const c = ∅` showing that clearing `S_guess c` forces all guess digits and all obs-free wires to `false`. Verified exhaustively on all surjective 1-gate ($D = 1, 2, 3$) and 2-gate ($D = 2$, 356 circuits) circuits; also confirmed by explicit counterexample ($D = 2$, `const 1` + `xor`) that `G_const c = ∅` is strictly necessary.
   - `card58_obs5_noGuessGate_impossible` (`[CRUX]`): `S_obs = {0..4}`, `|S_mix| = 1`, `G_guess = ∅`. Collapses cleanly into 3 blocks: (B1) `r_out` reads no earlier `G_mix` gate (unified 5-shape obs-cone theorem covering all 0/1/2 guess-free gate combinations at once, using `sep6` for `o_i ∧ o_p ∧ o_q`), (B2) `r_out` reads a unique earlier `G_mix` gate with optional `G_const` or `G_obs` (order-independent), and (B3) both gates `0, 1` before `r_out = 2` are in `G_mix`.
   - `card58_obs5_hasGuessGate_impossible`: `S_obs = {0..4}`, `|S_mix| = 1`, `1 ≤ |G_guess|`. Splits on `|G_const| = 1` vs `G_const = ∅` (handling both `r_out = r₀` and `r_out = r₁` when `|G_mix| = 2`).
   - `card58_obsLt5_hasGuessGate_impossible`: `|S_obs| = 4`, `|S_mix| = 2`, `1 ≤ |G_guess|` (rigidly forces `G_const = G_obs = ∅`, `|G_guess| = 1`, `|G_mix| = 2`, both mixed gates outputs). Uses `hzero` uniformly regardless of the index of `γ ∈ G_guess` relative to `r₀ < r₁`.
   - `card58_obsLt5_noGuessGate_impossible`: `|S_obs| ≤ 4`, `2 ≤ |S_mix|`, `G_guess = ∅`. Covers both `|S_obs| = 3` (where odd-weight `lin_indep` kills `o_i = w_a ⊕ w_m` even when both `a, m < 5`) and `|S_obs| = 4`.

2. **Syntactic-vs-Semantic Catch in `card58_obsLt5_noGuessGate_impossible` (Subcase 5B)**:
   In the sole surviving low-bit exception (`a < 5`, `r₀ = o_a ⊕ w_{m₀}`, `r₁ = r₀ ⊕ w_{m₀} = o_a`), `r₁` is syntactically in `G_mix c` while semantically equal to `o_a`. Consequently `r₂ ∈ G_mix c` (outputting `w_b`, `b ≥ 5`) CAN syntactically take `(o_i, r₁)` or `(r₁, r₁)` as inputs, which would violate `Gate1Pair.mayUseGuess` if `r₁` were replaced by `.obs a`. Discharging the semantic `(o_p, o_q)` case directly (`and` by `pair_pattern_hi`, `xor` by `pair_pattern_lo` / `2^b`, checked on all 320 pairs `(a < 5, i < 64)`) closes this gap cleanly.

3. **`sep6` Separation & Strengthened `(H2)`**:
   Verified `(sep6 t).getLsbD k = k.testBit t` for all $t \in \mathrm{Fin}\,6$, $5 \le k < 64$, separating all 1,711 pairs $5 \le b < m < 64$, while all 7 zero-triples of `obsTable11` vanish on `sep6Obs`. Also verified `(o_p ∧ o_q) ⊕ o_l = w_a ⊕ w_b` (`a, b ≥ 5, a ≠ b`) is already refuted on `0..31` alone (`pair_pattern_lo`) plus `2^a` for all $64^3$ triples without needing `lin_indep`.


## Formal Decomposition Plan (`formal` Phase)

### 1. Mathematical Strategy
Realize the Plan of Record (`scratch/blueprint.md`) directly without introducing any new tree-wide definitions. Using the elementary `Finset` gate-partition identity `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`, `(S_obs c).card ≤ 5`, `(S_obs c).card + (S_mix c).card = 6`, and `(S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`, we split orthogonally along `(S_obs c).card = 5` vs `≠ 5` and `(G_guess c).card = 0` vs `1 ≤ (G_guess c).card`, while factoring out the pure equal-cardinality zero-preservation bijection `card58_guessOnly_zero_on_S_guess` and passing its specialization `hzero` into both `1 ≤ (G_guess c).card` regimes.

### 2. Proposed Lemmas
1. `card58_guessOnly_zero_on_S_guess`: Given `CircuitInverts obs rs c`, `(S_guess c).card = digitWidth rs`, and `G_const c = ∅`, any inverting `(w, g)` with `∀ k ∈ S_guess c, w.getLsbD k.val = false` forces all `digitBits rs g j = false` and all obs-free wires `v` to evaluate to `false`.
2. `card58_obs5_noGuessGate_impossible` (`[CRUX]`): Refutes `S_obs c = {0, 1, 2, 3, 4}`, `(S_mix c).card = 1`, `(G_guess c).card = 0` via the 3-block covered-guess mixed-gate analysis (including the 5-shape obs-cone theorem and `sep6`).
3. `card58_obs5_hasGuessGate_impossible`: Refutes `S_obs c = {0, 1, 2, 3, 4}`, `(S_mix c).card = 1`, `1 ≤ (G_guess c).card` given `hzero`.
4. `card58_obsLt5_hasGuessGate_impossible`: Refutes `S_obs c ⊆ {0, 1, 2, 3, 4}`, `(S_obs c).card = 4`, `(S_mix c).card = 2`, `1 ≤ (G_guess c).card` given `hzero`.
5. `card58_obsLt5_noGuessGate_impossible`: Refutes `S_obs c ⊆ {0, 1, 2, 3, 4}`, `(S_obs c).card + (S_mix c).card = 6`, `2 ≤ (S_mix c).card`, `(S_mix c).card ≤ (G_mix c).card`, `(G_guess c).card = 0`.

### 3. Integration Plan
In `-- [START_PROOF]`, prove the gate-partition cardinality identity inline (`Finset.card_union_of_disjoint` + `ext`), instantiate `hzero` from `card58_guessOnly_zero_on_S_guess`, and dispatch the 2×2 case split directly to `card58_obs5_noGuessGate_impossible`, `card58_obs5_hasGuessGate_impossible`, `card58_obsLt5_noGuessGate_impossible`, and `card58_obsLt5_hasGuessGate_impossible`. All five subgoals are cited in `-- [START_PROOF]`, and `-- [START_DEFINITIONS]` remains empty.

### 4. Divergence
None. The decomposition realizes `scratch/blueprint.md` (`[s1]`–`[s6]`) verbatim; the `[CRUX]` step is carried by `card58_obs5_noGuessGate_impossible` (`[s2]`).
