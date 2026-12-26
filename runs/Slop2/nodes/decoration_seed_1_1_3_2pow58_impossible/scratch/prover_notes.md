# Prover Notes: `decoration_seed_1_1_3_2pow58_impossible`

## Core Mathematical Idea
We prove $\neg\,\mathrm{DecorationSeedTheorem}\ 1\ 1\ 3\ (2^{58})$ via a two-layer circuit-complexity lower bound separating:
1. **Concrete 2-adic + GF(2) certificate (`DecObsProps11`)** on `decorationObs 1 1` evaluated on the 64 structured test seeds `seed64`, and
2. **Coordinate-independent structural impossibility** for any 3-gate GF(2) circuit `c` over `{const, xor, and}` inverting `obs` with mixed-radix search space `rs.prod ≤ 2 ^ 58`, partitioned by wire-support classes (`G_const`, `G_obs`, `G_guess`, `G_mix` and `S_obs`, `S_guess`, `S_mix`) and guess-cardinality regimes `|S_guess| ∈ {58, 57, 56}`.

This realizes the Plan of Record in `scratch/blueprint.md` faithfully, decomposing the root theorem into its five genuinely independent, orthogonal `[LEMMA]` subgoals (`s2`–`s6`) while discharging `[s1]` (`[CITE]`) and `[s7]` (`[ELEM]`) inline in `-- [START_PROOF]`.

## Complete Closed Informal Proof

### Step 1 (`[s1]`, inline in `-- [START_PROOF]`): Reduction to `Gf2Circuit`
Suppose for contradiction that `⟨N, hNle, R, hdec⟩ : DecorationSeedTheorem 1 1 3 (2 ^ 58)`.
By `circuitDecoder_bitVec_iff.mp hdec`, `R.reconstruct` lies in `ConcreteUFast u64 3 N 64`.
By `concreteUFast_gf2Fast`, there exist a mixed-radix base list `rs : List ℕ` with `hrs : rs.prod = N` (hence `rs.prod ≤ 2 ^ 58`) and a GF(2) circuit `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` such that for all `o : u64` and `g : Fin rs.prod`,
$$\mathrm{BitVec.ofFnLE}(c.\mathrm{eval}\ \mathrm{gf2Interp}\ (\mathrm{inputWires}\ rs\ o\ g)) = R.\mathrm{reconstruct}\ o\ (g.\mathrm{cast}\ hrs).$$
For any `w : u64`, setting `g := (R.witness w).cast hrs.symm` gives `(g.cast hrs) = R.witness w`, so by `R.complete w` we obtain `CircuitInverts (decorationObs 1 1) rs c`.

### Step 2 (`[s2]`, subgoal `decorationSeed_1_1_empirical_props`): Concrete Certificate
We show `DecObsProps11 (decorationObs 1 1)`:
- `low_lt5`: From `decorationSeed_xor_mask_setWidth w 1 1 (k := 0)` with `16 * 1 + 16 * 1 = 32#64`, bits `0..4` of `32#64` are `false`, so `(decorationObs 1 1 w).getLsbD j = w.getLsbD j` for all `j < 5`.
- `lin_indep`: Evaluate `decorationObs 1 1 (seed64 r)` into the 64-entry table `obsTable11` (verified in 4 batches of 16 via `decide +kernel`). The $64 \times 64$ GF(2) matrix `obsTable11` has full rank 64 with explicit inverse `dualRows11`, giving exact dual-basis coordinates `u64Cert` (weight 28) and `u65Cert` (weight 35), with `u64Cert ^^^ u65Cert` of weight 31. Any weight-$\le 6$ linear relation against `[obsTable11, 1, v_hi]` must have `(c1, chi) = (false, false)` and `mask = 0`.
- `pair_11_B0`, `pair_00_B0`, `pair_01_B0`, `pair_11_B1`, `pair_00_B1`, `pair_01_B1`, `half0_xor2_ne_vhi`, `seed64_and_xor_pair`: each is reduced to an `orMaskList` bitmask equality on `obsTable11` verified in-kernel via `decide +kernel` (with `i ≠ j` guards on `pair_01_*` and `seed64_and_xor_pair`).

### Step 3 (`[s3]`, subgoal `obs_only_regime_bounds`): Invariants & 3-Gate Obs-Only Barrier
Given `DecObsProps11 obs`, `rs.prod ≤ 2^58`, `c.size ≤ 3`, and `CircuitInverts obs rs c`:
1. Output injectivity: if `c.outputs k₁ = c.outputs k₂` with `k₁ ≠ k₂`, evaluating at `BitVec.twoPow 64 k₁.val` gives `true = false`.
2. Nonempty wire support: empty support makes an output constant, refuted by `0#64` vs `BitVec.allOnes 64`.
3. Guess capacity: the guess-only output map $\Psi : \mathrm{Fin}\ rs.\mathrm{prod} \to (S_{\mathrm{guess}}\ c \to \mathrm{Bool})$ is surjective (realize any `f` via `w = ofFnLE (if k ∈ S_guess then f k else false)` using `Program.trace_congr`), so $2^{|S_{\mathrm{guess}}|} \le rs.\mathrm{prod} \le 2^{58}$, hence $|S_{\mathrm{guess}}| \le 58$.
4. Obs-only 3-gate barrier: no wire in `S_obs c` computes $w_k$ for $k \ge 5$:
   - Direct obs input `o_i`: refuted by `not_zero_B0 i`.
   - Gate `r ∈ G_obs c` (`r.val < 3`), by strong induction on `r.val`:
     - `const`: non-constant `w_k`.
     - `AND(u, v)`: obs input killed by `not_one_B1`; `const`/`u = v` reduces to `< r`; two distinct non-constant earlier gates force gate `0` to be `o_i ∧ o_j` (killed by `not_one_B1 i`) or `o_i ⊕ o_j` (killed by `pair_00_B1 i j` on `B1`).
     - `XOR(u, v)`:
       - 0 `AND`s in cone: every 3-gate XOR/const cone reduces to `L.foldr (^^) b` with `L.length ≤ 4` (if `r = g1 ⊕ g0` and `g1` uses `g0`, `g0` cancels leaving len $\le 2$; otherwise len $\le 2 + 2 = 4$), so `wt(obsMask L) + b.toNat + 1 ≤ 6`, refuted by `lin_indep`.
       - Only `g0` is `AND` (`o_i ∧ o_j`): reduces to `(o_i ∧ o_j) ⊕ L(o) ⊕ b` with `|L| + b.toNat ≤ 2`, refuted when `o_i = 0` by `not_one_B1`/`not_one_B0` (`|L| = 0`), `pair_00_B1`/`pair_00_B0` (`|L| = 1`), or `half0_xor2_ne_vhi` (`|L| = 2, b = false`).
       - Only `g1` is `AND`: `g0 = const` reduces above; `g0 = o_i ⊕ o_j` has `g1 = o_l ∧ B` (or `g1 = g0`), so `o_l = 0` collapses `r` to `o_m` (`pair_00_B1`) or `o_i ⊕ o_j` (`half0_xor2_ne_vhi`).
       - Both `g0, g1` are `AND`: `r` vanishes when `o_i = 0` (if `g1` uses `g0`) or when `o_i = o_l = 0` (`pair_00_B1`), contradicting `w_k = 1` on `B1`.
5. Counting: $S_{\mathrm{obs}} \subseteq \{0..4\} \implies |S_{\mathrm{obs}}| \le 5$. With $|S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| = 64$, $|S_{\mathrm{mix}}| \le 3$, $|S_{\mathrm{guess}}| \le 58$, we get $|S_{\mathrm{guess}}| \in \{58, 57, 56\}$.

### Step 4 (`[s4]`, subgoal `regime_card58_impossible`): `|S_guess| = 58`
Here `rs.prod = 2 ^ 58`, `D = digitWidth rs = 58`, and $\Psi$ is a bijection.
- Case `|G_guess| = 0`: every guess input `j : Fin 58` equals `w_m` for a unique `m ∈ S_guess`.
  - If `S_guess ⊆ {5..63}`: pick `a ∈ S_mix` with `a ≥ 5`. Top `AND` fails on `2^a`/`B1`; 0-`AND` affine fails by `lin_indep`+`2^a`; `XOR` with $\ge 1$ `AND` collapses under $w_{S_{\mathrm{guess}}} = 0$ (which holds on `B0` and `2^a`) or via `seed64_and_xor_pair` on all 64 seeds.
  - If `S_guess ∩ {0..4} ≠ ∅`: `|S_obs| = 3` gives Gate 0 `boolBin isXor o_i w_m = w_a` (killed by `2^a`/`obs_xor_ne_bits`); `|S_obs| = 4` leaves a unique `l_0 ∈ S_guess ∩ {0..4}` and all `a ∈ S_mix` have `a ≥ 5`, closing both `r_0` output and `r_0` helper cases (noting in `o_{i_0} = w_a ⊕ w_{m_0} ⊕ w_{m_1}` with one `m` equal to `l_0 < 5` and the other `≥ 5`, `v_hi` cancels on `seed64` giving `o_{i_0} = o_{l_0}`, refuted by `lin_indep` if `i_0 ≠ l_0` and by `2^a` if `i_0 = l_0` since `o_{l_0} = w_{l_0}`).
- Case `|G_guess| ≥ 1`: if `|G_const| = 1`, `W.guess` is constant on `B0`, making `o_i` constant on `B0`; if `|G_const| = 0`, `Ψ(0) = fun _ => false` zeroes all guess inputs and guess gates whenever `∀ k ∈ S_guess, w_k = 0`, closing `|G_mix| = 1` and `|G_mix| = 2` (with `i_0 = l_0` handled at `2^a`).

### Step 5 (`[s5]`, subgoal `regime_card57_impossible`): `|S_guess| = 57`
Here `rs.prod ≤ 2 ^ (57 + 1)`. Using generalized `digitBits_allOnes_forcing_k` (for $k = 1$ and $k = 2$):
- Case `(|S_obs|, |S_mix|) = (4, 3)`: `G_mix = univ`, `|J| = 57`; whether `l_0 ∈ S_guess` or `l_0 ∈ S_mix`, two high mixed outputs force distinct `α_0 ≠ α_1 ∉ J`, refuted by pigeonhole (`D ≤ 58`) or `digitBits_allOnes_forcing_k` ($k = 1$, `D ≥ 59`, using `allOnes ⊕ 2^a` when `i_0 = l_0` and `pair_01_B1` / `not_one_B1` otherwise).
- Case `(|S_obs|, |S_mix|) = (5, 2)`: `S_obs = {0..4}`, `S_guess ⊆ {5..63}`, `S_mix = {a, b}` (`a, b ≥ 5`). All four gate-budget subcases (`|G_mix| ∈ {2,3}` with no other gates, `|G_obs| = 1`, `|G_const| = 1`, `|G_guess| = 1`) are closed using `digitBits_allOnes_forcing_k` ($k = 1$ when `|J| = 57`, $k = 2$ when `γ` outputs `k_0 ∈ S_guess` so `|J| = 56`), `lin_indep`, `B0`/`B1` witnesses, and algebraic test seeds `2^a, 2^b, 2^a ⊕ 2^b, allOnes ⊕ 2^a, allOnes ⊕ 2^a ⊕ 2^{k_0}`.

### Step 6 (`[s6]`, subgoal `regime_card56_impossible`): `|S_guess| = 56`
Rigidly forces `S_obs = {0..4}`, `|S_mix| = 3`, `c.size = 3`, `G_mix = univ`, `|J| = 56`, and three mixed output gates `a, b, c ≥ 5`. Gates 0 and 1 force distinct `α_0 ≠ α_1 ∉ J`. Gate 2 without a 3rd extra wire `α_2` is killed on `2^c`/`B1` (`AND`) or `lin_indep`+`2^c` (`XOR`). With a 3rd extra wire `α_2 ∉ J ∪ {α_0, α_1}`, `digitBits_allOnes_forcing_k` ($M = 56, k = 2$) gives a pigeonhole contradiction for `D ≤ 58`, and for `D ≥ 59` allows at most one extra wire to be `true` on `H`, contradicted in all four combinations of `(α_1, α_2)` via `pair_00_B1`, `allOnes ⊕ 2^a`, and `allOnes ⊕ 2^b`.

### Step 7 (`[s7]`, inline in `-- [START_PROOF]`): Integration
Combine Steps 1–6 via `rcases` on `hcase : (S_guess c).card = 58 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 56` to derive `False`.
