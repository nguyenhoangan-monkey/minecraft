# Findings: decoration_seed_1_1_3_2pow58_impossible

## Established Mathematical Facts (Revision 1)
1. **Low-5-bit identity for `(1, 1)`**: Since `(16 : u64) * 1 + (16 : u64) * 1 = 32 ≡ 0 (mod 32)`, `decorationSeed_xor_mask_setWidth` gives `(decorationObs 1 1 w).getLsbD j = w.getLsbD j` for all `w : u64` and `j < 5` with 0 gates. Consequently, all 3 GF(2) gates remain free and the `|S_dir| = 56` (`K = 3`) regime must be analyzed in full.
2. **Concrete 128-seed `DecObsProps` certificate verified for `decorationObs 1 1`**:
   - Using `seedBot k = k` ($k \in \mathrm{Fin}\ 32$), `seedTop k = 0xffffffffffffffe0 ||| k` ($k \in \mathrm{Fin}\ 32$), `seed64 = seedBot ∪ seedTop`, and `seedExtra t = mix64 t` ($t \in \mathrm{Fin}\ 64$):
     - Pairwise surjectivity holds on both `seedTop` and `seedBot` (0 missing patterns across all 2,016 pairs; minimum pattern count 1).
     - Subcube non-constancy holds on all 5 subcubes `seedTop[w_b = 1]` for all `a ≠ b` (minimum count 2).
     - The $64 \times 64$ $\mathbb{F}_2$ observation matrix `V_tab` on `seed64` has **full rank 64 / 64**, with `mulVinv(1)` popcount `28`, `mulVinv(T)` popcount `35`, `mulVinv(~T)` popcount `31`, and `min_{a < b} popcount(mulVinv((V[a] &&& V[b]) ^^^ T)) = 18 ≥ 3` (already $\ge 3$ using only the first 21 dual columns `W_col[0..20]`).
     - `no_xor_imply` holds on `seedExtra` across all `5 ≤ j ≠ m < 64`, `a < 64`, `p : Bool` (0 failures; minimum witness count 2).
3. **Mixed-radix all-ones fiber structure**:
   - `rs.prod ≤ 2 ^ 58` does **NOT** imply `digitWidth rs ≤ 58` (counterexample: `rs = [2^10+1, 2^10+1, 2^10+1, 2^10+1, 2^17+1]` has $M = 57$, `rs.prod < 2^58`, `digitWidth rs = 62`).
   - Instead, surjectivity onto $S$ ($|S| = M$) forces the all-ones fiber $F_1 = \pi_S^{-1}(\vec{1})$ to have minimum fiber size $k = |F_1| \ge 1$ with `2 ^ M * k ≤ rs.prod`. Moreover, within each radix block the elements of $F_1$ form an initial binary segment of length $k_i$ on the complement bits $U_i$ (because $N(y) < N(y') \implies \mathrm{val}_U(y) < \mathrm{val}_U(y')$), giving at most 0, 1, 2, 2 active extra bits on $F_1$ for $k = 1, 2, 3, 4$ (with `¬(e₁ ∧ e₂)` when $k = 3$), and `rs.prod = 2 ^ B` forces `digitWidth rs = B` with zero dead bits.
4. **Exhaustive 3-gate circuit obstructions verified**:
   - Single-output 3-gate circuits on `(obs, w_{>=5})`: all 3,904 un-deduplicated `(tt, Y)` pairs (from all 244 4-var truth tables computable in $\le 3$ GF(2) gates) are killed by our 6-kill classification (0 unclassified). Note that `seed64` alone is NOT sufficient because `w_{j*} = w_m ⊕ (o_a ∧ o_b ∧ o_c)` matches triples such as `(1, 22, 56)` on `seed64`; `no_xor_imply` on `seedExtra` closes it.
   - Two-output (`M = 57, K = 2`): for `k = 1`, only `(o_a ⊕ o_a) ⊕ w_m` and `(o_a ∧ e) ⊕ w_m` are identically 1 on `seedTop` (closed by `twoPow` and `no_xor_imply`); for `k = 2`, all 751 `e`-dependent 3-gate pairs are killed by zero-obs + `pair_surj_bot`/`pair_surj_top` + `no_small_affine64` (0 survivors).
   - Three-output (`K = 3`, zero hidden gates): both Case 3 (`M = 57, |J_obs| = 4, k ∈ {1, 2}`, using the minimal high gate `ℓ_min` and semantic pure-guess counting for `o_{b*}`) and Case 4 (`M = 56, |J_obs| = 5, k ∈ {1, 2, 3, 4}`) are closed by `pair_surj_top`, `subcube_nonconst_top`, and global pairwise elimination (0 survivors).

## Formal Decomposition & Audit Notes (Formal Prover)

### 1. Mathematical Strategy
Realize the Plan of Record (`scratch/blueprint.md`) via five mutually independent, orthogonal subgoals (`decObsProps_1_1`, `mixedRadix_allOnes_fiber_structure`, `no_three_gate_single_bit_match`, `no_three_gate_m57_k2_obstruction`, `no_three_gate_k3_obstruction`), with shared seed/interface definitions (`seedBot`, `seedTop`, `seed64`, `obsVec64`, `targetVec64`, `DecObsProps`, `allOnesFiber`, `isLocallyMixed`) in `-- [START_DEFINITIONS]` and the full simulation reduction (`s1`), output injectivity, 4-way syntactic partition, obs-pure bound, pure-guess surjectivity, triangular locally-guess surjectivity (`2 ^ (M + n_lg) ≤ rs.prod`), and exhaustive arithmetic case split (`s7`) proved inline in `-- [START_PROOF]`.

### 2. Proposed Lemmas
1. `decObsProps_1_1 : DecObsProps (decorationObs 1 1)` — pure cryptographic/2-adic certification on 128 concrete seeds + explicit 64×64 $\mathbb{F}_2$ inverse matrix.
2. `mixedRadix_allOnes_fiber_structure` — pure mixed-radix fiber minimality (`1 ≤ k ∧ 2 ^ S.card * k ≤ rs.prod`), power-of-two exactness (`rs.prod = 2 ^ B → digitWidth rs = B ∧ 2 ^ S.card * k = 2 ^ B`), and `k ∈ {1, 2, 3}` initial-segment extra-bit structure on `allOnesFiber rs S`.
3. `no_three_gate_single_bit_match` — unified single-output `≤ 3`-gate GF(2) obstruction against `DecObsProps obs` (discharges both `J_obs ⊆ {0..4}` and `M = 58`).
4. `no_three_gate_m57_k2_obstruction` — two-output (`K = 2`) `≤ 3`-gate obstruction for `M = 57` (`k = 1` dead-on-`seedTop` and `k = 2` single global `e`), with explicit `hguess₁, hguess₂`.
5. `no_three_gate_k3_obstruction` — three-output (`K = 3`, zero hidden gates) obstruction for Case 3 (`M = 57, |J_obs| = 4`, covering `a1A`, `a1B`, `a2`) and Case 4 (`M = 56, |J_obs| = 5`, covering unified `k ≤ 3` and `k = 4`).

### 3. Integration Plan
`-- [START_PROOF]` executes `s1` (`circuitDecoder_bitVec_iff`, `concreteUFast_gf2Fast`), establishes output injectivity, builds the 4-way partition `(J_obs, J_dir, J_pgate, J_mixed)`, uses `no_three_gate_single_bit_match` (`s4`) for `J_obs ⊆ {0..4}`, proves pure-guess surjectivity (`|J_guess| ≤ 58`), invokes `mixedRadix_allOnes_fiber_structure` (`s3`) on `S_dir`, proves triangular locally-guess surjectivity (`2 ^ (M + n_lg) ≤ rs.prod`) for `K = 3`, and dispatches all four remaining `(M, |J_obs|, K)` regimes to `s4`, `s5`, and `s6` using `decObsProps_1_1` (`s2`).

### 4. Divergence
Surgical soundness and typing refinements applied following the 4-point semantic self-audit (the blueprint has no single `[CRUX]` step — difficulty is distributed across `s2`–`s6`, all five of which preserve their exact mathematical roles):
1. **Soundness fix in `s6(b)` (`M = 56, K = 3`)**: Using `wireSupport`-based `n_pg ≤ 1` made `s6(b2)` and `s6(b3)` false (counterexample: Gate 0 `w_61 = o_0 ⊕ e_1`, Gate 1 `w_62 = (.gate 0) ⊕ e_d`, Gate 2 `w_63 = w_5 ⊕ e_2` has `o_0 ∈ wireSupport (.gate 1)` so `n_pg = 1`, yet satisfies all hypotheses of `s6(b3)`). Replaced by **direct line-input mixing** `isLocallyMixed p isObs ℓ`, proved triangular locally-guess surjectivity `2 ^ (M + n_lg) ≤ rs.prod` inline in `-- [START_PROOF]` (yielding `≥ 2` locally-mixed gates for `k ∈ {1, 2, 3}` and `≥ 1` for `k = 4`), and unified `k ∈ {1, 2, 3}` into one clause (with `k = 1, 2` specializations setting unused `e_r := fun _ => false`).
2. **Cleaner, stronger hypotheses in `s6(a1)` (`M = 57, |J_obs| = 4, k = 1`)**: Split `(a1)` into `(a1A)` (`∃ ℓ', (j ℓ').val = bStar.val`, with `∀ ℓ : Fin 3, isLocallyMixed p isObs ℓ` proved by triangular surjectivity) and `(a1B)` (`∀ ℓ, 5 ≤ (j ℓ).val`, with a direct non-`bStar` obs wire on `p.lines 0` proved by Gate-0 surjectivity).
3. **Explicit `hguess₁, hguess₂` in `s5`**: Added `∃ x ∈ p.wireSupport (.gate ℓ_r), ¬ isObs x` (directly given by `J_gate`), ruling out degenerate 3-obs wires in `s5(a)`. Note for child prover of `s5(a)`: pick `ℓ_mix` as the *earliest* gate in `{ℓ₁, ℓ₂}` with an obs wire in its `wireSupport`.
4. **Strict typing in `s3`**: Stated power-of-two exactness as `digitWidth rs = B ∧ 2 ^ S.card * k = 2 ^ B` instead of `k = 2 ^ (B - S.card)` (avoiding `Nat` subtraction), and omitted the redundant `k = 4` clause in `s3(c)` since `M = 56, k = 4` already triggers `rs.prod = 2 ^ 58` (`s3(b)`).
