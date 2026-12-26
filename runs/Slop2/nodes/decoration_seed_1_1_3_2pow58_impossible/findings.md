# Findings: decoration_seed_1_1_3_2pow58_impossible

## Established Facts (Revision 1)
1. **Exact 2-adic behavior at `(1, 1)`**: Since `16 * 1 + 16 * 1 = 32 = 2^5`, `decorationSeed_xor_mask_setWidth` at `k = 0` gives `(decorationObs 1 1 w).getLsbD j = w.getLsbD j` for all `j < 5` (all 5 low bits visible with 0 gates, unlike `(1, 0)` where bit 4 is inverted and costs 2 gates).
2. **Exact empirical certificate on `seed64`** (verified via Python against `Minecraft/Reference.lean`, bit-exact with `Example_1_0.lean` at `(1, 0)`):
   - The 64×64 GF(2) matrix `obsTable11` of `decorationObs 1 1 (seed64 r)` has **full rank 64** (invertible; exact inverse `dualRows11` computed).
   - The 64×66 matrix `[obsTable11, 1, v_hi]` has 2-dimensional nullspace spanned by `u64Cert = 0x3f5b2c08dc204ae4#64` (obs weight 28, total weight 29) and `u65Cert = 0x7128f21c65f8eef5#64` (obs weight 35, total weight 36), with `u64Cert ^^^ u65Cert = 0x4e73de14b9d8a411#64` (obs weight 31, total weight 33). Minimum nullspace weight is 29.
   - All 10 fields of `DecObsProps11` (`low_lt5`, `lin_indep`, `pair_11_B0`, `pair_00_B0`, `pair_01_B0`, `pair_11_B1`, `pair_00_B1`, `pair_01_B1`, `half0_xor2_ne_vhi`, `seed64_and_xor_pair`) pass with 0 failures.
3. **Refuted false shortcuts (avoid downstream)**:
   - `o_l ∧ (o_i ⊕ o_j) = 0` on `B0` alone has **10** failing triples on 32 seeds; must test on full 64-seed `seed64` (`seed64_and_xor_pair`, 0 failures).
   - `not_zero_B0_quarter` (clearing 2 bits `< 5` in `B0`, leaving 8 seeds) has **3** failing triples; not needed because `|S_obs| = 3` forces `G_mix = {0, 1, 2}` and Gate 0 is killed directly by `obs_xor_ne_bits` + `2^a`.
   - `not_one_B1_half` / `not_zero_B0_half` fail when `i_0 = l_0` (since `o_{l_0} = w_{l_0}`); handle `i_0 = l_0` algebraically via `allOnes ⊕ 2^a` or `2^a`.
   - In `|S_guess| = 56, D ≥ 59`, testing only `B1` does not kill `α_1 = w_b ⊕ w_a, α_2 ∈ {w_c ⊕ w_a, w_c ⊕ w_b}`; must use `allOnes ⊕ 2^a` / `allOnes ⊕ 2^b`.
   - `Minecraft/Decoration/Example_1_0.lean` is a `module` whose helper lemmas are private, so shared definitions/helpers cannot be imported from it and must be defined in the scaffold.
4. **Source attribution**: Proof architecture adapted from `Minecraft/Decoration/Example_1_0.lean` (in workspace), extended with a 3-gate obs-only barrier, 3-gate card-58 mixed refutation, generalized `digitBits_allOnes_forcing_k` ($k = 1, 2$), and the new `|S_guess| = 56` regime.


## Decomposition Plan (Formal Prover)

### 1. Mathematical Strategy
We decompose `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)` along the exact structural boundaries established in `scratch/blueprint.md`: after reducing `DecorationSeedTheorem` to an inverting 3-gate `Gf2Circuit` inline (`circuitDecoder_bitVec_iff` + `concreteUFast_gf2Fast`), we isolate (a) the concrete 2-adic and 64-seed GF(2) certificate `DecObsProps11 (decorationObs 1 1)`, (b) the coordinate-independent 3-gate obs-only barrier and basic capacity invariants (`S_obs ⊆ {0..4}` and `|S_guess| ∈ {58, 57, 56}`), and (c) the three mutually disjoint guess-cardinality regime refutations (`|S_guess| = 58`, `57`, `56`).

### 2. Proposed Lemmas
Shared vocabulary hoisted in `-- [START_DEFINITIONS]`: `boolBin`, `obsMask`, `seed64`, `DecObsProps11`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`, `CircuitInverts`, and `InvWitness` (with `InvWitness.env`, `InvWitness.tr`, `InvWitness.digit`).

Five independent subgoals in `-- [START_SUBGOALS]`:
1. `decorationSeed_1_1_empirical_props : DecObsProps11 (decorationObs 1 1)` — concrete 64-seed reflection + 2-adic `k = 0` mask; zero circuits or mixed-radix reasoning.
2. `obs_only_regime_bounds` — basic output/capacity invariants and 3-gate obs-only barrier forcing `S_obs c ⊆ {0, 1, 2, 3, 4}` and `(S_guess c).card ∈ {58, 57, 56}`; zero mixed-gate or guess-wire analysis.
3. `regime_card58_impossible` — refutes `(S_guess c).card = 58` (exact bijection `rs.prod = 2 ^ 58`, `D = 58`).
4. `regime_card57_impossible` — refutes `(S_guess c).card = 57` (`rs.prod ≤ 2 ^ (57 + 1)`, two output shapes `(4, 3)` and `(5, 2)`).
5. `regime_card56_impossible` — refutes `(S_guess c).card = 56` (rigid `S_obs = {0..4}`, `G_mix = univ`, `|J| = 56`, three mixed outputs + `k = 2` all-ones forcing).

### 3. Integration Plan
In `-- [START_PROOF]`, unpack `DecorationSeedTheorem 1 1 3 (2 ^ 58)` via `circuitDecoder_bitVec_iff` and `concreteUFast_gf2Fast` to get `rs`, `c`, `rs.prod ≤ 2 ^ 58`, `c.size ≤ 3`, and `CircuitInverts (decorationObs 1 1) rs c`. Instantiate `hobs := decorationSeed_1_1_empirical_props`, invoke `obs_only_regime_bounds` to obtain `hinj`, `hnonconst`, `hcap`, `hobsSub`, and the 3-way split `h58 | h57 | h56`, and dispatch each branch to `regime_card58_impossible`, `regime_card57_impossible`, and `regime_card56_impossible`.

### 4. Divergence
No divergence from `scratch/blueprint.md`: all five `[LEMMA]` steps (`s2`–`s6`) are realized verbatim as independent subgoals, `[s1]` and `[s7]` are proved inline in `-- [START_PROOF]`, and all shared definitions from Section 3 of `scratch/blueprint.md` (plus the pure structure `InvWitness` and its three `abbrev` accessors `env`, `tr`, `digit` to prevent downstream definition collisions across `s3`–`s6`) are placed in `-- [START_DEFINITIONS]`. Note one minor proof-detail refinement caught during audit of `s4` (Subcase 4A-ii, `r_1 = r_0 ⊕ w_{m_1}` with `r_0 = o_{i_0} ⊕ w_{m_0}` and one `m` equal to `l_0 < 5`, the other `≥ 5`): on `seed64`, the two `v_hi` terms cancel leaving `o_{i_0} = o_{l_0}`, which is still refuted by `lin_indep` when `i_0 ≠ l_0` and by `w = 2^a` when `i_0 = l_0` (since `o_{l_0} = w_{l_0}`). Difficulty remains distributed across `s2`–`s6` (no single `[CRUX]` tag in the blueprint).


## Reviewer Audit Notes (Commit Gate — Approved)
All five subgoals were audited case-by-case against the 10 fields of `DecObsProps11` and verified mathematically sound and provable without extra properties. Three minor corner cases to keep in mind when formalizing `regime_card57_impossible`:
1. In Subcase 5A-ii (`l_0 ∈ S_mix`), when ruling out `r_q` without an extra wire outside `J`, the mixed case `r_q = w_{l_0} ⊕ o_i` (`= o_{l_0} ⊕ o_i`) is closed directly by `lin_indep` (`o_{l_0} ⊕ o_i ⊕ v_hi = 0`, `chi = true`, weight `≤ 3 ≤ 6`).
2. In Subcase 5B-1 (outputs `{1, 2}`, `r_0 = o_{i_0} ⊕ α_0`, `α_0 = w_a ⊕ o_{i_1}`), when `i_0 = i_1`, `r_0 = w_a`, so `Gate 2 = AND(r_0, ...)` is refuted at `2^b` rather than `pair_01_B1 i_0 i_1`.
3. In Subcase 5B-4 (`γ` outputs `k_0 ∈ S_guess`), define `H = {w : ∀ j ∈ J, w_{m_j} = 1}` constraining only the 56 direct-input bits `J` (not `k_0`), so `w* = allOnes ⊕ 2^a ⊕ 2^{k_0} ∈ H` holds cleanly in Case (2).
