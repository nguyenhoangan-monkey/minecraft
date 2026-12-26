# Findings: regime_card57_impossible

## Established Facts (Revision 1)
1. **Exact topological partition of `regime_card57_impossible`**:
   - From `|S_obs| + |S_guess| + |S_mix| = 64`, `|S_guess| = 57`, `S_obs ⊆ {0, 1, 2, 3, 4}` (`|S_obs| ≤ 5`), and `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3`, the regime splits exhaustively into six pairwise-disjoint rigid topologies:
     1. `|S_obs| = 4, |S_mix| = 3` (`c.size = 3, G_mix = univ, |J| = 57`).
     2. `S_obs = {0..4}, |S_mix| = 2, G_const = G_obs = G_guess = ∅` (`c.size ∈ {2, 3}, |J| = 57`, output pairs `(0,1), (0,2), (1,2)`).
     3. `S_obs = {0..4}, |S_mix| = 2, |G_obs| = 1` (`c.size = 3, |G_mix| = 2, |J| = 57`).
     4. `S_obs = {0..4}, |S_mix| = 2, |G_const| = 1` (`c.size = 3, |G_mix| = 2, |J| = 57`).
     5. `S_obs = {0..4}, |S_mix| = 2, |G_guess| = 1` with `γ` NOT an output (`c.size = 3, |G_mix| = 2, |J| = 57`).
     6. `S_obs = {0..4}, |S_mix| = 2, |G_guess| = 1` with `γ` outputting `k₀ ∈ S_guess` (`c.size = 3, |G_mix| = 2, |J| = 56`, uses `k = 2` forcing).
2. **Generalized mixed-radix forcing (`digitBits_allOnes_forcing_k`)**:
   - Verified exhaustively in `scratch/verify_card57.py` for `k ∈ {0, 1, 2}` on 12 concrete non-power-of-two lists including lists containing `1`.
   - Proving `digitBits_allOnes_forcing_k` once as an independent `[LEMMA]` child and passing its specialized consequences `hforce1` (`M = 57, k = 1`) and `hforce2` (`M = 56, k = 2`) into the six topology children eliminates ~550 lines of duplicated mixed-radix formalization while keeping all 7 children 100% mutually independent and parallel.
3. **Verified empirical barriers & corner cases** (tested in `scratch/verify_card57.py` against exact `Xoroshiro128++` `decorationObs 1 1` from `Minecraft/Reference.lean`):
   - All `B0` non-vanishing checks (`o_i`, `o_i ⊕ o_j`, `o_i ∧ o_j`, `(o_i ∧ o_j) ⊕ o_l` for `¬(i=j=l)`) pass with 0/262,080 failures.
   - All `B1` `AND`-factor checks (`o_i`, `!o_i`, `o_i ⊕ o_j`, `!(o_i ⊕ o_j)` for `i ≠ j`, `o_i ∧ o_j`, `!(o_i ∧ o_j)`) pass with 0 failures.
   - All 3 reviewer-flagged corner cases plus 5 additional edge cases (`D = 57`, `i₀ = l₀`, `r_l ∈ {0,1,2}` reading `o_i`, `p = q` in `w_a ⊕ o_p ⊕ o_q`, `κ = true` in `AND(κ, v)`, `w = 2^a ⊕ 2^b`, `H` constraining only `(S_guess c).erase k₀`, arbitrary index for `r_o/κ/γ`) are closed explicitly in `scratch/blueprint.md`.
4. **Source attribution**: Proof structure adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md`.


## Formal Decomposition Record (Prover)

### 1. Mathematical Strategy
We faithfully realize the Plan of Record in `scratch/blueprint.md`:
- Isolate the pure mixed-radix arithmetic forcing theorem `digitBits_allOnes_forcing_k` (`s1`) so its specialized corollaries `hforce1` (`M = 57, k = 1`) and `hforce2` (`M = 56, k = 2`) are derived once inline (`s2`) and supplied as hypotheses to the six topology refutations.
- Prove the output-class partition (`|S_obs| + |S_guess| + |S_mix| = 64`), gate-class partition (`|G_const| + |G_obs| + |G_guess| + |G_mix| = c.size`), and mixed-output bound (`|S_mix| ≤ |G_mix|`) inline in `-- [START_PROOF]`, splitting `regime_card57_impossible` exhaustively into six pairwise-disjoint rigid 3-gate topologies (`s3`–`s8`).

### 2. Proposed Lemmas (7 independent parallel subgoals)
1. `digitBits_allOnes_forcing_k` (`s1`): pure mixed-radix all-ones support forcing for general `(M, k)`.
2. `card57_obs4_mix3_impossible` (`s3`): `|S_obs| = 4, |S_mix| = 3` (forces `c.size = 3, G_mix = univ, |J| = 57`).
3. `card57_allMix_impossible` (`s4`): `S_obs = {0..4}, |S_mix| = 2, G_const = G_obs = G_guess = ∅`.
4. `card57_oneObs_impossible` (`s5`): `S_obs = {0..4}, |S_mix| = 2, |G_obs| = 1`.
5. `card57_oneConst_impossible` (`s6`): `S_obs = {0..4}, |S_mix| = 2, |G_const| = 1`.
6. `card57_oneGuess_nonOutput_impossible` (`s7`): `S_obs = {0..4}, |S_mix| = 2, |G_guess| = 1` with `γ` non-output.
7. `card57_oneGuess_output_impossible` (`s8`): `S_obs = {0..4}, |S_mix| = 2, |G_guess| = 1` with `γ` outputting some `k₀ ∈ S_guess` (using `hforce2`).

### 3. Integration Plan
`-- [START_DEFINITIONS]` remains empty. `-- [START_SUBGOALS]` declares the 7 lemmas above. `-- [START_PROOF]` specializes `digitBits_allOnes_forcing_k` to `hforce1` and `hforce2`, establishes the cardinality bounds inline, and dispatches every branch of the exhaustive 6-way partition to `s3`–`s8`.

### 4. Divergence & 4-Point Self-Audit
- **Divergence**: None. All `[ELEM]` steps (`s2`, `s9`) are proved inline in `-- [START_PROOF]`, and all 7 `[LEMMA]` steps (`s1`, `s3`–`s8`) are emitted verbatim as subgoals in `-- [START_SUBGOALS]`. Difficulty is genuinely distributed across the 7 independent children (no single `[CRUX]` tag in the blueprint; mixed-radix forcing lives in `s1` and the six rigid 3-gate circuit refutations live in `s3`–`s8`).
- **4-Point Audit**:
  1. *Boundary & Counterexample*: Checked `rs = []`, `0 ∈ rs`, `1 ∈ rs`, `k = 0`, `M = 0` for `s1`; checked `D = 57`, `i₀ = l₀`, `r_l` feeding `r_p`/`r_q`, `p = q`, `κ = true`, `2^a ⊕ 2^b`, and arbitrary non-mixed gate indices across `s3`–`s8`.
  2. *Hypothesis Completeness*: Every required assumption (`DecObsProps11`, `c.size ≤ 3`, `CircuitInverts`, `Function.Injective c.outputs`, `hnonconst` where needed, exact `S_obs`/`S_guess`/`S_mix`/`G_*` cardinalities, and `hforce1`/`hforce2`) is explicit in each signature.
  3. *Anti-Tautology & Genuine Progress*: All 7 children are strictly easier than the parent (`s1` removes circuits/observations entirely; each of `s3`–`s8` fixes a rigid 3-gate topology and receives forcing as a hypothesis), and all 7 are used directly in `-- [START_PROOF]`.
  4. *Strict Typing*: Zero `Nat` subtraction or division appears in any subgoal statement or in `-- [START_PROOF]`.
