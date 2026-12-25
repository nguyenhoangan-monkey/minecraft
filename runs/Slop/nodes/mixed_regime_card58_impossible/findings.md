# Findings: mixed_regime_card58_impossible

## Revision 1 (informal planning)

1. **Unused hypotheses.** The target is provable without `hrs : rs.prod = 2^58` and without
   `hbij : Function.Bijective (digitBits rs)`. Only `hw` (to get `(S_guess c).card = digitWidth rs`),
   injectivity of outputs, nonconstancy, `c.size ≤ 3` and `DecObsProps` are needed. In the
   one-guess-gate case (parent blueprint "B2") the parent's bijectivity argument is replaced by direct
   evaluations at `BitVec.twoPow 64 k₀`.
2. **Guess-input coverage.** If outputs are injective, every `k ∈ T` is a guess input wire, and
   `T.card = D` (resp. `T.card + 1 = D`), then every guess input (resp. every guess input but one) is
   `c.outputs k` for some `k ∈ T`. Consequently, when `G_guess = ∅`, each guess input has value `w_m`
   (on the inversion witness) for some `m ∈ S_guess`.
3. **Forbidden relations for any `obs` with `DecObsProps`** (symbolically and on the real table, see
   `scratch/check_relations.py`):
   - `o_i = w_a ^^ w_m` (`a ≠ m`, any positions) is impossible (lin_indep, weight ≤ 4).
   - `o_i ^^ o_j = w_a ^^ w_m` (`a ≠ m`, `a, m ≥ 4`) is impossible (lin_indep when `i ≠ j`; `twoPow 64 a`
     when `i = j`). It is FALSE without `a, m ≥ 4` (e.g. `o_0 ^^ o_1 = w_0 ^^ w_1` by `low_lt4`).
   - `o_i && o_j = w_a ^^ w_m` (`a ≠ m`, `a, m ≥ 4`) is impossible (`pair_and_not_zero_B0` /
     `not_one_B0_hi16`).
   - `o_i = w_4` is impossible (lin_indep with `c1 = true`).
4. **Seed decomposition.** For `k < 64`, `(seed64 r).getLsbD k = gf2InnerProduct (M k) (obs (seed64 r))
   ^^ C k ^^ (H k && decide (32 ≤ r))` with `M k = twoPow 64 k` if `k < 5` else `0`, `C k = decide (k = 4)`,
   `H k = decide (5 ≤ k)`; verified on the real table for all 64×64 `(r, k)`.
5. **Case tree** (complete): regime A; regime B split into (i) one guess-only gate, (ii) no guess-only gate
   and first mixed gate is an output, (iii) no guess-only gate, first mixed gate hidden — then
   `|G_mix| = 3`, `|S_mix| = 2`, gate 1 is an output, and gates 0, 1 alone give the contradiction.
6. Plan of record: `scratch/blueprint.md` (children s1–s9, combination s10 ELEM). Generic children s1
   (`gf2_program_lines_spec`), s2 (`wire_class_facts`), s3 (`guess_inputs_cover`) are reusable by the
   siblings `obsOnly_gate_bounds` and `mixed_regime_card57_impossible`.

## Revision 1 (formal: decomposition submitted)

**Mathematical Strategy.** Blueprint rev 1 as written: the target is a case tree over 3-gate GF(2)
circuits (regime A; regime B with one guess-only gate; regime B with no guess-only gate and first mixed
gate an output; regime B with first mixed gate hidden, which forces three mixed gates and gate 1 an
output). The case selection (blueprint s10, ELEM) is proved in full in `-- [START_PROOF]` with omega on
the counting facts; each configuration is a separate child.

**Proposed Lemmas (declared in `-- [START_SUBGOALS]`, statements copied verbatim from blueprint §3):**
`wire_class_facts` (s2), `card58_regimeA_impossible` (s6), `card58_firstMixedOutput_impossible` (s7),
`card58_oneGuessGate_impossible` (s8), `card58_secondGateOutput_impossible` (s9).

**Integration Plan.** s2 gives the gate-count identity, the output-count identity (with `hnonconst`) and
the injection count `|S_mix| + |R| ≤ |G_mix|` for hidden mixed gates `R`. Regime A -> s6. Regime B:
`|G_guess| ≠ 0` forces counts (1 guess, 2 mixed, `S_obs = {0,1,2,3}`, both mixed gates outputs via
`R = {r}`) -> s8; `|G_guess| = 0`, `r₀ = min' G_mix`: output -> s7; hidden -> `R = {r₀}` forces
`|G_mix| = 3 = c.size`, `G_mix = univ`, `r₀.val = 0`, and `R = {r₀, ⟨1⟩}` shows gate 1 is an output -> s9.
The glue compiles (verifier VALID, only the five subgoal sorries).

**Divergence.**
- s1 (`gf2_program_lines_spec`), s3 (`guess_inputs_cover`), s4 (`obs_linear_relations`),
  s5 (`obs_and_relation`) are NOT declared here: the glue never uses them, only s6-s9 do (protocol
  "a chain is one child"). The s6-s9 provers should declare them in their own subgoal blocks with the
  statements copied verbatim from this node's `scratch/blueprint.md` §3, so the DAG shares one node each.
- No `[CRUX]` tag exists in the blueprint (difficulty distributed). The hard content lives in
  s6-s9 (one configuration each, all counts fixed as hypotheses) and, below them, s4/s5. s10 is fully
  discharged in the proof block.
- Early decomposition (gate condition 1 waived per the "self-contained lemma visible in the informal
  proof" clause): the blueprint names each configuration as a separate result before any compile.
  Obstacle in one sentence: the target is the disjunction of four unrelated circuit configurations, each
  needing its own local gate analysis plus DecObsProps-based forbidden relations.
- Why each child is massively easier: s2 is obs-free bookkeeping over two Boolean predicates; each of
  s6-s9 fixes one configuration (counts, `S_obs`, which gate is an output) as hypotheses and only has to
  inspect at most two gates, whereas the target must first discover its configuration.

**Caveat for children.** The proof-graph scaffold does not import `Minecraft.Computability.CircuitIR`,
so `gf2Dot_xor`/`gf2Dot_unit`/`gf2Dot_zero` (cited in blueprint s4) are unavailable and must be re-proved
for the local `gf2InnerProduct` (same caveat as recorded by `mixed_regime_card57_impossible`).
