# Findings: obsOnly_gate_bounds

## Revision 1 (informal planning)
1. The parent's `[s5]` argument re-cut per gate: an obs-only gate `r` with at most one earlier
   `G_const ∪ G_obs` gate (`((G_const c ∪ G_obs c).filter (· < r)).card ≤ 1`) computes one of a
   finite list of shapes; under `DecObsProps` none equals `w_k` (`k ≥ 5`), and the only shape equal
   to `w_4` reads a `const` gate (`o_4 ⊕ 1`). Verified on the real `obsTable` columns (532,610
   const-free cones, 260 const cones, 0 unexpected hits) and structurally on all ≤3-gate programs
   over abstract inputs (1,042,816 gate checks, 0 violations): `scratch/check_plan.py`.
2. Semantics only needs the valuation `V v w := trace (inputWires rs (obs w) (g_w)) v` along chosen
   inverting guesses; `trace_congr` is needed only for nonconstancy and the capacity bound.
3. Useful generic Cslib fact (statement elaborates; could be shared by the `mixed_regime_*` nodes):
   `program_trace_gate_lines` — `p.trace I x (.gate r) = I (p.lines r).op (fun a => p.trace I x ((p.lines r).wires a))`,
   the matching `wireSupport` biUnion identity, and `(p.lines r).wires a = .gate j → j < r`.
   Exact statement in `scratch/blueprint.md` step s1.
4. In the run scaffold `gf2InnerProduct` is redefined locally, so `gf2Dot_xor/unit/zero` must be
   reproved there (template: `Minecraft/Computability/CircuitIR.lean` lines 38-66).
5. Final arithmetic: exactly 8 numeric configurations survive the classification facts, all inside
   the target disjunction (table in blueprint §4.4).

## Formal pass 1 (prover): decomposition along the plan of record
1. **Mathematical Strategy.** Wire classification by syntactic support plus the counting identity
   |S_obs|+|S_guess|+|S_mix| = 64; semantics isolated in one-gate eliminations (blueprint s3/s4/s7).
2. **Proposed Lemmas** (statements verbatim from blueprint): `circuitInverts_basic` (s2),
   `obsInput_output_lt_four` (s3), `obsGate_cone_output_four` (s4), `output_class_card_bounds` (s6),
   `obsGates_three_high_card_le_one` (s7).
3. **Integration Plan.** The blueprint's [ELEM] s8 (regime split) is fully proved in
   `-- [START_PROOF]` (compiles): Case A (3 <= n_c+n_o) via s7 + omega contradiction; Case B via
   (C1) = s4 with hsmall from `filter (< r) ⊆ erase r` and `card_union_le` (no disjointness of
   G_const/G_obs needed), then B1 (T nonempty -> regime 1a) / B2 (T empty -> 1b or 2) with
   `Finset.eq_of_subset_of_card_le` and `decide` for the card of {0..4}/{0..3}.
4. **Divergence.** s1 (`program_trace_gate_lines`) and s5 (`obsGate_after_w4_not_high`) are NOT
   declared here: the glue never uses them (chain rule); they are needed only by s4/s7, whose
   planners should declare them with the blueprint statements (DAG edges). E1-E3 likewise belong to
   s4/s5. There is no [CRUX]; the DecObsProps content lives in s3 and s4 (and s5 under s7).
   Early-decompose case: every child is a [LEMMA] the plan of record names as a separate result;
   each is much smaller than the target (blueprint §4.6): s2/s6 have no DecObsProps, s3 is one
   lin_indep instance per case, s4 is one gate, s7 is the only multi-gate bookkeeping.
