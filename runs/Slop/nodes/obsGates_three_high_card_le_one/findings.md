# Findings: obsGates_three_high_card_le_one

## Revision 1 (informal planning)
1. `h3` is not needed. If two distinct high obs-only outputs sit on gates `r₁ < r₂`, s4
   (`obsGate_cone_output_four`) applies to `r₁` automatically, because `r₁.val ≤ 1`. It gives
   `k₁ = 4` and a constant gate `κ < r₁`. Then `κ.val < r₁.val < r₂.val < c.size ≤ 3` forces
   `κ = 0, r₁ = 1, r₂ = 2`, and `omega` gives a contradiction when `c.size ≤ 2`.
2. Gate 0 with empty support is always a literal `const` line: an `xor`/`and` line at gate 0 reads
   either an input (nonempty support) or an earlier gate (there is none). This supplies the
   `∃ b, op = const b` branch of s5's `hargs`.
3. Exact search on the real observation (`scratch/check_s7.py`). Among all const/obs-only programs
   with ≤ 3 gates on the 64 seeds, the only gate hitting a high-bit column at gate ≤ 1 is
   gate 1 = `o_4 ⊕ const 1 = w_4`, with gate 0 = `const 1`. Given that, no gate-2 form equals
   `HI` (the column of `w_k` for every `k ≥ 5`). So the target holds for `decorationObs 1 0`.
4. Children: s1 `program_trace_gate_lines` and s5 `obsGate_after_w4_not_high` (both copied
   verbatim from the parent blueprint), plus the existing sibling `obsGate_cone_output_four`
   (a DAG edge). The glue is `[ELEM]`.

## Formal pass 1 (prover)
**Mathematical Strategy.** Blueprint s6-s8 as written: an ordering argument on the gate indices
`ra < rb` of two distinct high obs-only outputs. s4 at the lower gate gives bit 4 and a constant
gate `κ < ra`. `κ < ra < rb < c.size ≤ 3` pins `κ = 0, ra = 1, rb = 2`. Gate 0 is a literal
`const` line. s5 then rules out the upper gate. `h3` is unused.

**Proposed Lemmas (subgoal block).**
- `obsGate_cone_output_four`: existing sibling node, statement copied verbatim (a DAG edge).
- `obsGate_after_w4_not_high`: blueprint s5, statement verbatim. It covers one obs-only gate whose
  gate arguments are the bit-4 output gate or `const` lines. That is a 3x3 atom table killed by
  `lin_indep` / `not_one_B1_16` / a `twoPow k` witness.

**Integration Plan.** Everything else is proved in `-- [START_PROOF]`, and the glue verifies
(`lean_verifier_tool_bin` VALID, sorryAx only from the two subgoals):
- s6 (a high obs-only output is `gate r` with `r ∈ G_obs`): a direct case split using `hlow`.
- s7 `key`: index pinning plus the const-line argument (f) and the `hargs` construction (g).
- s8: `Finset.card_le_one`, with `hinj` and `lt_trichotomy`.

**Divergence.**
1. Blueprint child s1 `program_trace_gate_lines` is **not** a child. The two parts the glue needs
   are proved inline: (ii) support of a gate = biUnion of its arguments' supports (`show eval ..;
   rw [← Program.lines_eval]; rfl`), and (iii) a line reads only earlier gates (induction on
   `Program`, using `lines_gate_last` / `lines_gate_castSucc`, then `change` through `mapWires`,
   then `Fin.castSucc_lt_last` / `castSucc_lt_castSucc_iff`). Part (i), the trace equation, is not
   needed by this glue, so it is not stated. s5's prover may need it and can re-derive it the same
   way: `show`, then `rw [← Program.lines_eval]`.
2. The proved lemmas `circuitInverts_basic` / `output_class_card_bounds` are not in scope in this
   scaffold ("Unknown identifier"). So s6 is proved directly as in the blueprint text.
3. Crux: the blueprint marks no `[CRUX]`. The `DecObsProps` content lives in the two one-gate
   lemmas: s4 (the sibling node) and s5 (the child `obsGate_after_w4_not_high`). Both have the
   blueprint's full proof sketches. The multi-gate bookkeeping, which is this node's own content,
   is fully discharged in the proof block.

**Decompose gate.** Early decomposition, per the protocol's exception: the plan of record names s4
and s5 as self-contained one-gate lemmas, and s4 already exists as a node. Each child sees one gate
and needs no ordering or multi-gate reasoning, so each is much easier than this target, which needs
both of them plus the ordering argument. The block holds 2 lemmas, and the glue cites both.
