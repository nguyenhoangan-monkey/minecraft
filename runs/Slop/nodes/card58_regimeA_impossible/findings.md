# Findings: card58_regimeA_impossible

## Revision 1 (informal planning)

1. **Output 4 needs no linear-relation child.** In regime A, output 4 ∈ S_obs is not an obs input wire by the
   proved `obsInput_output_lt_four` (4 < 4 fails), so it is the unique G_obs gate `r_obs`, with value `w_4`.
2. **Shape of the unique mixed gate.** Gates feeding `r_mix` are earlier, hence neither mixed (|G_mix| = 1)
   nor guess-only (G_guess = ∅), hence not guess-using. So `r_mix = op(u_j, Y)` with `u_j` a guess input and
   `Y` an obs input `o_i` or `gate r_obs`.
3. **Coverage.** With G_guess = ∅, injective outputs and |S_guess| = D, every guess input `u_j` is the output
   wire of some m ∈ S_guess, so its value is `w_m`, with m ≥ 5 and m ≠ b (b = the unique mixed output, b ≥ 5).
4. **Closing identities** (checked on the real table, `scratch/check_regimeA.py`): `w_b = w_m && Y` and
   `w_b = w_m ^^ w_4` die at `twoPow 64 b`; `w_b = w_m ^^ o_i` dies on B0[:16] via `not_zero_B0_16 i`.
5. Plan of record `scratch/blueprint.md`: children s1 `circuitInverts_trace_values`, s2
   `guessOnly_outputs_cover_inputs`, s3 `card57_gf2_gate_cases` (existing node, DAG edge), s4
   `mixed_gate_wire_split`, s5 `card58A_close`; assembly s6 ELEM. Hypotheses `hGobs`, `hGmix`, `hSmix`,
   `hGguess`, `hguessD`, `hobsSet`, `hinj`, `hinv` are all used; nothing about `c.size`/`G_const` is needed.
   s1, s2, s4 are generic and reusable by the sibling card58_* nodes.

## Formal attempt 1: proved directly (empty subgoal block)

**Divergence.** None of the blueprint's children was spawned; every step is an inline `have` in
`proof_scaffold.lean`. There is no `[CRUX]` in the blueprint; the closing identities (s5) are Step 8 of
the proof, the gate decomposition (s3) is Steps 6 and 10, and coverage (s2) is Step 5.
- s3 (`card57_gf2_gate_cases`) is not needed as a dependency: `Program.lines_eval` is *definitionally*
  `trace (gate r) = interp (lines r).op (trace ∘ (lines r).wires)` for any interpretation, so both the value
  (gf2Interp) and the support (supportInterpretation = `univ.biUnion`) decompositions are one-line
  `(c.program.lines_eval _ _ r).symm`. Ordering of the wires ("a gate read by line r is earlier than r") is a
  short induction on the program with `Fin.lastCases`, `lines_gate_last`/`lines_gate_castSucc`. Tip for the
  card57 node: `rw [Line.mapWires_wires]` fails because the argument's type is
  `Fin (Arity (mapWires ..).op)`; use `change Wire.Renaming.castSucc.apply (line.wires k) = _ at hk`.
- Output 4 is excluded from being an obs input directly with `hobs.ne_w4_B0` (o_i ≠ w_4 somewhere on B0)
  instead of `obsInput_output_lt_four`, which is not in the scaffold's scope.
- s2 coverage via `Finset.eq_of_subset_of_card_le` on `S_guess.image c.outputs ⊆ univ.image (input ∘ natAdd 64)`.
- s4 is replaced by a per-wire classification (guess input with value w_m, m ≥ 5, m ≠ b; or no guess index
  and, if obs is used, value o_i or w_4), then a four-way case split.
