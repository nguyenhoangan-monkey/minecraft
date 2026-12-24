# Findings: synth_adc

## Revision 1 (informal planner)

- [established] Target is the textbook ripple-carry adder bound, true. Core supplies the carry
  semantics: `BitVec.carry_zero`, `BitVec.carry_succ` (carry (i+1) = atLeastTwo a_i b_i carry_i),
  `BitVec.getLsbD_add_add_bool` (bit i of `x + y + setWidth w (ofBool c)` = `a_i ^^ (b_i ^^ carry i)`
  for i < w). All confirmed by `#check` (scratch/probe.lean). The target's
  `(BitVec.ofBool c).setWidth w` elaborates to exactly the lemma's form.
- [established] 5-gate full adder: g1 = b^c, sum = a^g1, u = b&c, v = a&g1, maj = u^v;
  `atLeastTwo a b c = (b && c) ^^ (a && (b ^^ c))` checked on all 8 inputs.
- [established] Python simulation (scratch/test_cases.py), w = 0..5, both carry-ins, 2730 cases:
  invariant and gate count 5w hold.
- Plan: children `synth_fullAdder` (gate-level, 5 gates) and `synth_adc_prefix` (induction on
  k ≤ w, taking the full adder as hypothesis `hFA`, so independent of `synth_fullAdder`);
  parent combines at k = w and drops the carry via `Synthesis.mono`.

## Formal prover

- [established] `synth_adc` proved directly (VALID, standard axioms only), no subgoals.
- Divergence: blueprint steps s2 (`synth_fullAdder`) and s3 (`synth_adc_prefix`) were not
  dispatched as children; they are proved inline as `have hFA` (5 explicit gates, majority by
  8-case `cases`) and `have hpre` (induction on k ≤ w using carry_zero / carry_succ /
  getLsbD_add_add_bool). There was no crux; the whole argument lives in `-- [START_PROOF]`.
- Reusable pattern: single-gate helpers `hxor`/`hand` (`Synthesis.binary` + `simp [gf2Interp]`),
  and set-membership by explicit `Or.inl/Or.inr` terms works for `{a, b, c}` and unions.
