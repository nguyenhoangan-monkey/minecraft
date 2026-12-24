# Findings: synth_lo1

## Revision 1 (informal planner)

- [established] Target is true for all `A0, BLow, P2, δ` (no hypotheses): the statement body is
  literally a 7-step straight-line word program; Python (`scratch/check_lo1.py`) confirms the
  gadget chain equals the body on 200,000 random + 32 extreme inputs, and that the body equals
  `mix64 (x0 ^^^ v0World δ)` under the parent's sharing substitution (50,000 samples).
- [established] Constant chains: `kMix1 mod 2^6 = 1 − 2^3` (`hK3`, `shiftSum (1#6) 0 [] - shiftSum (1#6) 3 []`);
  `kMix2 mod 2^33 = 0x1133111eb = shiftSum (1#33) 9 [12,16,22,26,28,32] - shiftSum (1#33) 0 [2,4,20,24]` (`hK4`).
- [established] Cost: 6 (xorConst) + 36 (mulConst w=6) + 30 (adc 6) + 6 (xor) + 918 (mulConst w=33:
  310+410+198) + 165 (adc 33) + 64 (xor) = 1225 ≤ 1300.
- [established] `#check` (scratch/probe.lean): `BitVec.ofBool_false : ofBool false = 0`,
  `BitVec.setWidth_zero : setWidth m 0#n = 0#m`, `BitVec.add_zero`, `getLsbD_append`
  (right operand in low bits), `getLsbD_extractLsb'`, `getLsbD_ushiftRight : (x >>> i).getLsbD j = x.getLsbD (i + j)`,
  `getLsbD_of_ge`, `Synthesis.comp/mono/trans`.
- Plan: no new lemma; children are existing nodes `synth_xorConstWord`, `synth_xorWord` (proved),
  `synth_mulConst`, `synth_adc` (live, verbatim statements). Assembly as in parent `synth_lo3` s3.

## Formal prover (attempt 1)

- [established] Lean proof of `synth_lo1` compiles (VALID, no warnings beyond the subgoal `sorry`s)
  against the four gadget statements copied verbatim: `synth_xorConstWord`, `synth_xorWord`,
  `synth_adc` (all PROVED; proved nodes are not in the header, so they are re-declared) and
  `synth_mulConst` (IN_PROGRESS, dependency edge). No new lemma is introduced; the subgoal block
  only re-declares existing nodes, exactly as the blueprint planned.
- Divergence: none in mathematics. The blueprint's seven steps e1..e7 are realized as written,
  costs 6+36+30+6+918+165+64 = 1225 <= 1300. There is no `[CRUX]` in this node's blueprint; the
  arithmetic difficulty lives in the gadget nodes.
- [Lean note] `simp [hCT, BitVec.getLsbD_append]` does NOT fire on `(CT x).getLsbD j` when the
  word is declared at width `33` (or even `6 + 21 + 6`): simp normalizes the width and the
  append lemma no longer matches. Working pattern: declare the word at the syntactic append
  width (`BitVec (6 + 21 + 6)`, `BitVec (33 + 31)`), prove a bit-equation
  `(CT x).getLsbD j = if … then … else …` once with `rw [hCT, BitVec.getLsbD_append, …]`,
  then `split_ifs <;> simp_all`, and use `rw [hCTbit]` at call sites.
