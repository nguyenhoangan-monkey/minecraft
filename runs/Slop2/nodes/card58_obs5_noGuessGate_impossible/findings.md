# Findings: card58_obs5_noGuessGate_impossible

## Checkpoint (informal phase, interrupted by user before submission; no blueprint.md written yet)

Read: context.md, parent blueprint/findings (regime_card58_impossible), sibling findings, mixed_gate_semantics proof (gate-line plumbing template).

### Verified facts
- Parent's [s2] case analysis (blocks B1/B2/B3) re-derived by hand and found correct. All refutations use only: pair_pattern_lo/hi, test point w = 2^b, lin_indep (affine forms), triple_and_xor_not_zero, triple_and_sep6 + sep6 bit separation (sep6 t bit k = testBit k t for k >= 5), pair_not_imp_hi_b. low5 is not needed.
- Project lemmas exist (probe): gf2Dot_xor, gf2Dot_unit, inputWires_castAdd/natAdd, Program.trace_input/trace_congr/lines_eval/wireSupport_input, BitVec.getLsbD_ofFnLE/twoPow/ofNat/allOnes/xor, Finset.surj_on_of_inj_on_of_card_le.
- scratch/check_forms.py: enumerated every 3-gate circuit over 5 obs + 3 guess symbols with no guess-only gate (762,496 circuits, 770,280 mixed gates). Every mixed gate's function lies in F1 u F2 u F3 below: 0 uncovered. Mutation tests confirm the checker catches gaps (dropping the triple-AND shape leaves 90 uncovered, dropping z = O0 leaves 60, dropping F3 leaves 4200).

### Semantic forms (b >= 5; guess bit w_m means m >= 5, m != b; o_i = (obs w).getLsbD i)
- Shape5 (a guess-free wire with gate index <= 1): an affine form (e1&o_i)^(e2&o_p)^(e3&o_q)^c0 | o_i&o_j | o_i&(o_p^o_q) | o_i&o_p&o_q | (o_p&o_q)^o_i.
- F1: w_b = boolBin x Y w_m with Y in Shape5.
- F2: g = boolBin x1 Y1 w_m1, with Y1 in {o_i, O0} and O0 = boolBin xo o_p o_q, a single shared obs gate. z ranges over {o_l, w_m2, const, O0, g}, and w_b = boolBin x g z.
- F3: g0 = boolBin x0 o_i0 w_m0, and g1 = boolBin x1 u1 v1 with u1, v1 in {o, w, g0}. z ranges over {o, w, g0, g1}, and w_b = boolBin x g1 z.

### Planned decomposition (not yet submitted)
1. Setup: from the circuit facts, get S_mix = {b}, 5 <= b, and c.outputs b = gate r with r in G_mix. Every guess input j equals c.outputs m for some m >= 5 with m != b (map from S_guess is injective, cardinality 58).
2. Guess-free wire shape: a guess-free wire with gate index <= 1 has Shape5 for any environment x. This lemma uses no obs facts.
3. Structure: the mixed output gate r falls into F1' (boolBin of a guess-free wire of index <= 1 and a guess bit), F2 or F3. This lemma uses no obs facts.
4. Affine refutation (needs lin_indep): no form (<=3 obs terms) ^ c0 equals w_b ^ (<=3 guess terms). Proof: build the mask, apply lin_indep on seed64 (weight <= 5), conclude mask = 0, c0 = chi = 0, then test at w = 2^b.
5–7. Semantic refutations of F1, F2 and F3, each taking (4) as an `haff` hypothesis so the three can run in parallel.
8. Glue: choose G from hinv, then combine steps 1–7.
Next step was running scratch/check_refute.py, an abstract-oracle soundness check of steps 5–7. It is not yet written to disk or run.
