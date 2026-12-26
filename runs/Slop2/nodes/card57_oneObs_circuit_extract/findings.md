# Findings: card57_oneObs_circuit_extract

## Established Facts (informal, Revision 1)
1. The target is true as stated and needs no `[LEMMA]` children: it is pure support/topology
   bookkeeping, planned as inline `[ELEM]` steps (s1–s9 of `scratch/blueprint.md`).
2. Exhaustive enumeration (`scratch/enum_skeletons.py`) of all <=3-gate programs over abstract
   inputs {O1,O2,G1,G2} with |G_obs| = 1 and |G_mix| >= 2: 19 072 programs, 0 violations of
   (size 3, G_const = G_guess = {}, r_o reads two obs inputs, r0 = min G_mix reads (guess input,
   obs input or r_o), r1 reads only inputs / r_o / r0). All three positions of r_o occur, so no
   step may assume r_o.val = 0.
3. `hnonconst` is not needed; `p = q` and `f = g` are allowed by the conclusion.
4. Compiled Lean template for every idiom: the `[START_PROOF]` block of
   `nodes/card57_oneConst_impossible/proof_scaffold.lean` (tr_out/tr_obs/tr_guess, gate_lt,
   gate_cases, hmixsub, hgateCard, honto, hSin/hJin/hJcard, cls0 table, main r0 r1 with
   lt_or_gt_of_ne + Finset.pair_comm). The `gate_cases` there (hypothesis `wireUsesObs`) suffices
   for all three gates r_o, r0, r1 here.

## Formal proof (prover, attempt 1)
5. PROVED directly (empty subgoal block), first compile VALID, axioms propext/Classical.choice/Quot.sound.
   Follows blueprint s1-s9 with no divergence. Notable shape: the obs-only gate `r_o` is handled by
   `gate_class : k ∈ G_mix ∨ (k = r_o ∧ obs-only)` plus a classifier `cls_o` showing both wires of
   `r_o` are obs inputs (a guess input or mixed earlier gate would put a guess index into
   supp(r_o)); `r0`'s 3x3 table and `r1`'s classifier `cls1` produce the goal's disjunctions directly.
   The ordered pair `r0 < r1` is obtained as an existential (no restated `main` goal needed).
