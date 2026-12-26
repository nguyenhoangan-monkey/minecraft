# Findings: card57_allMix_out12_outJ_D58_xor_impossible

## Established Facts (informal, Revision 1)
1. **Gate 1's mixedness is not needed.** Of the 32 (AND/XOR × class × class) configurations for
   gate 1 over the wire classes `o_i`, `w_m` (`m ≥ 5`, `m ≠ a, b`), `U = digit α₀`, `o_{i₀} ⊕ U`,
   exactly 22 are refuted by one test word each (`pair_00_B1`, `pair_11_B1`, `pair_11_B0`,
   `pair_01_B0`, `2^a`), and the 10 survivors force
   `U = w_a ⊕ ζ ⊕ (ε ∧ o_{i₀})`, `ζ ∈ {0, o_i, w_m}`. The non-mixed survivors `AND(U,U)` and
   `XOR(w_m,U)` stay inside this family. Verified symbolically in `scratch/verify_xor.py` Part A.
2. **Every wire before gate 2 is in the 5-shape `WireForm`** (`o_i`, `w_m`, `w_a ⊕ (ε∧o_{i₀})`,
   `w_a ⊕ o_i ⊕ (ε∧o_{i₀})`, `w_a ⊕ w_m ⊕ (ε∧o_{i₀})`); `o_{i₀} ⊕ U` is the shape of `U` with `ε` flipped.
3. **Gate 2 AND** is refuted on `B1 ∪ {2^b}` for each shape (12 leaves, Part B).
   **Gate 2 XOR** reduces to `w_b = ⟨M, obs w⟩ ⊕ τ(w)` with `weight M ≤ 4`, `τ(seed64 r) = n ∧ [r ≥ 32]`,
   `τ(2^b) = 0`, which `lin_indep (M, false, !n)` plus evaluation at `2^b` refutes (Parts C, D).
4. Decomposition submitted: `xorD58_circuit_extract` (plumbing, no obs facts),
   `xorD58_gate1_solve`, `xorD58_wireForm_and_barrier`, `highBit_ne_gf2Linear` (generic
   mask-based lin_indep barrier, reusable by siblings), `xorD58_wireForm_pair_linRep`
   (bookkeeping, no obs facts), plus Boolean glue. Source: parent blueprint
   `nodes/card57_allMix_impossible/scratch/blueprint.md` step s7, re-derived and simplified.

## Formal proof (prover, direct)
Proved directly in `proof_scaffold.lean` (subgoal block empty), verified VALID with standard axioms.

**Divergence.** The blueprint's five children (s1–s5) were not spawned; every step is proved inline.
- s1 (circuit extraction) is the copied plumbing `hcls1`/`hclsP`/`hcls2` from the proved AND sibling.
- s2 (gate-1 solve) is `hsolve`. Unlike the blueprint it *uses* gate 1's mixedness (`hclsP`: the
  obs-using argument is `o_i` or gate 0), which cuts the case split to 16 cases. Result:
  `∃ H, (U = H ∨ o_{i₀} ⊕ U = H) ∧ H ∈ {w_a, w_a ⊕ o_i, w_a ⊕ w_m (m ≥ 5, m ≠ b)}`.
- s3/s4/s5 merged into one invariant "Good f" := `g0D58_GoodLin obs b 2 f` ∧ a kill word
  (`w_b = 1`, `f = 0`). `hGoodWire`: every gate-2 argument is Good. AND at gate 2 dies on the
  kill word; XOR is `GoodLin 4` by `hGL_xor`, refuted by `hLIN` (lin_indep + `2^b`), copied from
  the proved sibling `card57_allMix_gate0Out_D58_impossible`.
No `[CRUX]` was tagged; the lin_indep barrier (`hLIN`) is the substantive step and is inline.
