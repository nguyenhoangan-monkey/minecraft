# Findings: obsGate_after_w4_not_high

## Revision 1 (informal planning)
1. The target does not assume `gate r` uses an obs input. So line `r` can be a `const` line, or
   read only gates (`w_4` / `const` atoms). Both cases are refuted by one invariance trick: at
   `w = 0#64` and at `w = twoPow 64 k`, bit 4 is 0 in both (`k ≥ 5`), so every `w_4`/constant atom
   takes the same value at both points. But `w_k` is 0, resp. 1.
2. xor gates over atoms are obs-affine forms of length ≤ 2 (`w_4 = o_4 ⊕ 1` by `low_eq4`), killed
   by E1 (`obs_affine_ne_bit`, statement shared verbatim with the sibling blueprint
   `obsGate_cone_output_four`, step s3). and gates with an obs atom are killed by the proved
   `card57_obs_and_highBit`.
3. Exhaustive check on the real `obsTable` (`scratch/test_cases.py`): of the 8980 atom-gate forms
   (67 atoms, `xor`/`and` pairs, consts), none equals the `HI` column of `w_k` for `k ≥ 5`.
4. `card57_gf2_gate_cases` is unsuitable here: its `v, v'` lose the link to
   `(c.program.lines r).wires a`, which is what `hargs` talks about. The plan works with
   `c.program.lines r` directly. Trace/support of a gate come from
   `show … eval …; rw [← Program.lines_eval]; rfl`. A `const`-op line is evaluated with the helper
   `∀ op args, op = const b → gf2Interp op args = b` (`rintro _ _ rfl; rfl`), avoiding a
   dependent rewrite.
5. Children: s1 `obs_affine_ne_bit` (shared with sibling), s2 `card57_obs_and_highBit` (proved,
   DAG edge), s3 `gf2Gate_atoms_ne_highBit` (circuit-free table, takes E1/AND/low_eq4 as
   hypotheses), and s4 `w4ConstGate_arg_atoms` (circuit plumbing, no semantics). The glue is
   `choose` + one application.
