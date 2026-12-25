# Findings: mixed_gate_semantics

## Revision 1 (informal plan)

- **Reduction.** The target splits into one syntactic child, `mgs_gate_binary_decomp`. Its claim:
  a gate `r` with `wireUsesObs c (gate r)` equals `boolBin isXor v v'`, where `v, v'` are inputs
  or gates with index `< r`, and `wireUsesObs v ∨ wireUsesObs v'`. The rest is a case split on
  the wire shape: an obs input, a digit input, or an earlier gate. The earlier-gate case reads
  its value from `hout q` and `hG`.
- **Checked by `#check` probe (rfl, all compile).**
  - `c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)`.
  - `c.program.trace gf2Interp x (Wire.gate r) = c.program.eval gf2Interp x r`.
  - `(RawBits.toBits (o : u64)).getLsbD i = o.getLsbD i`.
  - `gf2Interp` gives `const b ↦ b`, `xor ↦ x0 ^^ x1` and `and ↦ x0 && x1`, which matches
    `boolBin true/false` by `rfl`.
- **Cslib names confirmed.**
  - `Program.lines`, `Program.lines_eval`, `Program.lines_gate_last` and
    `Program.lines_gate_castSucc`.
  - `Wire.Renaming.castSucc_apply`, `Program.wireSupport_input` and `Program.trace_input`.
  - `Cslib.Circuits.supportInterpretation`, which lives in namespace `Cslib.Circuits`, not
    `Program`.
- **Templates.** The compiled sources are in `Minecraft/Decoration/Example_1_0.lean`:
  `program_wire_gate_lt` (2285), `program_trace_gate` (2323), `program_wireSupport_gate` (2329),
  `gf2_gate_cases` (2335) and `wireUsesObs_union_iff` (1934). The scaffold forbids `open`, so
  every Cslib name must be written fully qualified.
- **Edge cases.** `const` gates are excluded by `hr`. `r = 0` and `D = 0` need no special
  handling. `v = v'` is allowed.

## Formal proof (proved directly, subgoal block empty)

- **Divergence.** The blueprint's single child `mgs_gate_binary_decomp` (s1, the `[CRUX]`) was
  not delegated: it is discharged inline in `-- [START_PROOF]` by local `have`s `wire_lt`
  (topological order, induction on the program), `hs`/`hv` (support/value via `lines_eval`),
  `hobs2` (obs use passes to an argument) and the `cases op` split. s2 is the local `classify`,
  s3 the final `refine`s. Compiled first try, standard axioms only.
- Fully qualified names that work without `open`: `(Cslib.Circuits.Wire.Renaming.castSucc).apply`,
  `Cslib.Circuits.Wire.Renaming.castSucc_apply`, `Cslib.Circuits.Wire.castSucc`,
  `Cslib.Circuits.Program.lines_gate_last/lines_gate_castSucc/lines_eval/trace_input/wireSupport_input`.
  `ws 0`, `ws 1` elaborate fine for `ws : Fin (gf2Sig.arity .xor) → Wire`.
