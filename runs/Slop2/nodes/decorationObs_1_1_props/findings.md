# Findings: decorationObs_1_1_props

## Revision 1 (informal planner)

- All 8 fields of `DecObsProps11 (decorationObs 1 1)` hold. I checked them by brute force against a
  Python port of `Minecraft/Reference.lean` (`scratch/verify_props11.py`, 0 failures).
- `obsTable11` (64 values) and `sep6Obs11` (6 values) are recorded verbatim in
  `scratch/blueprint.md` §3. They agree with the parent's `findings.md`.
- The `(1,1)` observation matrix on `seed64` is invertible over GF(2). Its inverse rows are
  `dualRows11` (in the blueprint). The readout `mask_j = c1·onesMask_j ⊕ chi·vHiMask_j` uses
  `onesMask = 0x3f5b2c08dc204ae4` (weight 28) and `vHiMask = 0x7128f21c65f8eef5` (weight 35).
  Their XOR `0x4e73de14b9d8a411` has weight 31.
- `orMaskList` certificates verified with the exact Lean semantics:
  - pair patterns, unified over `hi`, with `||| twoPow i`: 512 passes;
  - `pair_not_imp_hi_b`: 128 passes;
  - `triple_not_imp_hi`: 4096 passes;
  - `triple_and_xor_not_zero` (with `p ≠ q`): 4032 passes;
  - `triple_and_sep6` (`m6 &&& ~~~m64 = 0`): 4096 passes.
- `gf2Dot_comm` is NOT public in `Minecraft.Computability.CircuitIR` (the `#check` probe says
  unknown identifier). Use `gf2Dot_xor_right`, `gf2Dot_unit_right` and `gf2Dot_zero_right`.
- The template is `Minecraft/Decoration/Example_1_0.lean`, lines 445-1156. It is a `module` file
  with non-public lemmas, so helpers must be copied (with an `11` suffix), not imported.
- Main risk: kernel time for the 4096-pass `decide +kernel` certificates. Mitigations: batch the
  outer index, or use symmetry to halve the passes.

## Prover (formal), attempt 1

**What is proved in this node's proof block.** Everything except three closed kernel
certificates: the 70 `decorationSeed · 1 1` evaluations (`decide +kernel`, four 16-seed batches
plus `sep6`), `low5` (mask 32 via `decorationSeed_xor_mask_setWidth` at `k = 0`), `orMaskList11`
soundness and completeness, the whole `lin_indep` dual-basis argument (C1-C3 certificates, row
swap induction, readout, weight witnesses), and the extraction/transport of all 8 fields. The
definitions block adds `obsTable11`, `sep6Obs11`, `dualRows11`, `obsVHi11`, `onesMask11`,
`vHiMask11`, `obsRowCombAux11`, `orMaskList11`, `obsBatchIdx11`.

**Measured fact (important for any node using `decide +kernel`).** The verifier runs with the
default 200000 heartbeats. A `decide +kernel` nested in a tactic proof (`have h : P := by decide
+kernel`) charges its kernel work to the enclosing declaration: the 4096-pass certificate
`obsTable11_cert_triple_not_imp_hi` alone exceeds the budget inside a `have`, but the same
statement as a standalone `theorem … := by decide +kernel` checks in about 10 s
(`scratch/probe_top.lean` vs `scratch/probe_have.lean`).

**Divergence.** The blueprint had four children (`obsTable11_eq`, `sep6Obs11_eq`,
`obsTable11_lin_indep`, `obsTable11_bit_facts`). I inlined all of them except the three
4096-pass orMask certificates, which became the only children:
`obsTable11_cert_triple_not_imp_hi` (T1), `obsTable11_cert_triple_and_xor` (T2),
`obsTable11_cert_triple_and_sep6` (T3). Obstacle: per the measured fact above, each of these has
to be its own top-level declaration. Gate: 4 compile runs on real attempts plus bisection and two
probes, 2 searches, 3 lemmas. Each child is a closed decidable statement about literal tables, and
`scratch/probe_children.lean` shows each one closes with a bare `by decide +kernel` (about 77 s for
all three). No `[CRUX]` existed in the blueprint. All the reasoning (soundness/completeness,
linear algebra, transport) stays in this node's proof block.
