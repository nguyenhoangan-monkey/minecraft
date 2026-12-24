# Findings: synth_matchBit

## Revision 1 (informal planner)

- **Feasible with slack.** Following `multHi59` literally (4 adders × 320, 3 XOR words × 64, a
  28-bit subtractor 168, a 59-bit comparator 177) costs 1817 ≤ 2150 by the gadget bounds; a
  bit-level simulation (`scratch/check.py`) uses 1816 gates and matches a direct integer
  `multHi59` on 3000 samples (incl. 500 one-bit near misses), 0 mismatches.
- **Free operations.** Bits of `rotl v r` (r ≤ 64): `v[64 - r + i]` for `i < r`, `v[i - r]` for
  `i ≥ r`. Bits of `multHi59 lo hi`: bit `i < 31` is `r2[33 + i]`, bit `31 ≤ i < 59` is bit
  `i - 31` of the subtractor output. `multHi59 (LO x) (HI x) = HA x ++ (R2 x).extractLsb' 33 31`
  holds by `rfl` with the word definitions of blueprint s7.
- **Children** (statements verbatim from the root blueprint, so lo3/hi3 can share them):
  `synth_adc` (root s6), `synth_subWord` (root s8), `synth_eqWord` (root s7), plus the live
  sibling `synth_xorWord`.
- **Lean facts.** `BitVec.getLsbD_ge` does not exist; use `BitVec.getLsbD_of_ge`.
  Unranker.lean's `synthesis_xor/and/const` are not public — re-derive via `Synthesis.binary`
  / `Synthesis.gate` + `simp [gf2Interp]`. No `bv_decide` anywhere (root finding: refused axioms).

## Formal prover, attempt 1 (assembly compiled, VALID)

- **Mathematical Strategy.** Blueprint realized as written: nine `Synthesis` stages following
  `multHi59` literally, composed with `step := Synthesis.comp + mono` from the fixed source set
  `s0`; rotations / shifts / extracts / appends / padded bit are free inclusions (I1–I5, proved
  inline). Cost 1817 ≤ 2150.
- **Proposed Lemmas (subgoal block).** `synth_adc` (root s6), `synth_subWord` (root s8),
  `synth_eqWord` (root s7), statements verbatim; plus the already-proved sibling `synth_xorWord`
  redeclared verbatim (edge only — it is not in the immutable header).
- **Integration Plan.** `hadd` = `synth_adc` with `cin = fun _ => false` (+ `Synthesis.mono`,
  `simp` kills `(ofBool false).setWidth w`). Stages 1,2,6,7 use `hadd`; 3,4,5 `synth_xorWord`;
  8 `synth_subWord`; 9 `synth_eqWord (fun x => multHi59 (LO x) (HI x)) T`, whose target set is
  syntactically the goal's.
- **Divergence.** None from the blueprint's math. There is no single [CRUX] (blueprint §2); the
  heaviest part — the carry induction — lives in child `synth_adc`. All [ELEM] steps (I1–I5,
  `hadd`, `hMH`, the nine stages, the bookkeeping) are discharged in `-- [START_PROOF]`.
  Decompose-gate: early-decomposition case — the three gadgets are generic standalone circuit
  results (also needed by `synth_lo3` / `synth_hi3`), marked [LEMMA] in the plan of record.
- **Lean facts learned.**
  - Intermediate words are best introduced as opaque names via
    `obtain ⟨W, hW⟩ : ∃ W, W = fun x => ... := ⟨_, rfl⟩`; then `hMH` (multHi59 = HA ++ R2[33..64))
    closes by `subst ...; rfl`.
  - `simp` turns `v.getLsbD j` into `v[j]` on one side only; close with
    `exact BitVec.getLsbD_eq_getElem (by omega)`. `BitVec.getElem_eq_getLsbD` does not exist.
  - `tauto` on the nested-union membership goals hits the 4M-heartbeat timeout; use
    `rcases hf with (h | h) | h` and `simp only [Set.mem_union, h, true_or, or_true]`.
  - Before `rw [BitVec.getLsbD_append]` inside a `Set.range` funext goal, `show` the beta-reduced
    form; otherwise the pattern is not found.
