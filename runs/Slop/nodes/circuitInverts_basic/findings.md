# Findings: circuitInverts_basic

- (Rev 1 planning) `c.eval I x k = c.program.trace I x (c.outputs k)` holds by `rfl` for `Gf2Circuit`.
- (Rev 1 planning) All three conjuncts follow from the bitwise form
  `hout : ∀ w, ∃ g, ∀ k : Fin 64, c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val`,
  derived from `hinv` via `BitVec.getLsbD_ofFnLE`. Witnesses: `twoPow 64 k₁` (injectivity),
  `0#64` / `allOnes 64` + vacuous `Program.trace_congr` (nonempty support), and
  `ofFnLE (pattern on S_guess)` + `trace_congr` + `Fintype.card_le_of_surjective` (capacity).
- (Rev 1 planning) Guess-digit inputs are independent of the observation: for `64 ≤ i.val`,
  write `i = Fin.natAdd 64 ⟨i.val - 64, _⟩` and use `inputWires_natAdd`; no need to unfold
  `RawBits.toBits`.
- Toy brute force (`scratch/toy_check.py`, word width 2-3, up to 2 gates): 15,591 inverting
  circuits, no violation of any conjunct; the capacity bound is attained (e.g. rs = [8], |S_guess| = 3).

## Prover (formal phase): proved directly
- Divergence: the blueprint's three `[LEMMA]` children (s2, s3, s4) were not spawned; all three
  conjuncts are proved inline in `-- [START_PROOF]` (each was 5-25 lines). The `[CRUX]` s4
  (capacity) is discharged by the third bullet of the proof (`hdig`, `hstar`, `hsurj`,
  `Fintype.card_le_of_surjective`). Subgoal block empty.
- Tactic notes: `simp` rewrites `BitVec.allOnes 64` into a numeral literal; use
  `rw [BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]` before `simp [k.isLt]`.
  `simpa [BitVec.getLsbD_ofFnLE, k.isLt]` turns the `ofFnLE` equation into the bitwise form.
