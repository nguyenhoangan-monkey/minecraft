# Findings: obsInput_output_lt_four

- Proved directly (no children), following blueprint revision 1 exactly: `hobs.not_zero_B0_16`
  gives one small word `w = ofNat r` with `r < 16` and obs bit `i` set to `true`. Output `k` copies that bit,
  so bit `k` of `w` would be `true`. But `r < 16 ≤ 2^k`, so `Nat.testBit_lt_two_pow` makes it `false`.
- Plumbing that works: `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]` on the `getLsbD`
  of `hg`, then `have hin := inputWires_castAdd ... ⟨i.val, hi⟩; rw [← hi_eq] at hin` (avoids
  the motive problem) and `simp only [Circuit.eval, Function.comp_apply, hk, Program.trace_input, hin]`.
- `Bool.true_eq_false` is a simp equation `(true = false) = False`, not a function; close with
  `absurd h (by decide)`.
