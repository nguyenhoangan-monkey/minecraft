# Findings: synth_mulConst

## Revision 1 (informal planner)

- [established] Target is true (shift-and-add multiplication by a NAF constant). Gate-level
  simulation of the planned circuit (`scratch/test_cases.py`): 20,000 random instances
  (w ≤ 10, shifts up to 12, so `p ≥ w` included) correct and never over budget; the five
  call-site instances (kMix1/64 3664, kMix2/64 3449, kMix2/33 918, kMix1/36 1181,
  kMix1/6 36) satisfy `hK` and hit the budget exactly.
- [established] Bit identity (B) `(a + (y <<< p)).getLsbD i = if i < p then a.getLsbD i else
  (a.extractLsb' p (w-p) + y.setWidth (w-p)).getLsbD (i-p)` for `p ≤ w`, `i < w`:
  exhaustive for w ≤ 6 (208,744 bit checks, 0 failures). For `p ≥ w`, `X <<< p = 0`.
- [established] `X <<< p = X * (1#w <<< p)`: `BitVec.shiftLeft_eq_mul_twoPow` plus
  `BitVec.twoPow w p := 1#w <<< p` (definition). `BitVec.mul_sub`, `BitVec.mul_add`,
  `BitVec.shiftLeft_eq_zero`, `Nat.testBit_div_two_pow`, `Nat.testBit_mod_two_pow`,
  `Nat.mul_mod_mul_right`, `Nat.add_mul_div_right` confirmed by `#check` (scratch/probe.lean).
- Plan: children `shiftSum_eq_mul` (ring identity), `synth_shiftChain` (list induction, takes
  the step cost `hstep : ∀ A p, …` as a hypothesis, so independent), `synth_addShift` [CRUX]
  (one `(w−p)`-bit `synth_adc` plus (B)), and the shared node `synth_subWord` (verbatim).
  Source: root blueprint s11 and synth_lo3 blueprint s2, re-cut for independence.

## Formal attempt 1 (prover)

- [established] Full proof of `synth_mulConst` compiles (verifier VALID). Every blueprint step
  except the two shared gadgets is proved inline in `-- [START_PROOF]`: s1 `shiftSum_eq_mul`
  (foldl generalization + `BitVec.mul_add`, `BitVec.shiftLeft_eq_mul_twoPow`), s2 chain
  induction, s3 `synth_addShift` with its bit identity (B), and the s5 assembly.
- The subgoal block holds only the two already-PROVED nodes `synth_adc` and `synth_subWord`,
  copied verbatim from §10 and reused by name (this tree's convention: proved peers are not in the
  immutable header, so they are re-declared as `:= sorry` edges). No new child is spawned.
- **Divergence**: s1, s2, s3 are not split out as children; they are short enough to prove
  inline. The [CRUX] s3 (`synth_addShift` + bit identity (B)) is discharged by the `hB` and
  `haddShift` steps of the proof block. (B) is proved through `toNat`/`testBit`:
  `(y <<< p).toNat = (η % 2^(w-p)) * 2^p` via `Nat.mul_mod_mul_right`, then
  `Nat.add_mul_mod_self_right` for low bits, `Nat.testBit_div_two_pow` +
  `Nat.add_mul_div_right` + `Nat.mod_add_mod` for high bits.
- Lean gotcha: after `funext x` on a `Set.range` membership goal the bit function is an
  unreduced beta-redex; `beta_reduce` is needed before `rw` with a `getLsbD` identity.
