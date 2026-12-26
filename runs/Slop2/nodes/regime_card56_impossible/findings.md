# Findings: regime_card56_impossible

## Revision 1 (informal plan)

- **Forced shape.** Cardinality forces `S_obs = {0..4}`, `|S_mix| = |G_mix| = c.size = 3` and
  `G_const = G_obs = G_guess = ∅`. Each gate is the output of a distinct bit `a, b, e ≥ 5`.
  The 56 guess-only outputs are distinct digit input wires `J` (`|J| = 56`).
- **Unified exclusion.** Only `pair_pattern_lo/hi` are needed. Call a wire *known* if it is
  `s ⊕ [o_i]`, with `s` zero on seeds `0..31`, zero at `2^t`, and constant on
  `allOnes ^^^ r` (`r < 32`). No AND or XOR of two known wires equals `w_t` (`t ≥ 5`).
  A toy model (`scratch/toy_check.py`) found 0 counterexamples in 12,800 instances.
- **Fresh digits.** Each mixed gate therefore reads a fresh digit `α ∉ K`, equal to
  `w_t ⊕ (obs bit | earlier output bit)`. Three gates give `α0 = w_a ⊕ o_{i0}`,
  `α1 ∈ {w_b ⊕ o, w_b ⊕ w_a}` and `α2 ∈ {w_e ⊕ o, w_e ⊕ w_a, w_e ⊕ w_b}`, all distinct and
  outside `J`. Hence `digitWidth rs ≥ 59`.
- **Obs-bit case.** If `α1` or `α2` contains an obs bit, an upper seed with those obs bits clear
  makes 58 digits true. `hsupp` (strict half, `58 < 59 ≤ D`) and `prod ≤ 2^58` then give a
  contradiction.
- **Pure-seed case.** Otherwise the 58 pure-seed digits surject onto `Bool^58`, so
  `Fin rs.prod → Bool^58` is a bijection. Two lower seeds with different `o_{i0}` collide on all
  58 coordinates but differ at `α0`. Contradiction.
- **Width example.** `rs = [3, 5, 2^54]` has product `15·2^54 < 2^58` and width 59, so `D ≥ 59`
  under `prod ≤ 2^58` is real. The strict half of `hsupp` is essential.
- **Unused hypotheses.** `low5`, `lin_indep`, the triple fields and `hne` are not used.

## Formal decomposition (prover, revision 1)

1. **Mathematical Strategy.** As in the blueprint: forced shape (s1), one-gate semantics (s2),
   fresh-digit step lemma with a "known wire" invariant (s3), capacity count (s4). The s5 assembly
   is proved in full in `-- [START_PROOF]` and compiles against the four subgoals.
2. **Proposed Lemmas.** `card56_structure`, `mixed_gate_semantics`, `gate_step_extra_wire`,
   `card56_final_count`, with the blueprint's statements verbatim.
3. **Integration Plan (compiled).** `choose G hG using hinv`; output wires carry `w_k` (via
   `BitVec.getLsbD_ofFnLE`), so digit outputs give `digitBits rs (G w) j = w_k`. `choose out` on
   the gate-output clause of s1; `out` is injective, outputs are `≥ 5` and outside `S_guess`.
   Seed facts SF1-SF3 are proved inline (`BitVec.getLsbD_ofNat` + `Nat.testBit_lt_two_pow`,
   `getLsbD_xor/allOnes`, `getLsbD_twoPow`). A local `step` wrapper composes s2 with s3 (converting
   s2's `q < r` earlier-gate clause into s3's `g ∈ Gs`). It is applied to gates 0, 1 and 2 with
   `Gs = ∅, {a}, {a, b}` and `K = J, insert α0 J, insert α1 (insert α0 J)`. Known-wire certificates
   are `w_k` for `k ∈ S_guess`, `w_a (+ o_{i0})` for `α0`, and `w_b (+ o_{i1})` or `w_b ^^ w_a`
   (`ε = false`) for `α1`. `card56_final_count` closes.
4. **Divergence.** None in substance: s1-s4 are subgoals exactly as stated in the blueprint, and
   s5 is proved inline. Early decomposition (skill §4, exception): the blueprint already names
   these four as separate results (syntactic counting, one-gate evaluation, a Boolean-function
   lemma on `u64 → Bool` and a mixed-radix count). The blueprint has no single `[CRUX]`; the hard
   content sits in `gate_step_extra_wire` (unified exclusion) and `card56_final_count`
   (strict-`hsupp` forcing and the pigeonhole bijection), and both are children. Each child is much
   easier than the parent. s1 involves no semantics. s2 handles one gate. s3 has no circuit and no
   mixed radix. s4 has no circuit.

## Recovery from 103f043

The four lemmas `card56_structure`, `mixed_gate_semantics`, `gate_step_extra_wire`, and
`card56_final_count` were recovered from that revision and assembled into
`proof_scaffold.lean`. The recovered proofs used `pair_pattern_lo/hi`; those are now
derived from the current `pair_*_B0/B1` fields. The current statement no longer assumes
`hsum`, `hmixle`, or `hsupp`, so those are proved inline (`hsupp` via
`digitBits_support_bound`). The assembled theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Revision 2 (informal, recovery dispatch)

- `proof_scaffold.lean` is copied byte-for-byte to `scratch/recovered_proof.lean`
  (sha256 `d5f446cc…ba88460`, 62834 bytes). The formal phase should start from that copy.
- Its IMMUTABLE_CONTEXT block is identical to `regime_card57_impossible/proof_scaffold.lean`'s.
  Its theorem header equals the §2 target up to the binder rename `hcap → _hcap`. It contains no
  `sorry`.
- Every Mathlib and project lemma name it uses exists. Checked with a `#check` probe, `is_valid: true`.
- The blueprint has no graph children. The four helpers plus `digitBits_support_bound` are local
  `[ELEM]` steps. Numerical checks of the support bound, the Case C surjectivity seed, and the
  andF/xorF toy model all came back with 0 violations (`scratch/evidence.py`).
- The axiom claim has not been re-verified here: the informal role does not compile.
