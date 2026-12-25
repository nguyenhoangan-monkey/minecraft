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
