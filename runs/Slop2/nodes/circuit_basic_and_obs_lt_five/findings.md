# Findings: circuit_basic_and_obs_lt_five

## Informal planning, Revision 1 (established facts)

- **Structural fact (exhaustive, `scratch/check_structural.py`).** Every guess-free gate of a GF(2)
  circuit with at most 3 gates computes, as a function of the observation bits, a 3-step straight-line
  program `F0 = gate(obs)`, `F1 = gate(obs, F0)`, `F = gate(obs, F0, F1)`. We checked all
  1,224,816 guess-free gates of the 3-gate circuits over 4 obs and 2 guess inputs. There are exactly
  244 such truth tables on 4 observation variables, matching the parent's count.
- **Three-clause shape suffices.** Every such function satisfies (Aff) an XOR of at most 4 obs bits plus a constant,
  or (CondAff) on `o_a = 0` an XOR of `L` plus `b` with `|L| ≤ 1` or (`|L| = 2`, `b = false`), or
  (CondZero) zero on `o_a = 0 ∧ o_a' = 0`. The parent's 5-clause `ObsCone3Shape` has two
  redundant clauses: clause 2 is CondZero(a, a), and clause 3 implies CondZero(a, a'). Each of the three
  remaining clauses is necessary. Dropping Aff, CondAff or CondZero leaves 1, 12 or 18 of the 244 tables
  uncovered.
- **Explicit case tables** (blueprint steps s6/s7/s8, coarse `ObsShapeB` with 5 forms B1..B5) were
  verified leaf by leaf on all 947,200 3-step programs over 6 symbolic variables
  (`scratch/check_shapes.py`), with 0 failures.
- **Real `obs = decorationObs 1 1`.** On `seed64`, `w_k = [32 ≤ r]` for all `k ≥ 5`. The unique GF(2)
  masks reproducing it have weight 35 (`b = 0`) and 31 (`b = 1`). The DecObsProps11 fields used by the
  refutation (`pair_pattern_lo/hi` (false,false), `pair_not_imp_hi_b`, `triple_not_imp_hi`) hold, and
  CondAff/CondZero fail for `w_k` on `seed64` for all parameters.
- The threshold `5` is sharp for the seed-bit fact `(ofNat 64 r).getLsbD k = false` for `r < 32`
  (it fails at `k = 4`, `r = 16`).
- Background for the conditional clauses: the gate-elimination restriction technique (R. Williams,
  CS294 notes, https://people.csail.mit.edu/rrw/cs294-2018/gate-elimination.pdf).
- No ancestor-framing problem found. The parent's signature for this node is satisfiable and
  provable as stated.
