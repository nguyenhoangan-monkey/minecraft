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

## Formal phase (proved directly, subgoal block empty)

- **Proved.** `circuit_basic_and_obs_lt_five` compiles in one declaration with standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`). No children were spawned.
- **Definitions hoisted** (definitions block): `obsXorList`, `GateOver`, `ObsShapeA`, `ObsShapeB`,
  `ObsShape3`. `ObsShapeA`'s third clause is the weak form `∃ p, o_p = 0 → G = 0` (not the
  blueprint's `o_p ∧ o_q`), and `ObsShapeB o F0 F1 := ObsShapeA o F1 ∨ ∃ i, F1 = o_i ⊕ F0`.
- **Divergence from blueprint Rev 1.** The blueprint's nine `[LEMMA]` steps s2–s10 were not
  delegated. Each became an inline `have` in the proof block, because each one compiled on the
  first or second try (they are ports of compiled Example_1_0 proofs, or short case tables). Two
  simplifications: (1) work at seed level (`α = u64`, `T j w := trace (inputWires rs (obs w) (g w)) (gate j)`),
  so the transport step s11 and the separate `ObsSLP3` packaging are not needed; (2) the
  blueprint's B5 (`F1 = F0`) is absorbed into ShapeA(F1), and A3 only records "zero on `o_p = 0`",
  which is all any table leaf uses.
  **Where the `[CRUX]` went:** blueprint s8 (the XOR final-gate table) is the `have hS_xor` block
  in `-- [START_PROOF]`, with helpers `hO0` (`o_m ⊕ F0`), `hO1` (`o_m ⊕ F1`) and `h01` (`F0 ⊕ F1`).
  Every leaf matches the blueprint's table. The other steps map as follows: s7 is `hS_and`,
  s6 is `hA_of_gate`/`hB_of_gate`, s5 is `hwire_lt`/`hgate_cases`/`hstep`/`hshape`, s9 is
  `hmask` plus the Aff branch of `hrefute`, s10 is the CondAff/CondZero branches of `hrefute`,
  and s2/s3/s4 are `hinj`/`hne`, `hsum`/`hmix` and `hcap`.
- Useful compiled facts (reusable by siblings): for `5 ≤ k < 64`, `(seed64 r).getLsbD k = decide (32 ≤ r)`,
  `(ofNat 64 n).getLsbD k = false` and `(allOnes ^^^ ofNat 64 n).getLsbD k = true` for `n < 32`.
  These are the `hseed`/`hlo`/`hhi` haves.
