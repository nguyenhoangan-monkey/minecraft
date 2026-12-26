# Findings: card57_allMix_gate0Out_D58_impossible

## Informal plan, Revision 1
1. The target is true: `scratch/test_cases.py` (bit-exact `decorationObs 1 1`) checked every r_b = 1 and
   r_b = 2 configuration over the shapes {o_i, w_m (5 <= m != b), w_a + o_{i0}} plus gate 1, for
   (a,b) = (5,6) with all i0 (37.9M configs), (63,5) and (40,33): none matches w_b on seed64 ++ [2^b].
2. Plan has no [LEMMA] children. Three barriers close everything:
   - AND-factor: no shape is an AND-factor of w_b (test words B1 via pair_00_B1 / pair_11_B1, and 2^b).
   - Linear (`GoodLin` closure predicate: obs part = gf2InnerProduct M with wt M <= n, high part
     = p && [32 <= r] on seed64 and 0 at 2^b): XOR of <= 5 shapes != w_b, via lin_indep (c1 = false,
     chi = !p).
   - S_b = B0 u {2^b}: shapes become 0 or o_p; (f1 && g1) xor e reduces to 0, o_l, o_p&&o_q,
     (o_p&&o_q) xor o_l, all refuted by pair_11_B0 / pair_01_B0 / 2^b.
3. Pitfall: when both gate-2 arguments are gate 1 the S_b shape abstraction is not enough
   ((o_p&&o_q) xor (o_p'&&o_q') is not refuted); split that case first (AND -> reduces to r_b = 1 lemma,
   XOR -> constant 0, dies at 2^b).
4. Test word 2^a is never needed; hJ's `m != b` (without `m != a`) suffices.

## Formal proof (prover, attempt 1): PROVED directly, no subgoals
- Follows the blueprint step for step. The three predicates `g0D58_IsC0`, `g0D58_GoodLin`,
  `g0D58_SbVal` are `def`s in the definitions block; every barrier is an inline `have`.
- `g0D58_SbVal` is stated pointwise (values at `ofNat r` for `r : Fin 32` and at `2^b`) rather than
  via an `Sb w` membership predicate. This avoids membership plumbing.
- Lean pitfalls hit: `hobs.lin_indep` returns `M = 0` with `0` the `OfNat` literal, so
  `gf2Dot_zero` (stated for `0#m`) needs `show (0 : u64) = 0#64 from rfl` first. Inside `rw`,
  `decide_eq_false (fun h => ...)` needs an explicit `show ¬ (b = m)`. `Bool.true_eq_false` is a simp
  equation, not a function, so use `absurd h (by decide)`.
