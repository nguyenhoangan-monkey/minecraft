# Findings: digitBits_allOnes_forcing

## Revision 1 (informal)
- `hsurj` and `hpos` are NOT needed: the goal follows from `hle`, `hcard` alone. Brute force
  (`scratch/test_cases.py`) found 0 violations over 243 nontrivial instances with no surjectivity filter.
- Key invariant (verified on 93196 instances): for every `rs` and `g : Fin rs.prod`, with
  `s = #{e | digitBits rs g e = true}`, `2^s ≤ rs.prod` and `s < digitWidth rs → 2^s < rs.prod`.
- Per-digit facts: `d < r`, `k = #{i < clog 2 r | d.testBit i}` ⇒ `2^k ≤ r` (via `2^k ≤ d % 2^c + 1`)
  and `k < clog 2 r ⇒ 2^k < r` (Mathlib `Nat.lt_clog_iff_pow_lt`, probe-confirmed).
- Probe-confirmed Mathlib names: `Nat.lt_clog_iff_pow_lt`, `Nat.mod_pow_succ`,
  `Nat.testBit_eq_decide_div_mod_eq`, `Fin.sum_univ_add`, `Fin.sum_univ_castSucc`, `Finset.card_filter`,
  `Nat.mul_lt_mul_of_lt_of_le`, `Nat.mul_lt_mul_of_le_of_lt`, `Nat.div_lt_iff_lt_mul`.
  NOT existing: `Nat.le_pow_iff_clog_le`, `Nat.pow_lt_iff_lt_clog`, `Nat.mod_two_pow_succ`.
- Sharpness: without `hle` it fails (`rs = [2,5]`, `M = 2`, `J` = low two bits of radix-5 digit).

## Formal proof (prover)
- PROVED directly (empty subgoal block). All blueprint steps s1, s3, s4 [CRUX], s5 are inline `have`s in
  the proof block; s4 (induction on `rs`, count split via `Fin.sum_univ_add` +
  `digitBits_cons_castAdd/natAdd`) carries the crux. `hpos`, `hsurj` unused.
- Lean gotcha: `rw [List.prod_cons]` fails (motive) because `g : Fin (r :: rs).prod`; use
  `(...).trans_eq hprod.symm` instead.
