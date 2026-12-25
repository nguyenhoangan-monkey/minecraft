# Prover notes: decorationObs_1_1_props

Idea: proof by reflection on literal tables (representation change: the property of `decorationSeed`
on 64+6 concrete seeds becomes Boolean facts about literal `u64` tables, checked by `decide +kernel`).

Closed argument (mirrors blueprint, all certificates checked in Python by planner):
1. low5: decorationSeed_xor_mask_setWidth at k=0 gives low 5 bits of (obs w ^^^ 32) = low 5 bits of w;
   bits 0..4 of 32 are 0.
2. Tables: obs(seed64 r) = obsTable11[r], obs(sep6 t) = sep6Obs11[t] (closed evaluations).
3. lin_indep: T invertible, dualRows11[j] selects rows XOR-ing to e_j. XOR of the selected row equations
   gives mask_j ^ c1*ones_j ^ chi*vhi_j = 0. Case c1,chi: (0,0) mask=0; else mask equals a vector
   with >= 7 set bits, contradicting weight bound <= 6 - c1 - chi.
4. Table facts: orMask OR-reflection. Soundness: set bit of OR of selected rows' f-images comes from
   some selected row. Completeness: a selected row's set bit is set in the OR. Conjunct 6: if bit q
   of m64 set -> left disjunct; else T3 says m6 bit q unset, so by completeness no sep6 row has all 3.
5. Transport by rewriting with table equations.
