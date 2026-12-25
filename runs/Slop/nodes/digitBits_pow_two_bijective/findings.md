# Findings: digitBits_pow_two_bijective

- (Rev 1) Probe: `(r :: rs).prod = r * rs.prod` and `(Fin.modNat g).val = g.val % n` hold by `rfl`.
- (Rev 1) `Nat.testBit_eq_false_of_lt` does not exist; use `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`.
- (Rev 1) Python check (scratch/test_cases.py): all 85 lists of length ≤ 3 with entries in {1,2,4,8} give width = M and a bijective digitBits.
- (Prover) Proved directly, with no subgoals. Divergence: the blueprint's [LEMMA]s s1 (factor r*P = 2^M) and s2 (recombine from quotient bits and remainder) are proved inline as `have`s. There was no [CRUX].
- (Prover) Gotcha: `simp [Fintype.card_fun]` does not close `card (Fin 1) = card (Fin 0 → Bool)` because of an instance mismatch. `rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; simp` does close it.
- (Rev 1) Plan: induction on rs; s1 factor r * P = 2^M into powers of two; s2 recombine x from bits of x/P (<2^a) and x % P; bijectivity via injective + card.
