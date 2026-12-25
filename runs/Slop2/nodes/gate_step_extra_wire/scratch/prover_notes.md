# Prover notes: gate_step_extra_wire

Idea: test-point evaluation (seeds 2^t, lower seeds ofNat r, upper seeds allOnes ^^^ ofNat r).
The blueprint (scratch/blueprint.md §3) is a closed proof; I follow it verbatim but prove the
two exclusion lemmas s3/s4 inline as local `have`s, since each is ~10 lines.

- SF1..SF4 seed facts (one-liners).
- partner: every i : Fin 64 has i' ≠ i.
- andF (s3): h known, w_t = h && h' impossible. h = s: point 2^t gives true = false.
  h = s ^^ o_i: pair_pattern_hi i i' ε ε gives upper seed r with o_i = ε, s = ε, so h = false
  while w_t = true.
- xorF (s4): h, h' known, w_t = h ^^ h' impossible. (a) no obs: 2^t. (b)/(c) one obs part o_i:
  pair_pattern_lo i i' true true lower seed: lhs false, rhs true. (d) both obs: i = k → 2^t
  (x ^^ x = false vs true); i ≠ k → pair_pattern_lo i k true false.
- K1/K2/K3 certificates; core: the obs/gate argument b is known; AND excluded by andF; XOR with
  known a excluded by xorF; else a = U j with j ∉ K, and U j = w_t ^^ b.
- swap via hobsUse and boolBin commutativity.
