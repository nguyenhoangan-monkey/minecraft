# Prover notes: card57_oneObs_impossible

## Idea
Structural extraction (circuit shape) + observation barriers. Representation change: the 3-gate
circuit is reduced to Boolean formulas over obs bits / w bits; each formula shape is refuted by
an explicit pair witness of `DecObsProps11` or by evaluation at `2^b`.

## Audit of the blueprint (done before writing Lean)
- Gate set check: `Gf2Op` has exactly `const | xor | and` (see `gf2_gate_cases` in
  Minecraft/Decoration/Example_1_0.lean). So every support-nonempty gate is `boolBin isXor v v'`
  with `v, v'` earlier wires. s1's shape claims are therefore correct.
- Cardinalities: |G_mix| >= |S_mix| = 2, |G_obs| = 1, size <= 3 => size = 3, G_const = G_guess = {}.
  Then S_guess outputs are guess inputs (not gates), giving |guessInIndices| = 57 by bijection.
- r_o: inputs cannot be gates (earlier gate would be in G_const or G_obs = {r_o}); so obs inputs p, q.
- r0 (min of G_mix): earlier gates are only r_o. One input uses guess => it is a guess input
  alpha0 (no earlier gate uses guess); other must use obs => obs input or r_o.
  (If both inputs were guess inputs, r0 would not use obs.)
- r1: inputs are obs input (disj 1), r_o (disj 2), r0 => w_a (disj 3 with m = a), guess input in J
  => w_m for an output m (m >= 5 since m not in S_obs, m != b since output m is an input wire),
  guess input outside J (disj 4).
- s2: isXor0 = false refuted on B1 witness where Y0 = false (pair_00_B1, w_a = true as a >= 5).
  alpha0 in J => Y0 = w_a xor w_m: false on B0, true at 2^a; refuted by pair_11_B0 / pair_01_B0 /
  (p = q case: Y0 identically false, contradiction at 2^a). hforce1 right branch: on the same B1
  witness all J bits are 1, digit alpha0 = true xor false = true, contradiction. So D <= 58.
- s3 (glue): j notin J, j != alpha0 gives 59 distinct elements of Fin D with D <= 58.
- s4 AND: f must be true wherever w_b is true (B1 and 2^b). Each disjunct of f refuted
  (pair_00_B1, 2^b, and for w_a xor Y0: pair_11_B1 / pair_01_B1 / p = q case at 2^b using a != b).
- s5 XOR linear: w_b = <obsMask L, obs w> xor parity of T bits; at seed64 r this gives
  dot xor (chi && [32 <= r]) = 0 with chi = even |T|; lin_indep (weight <= 4 + 0 + 1 <= 6) forces
  obsMask L = 0, hence w_b = T-parity for all w; at 2^b RHS = false.
- s6 XOR with r_o = AND: on B0 u {2^b} all high bits other than b vanish; forms collapse to
  {0, o_i, o_p & o_q}; 3x3 table closed by pair_11_B0, pair_01_B0, and 2^b.
All steps are closed; the blueprint's statements are correct as written.

## Glue (s3, s7)
Build `W : InvWitness` from `hinv` by `Classical.choose`. Apply s1, s2, then pigeonhole to rewrite
disjunct 4 of hf/hg into `w_a xor Y0`. Split `isXor1` (false -> s4) and `isXor_o` (true -> s5,
false -> s6); `boolBin` reduces definitionally.
