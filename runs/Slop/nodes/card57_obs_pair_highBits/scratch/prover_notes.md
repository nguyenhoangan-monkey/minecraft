# Prover notes: card57_obs_pair_highBits

Idea: evaluating a linear identity on a spanning family (the 64 `seed64` states) and contradicting `lin_indep`.

Notation: o_i(w) = (obs w).getLsbD i, w_k = w.getLsbD k, d_r = decide (32 <= r).

Facts (all proved inline):
- F1 (linearity): gf2InnerProduct (u ^^^ v) z = ip u z ^^ ip v z. Induction on the gf2DotAux index; the step is a 5-variable Bool identity.
- F2 (unit): for p < 64, ip (twoPow 64 p) z = z_p. Invariant: gf2DotAux k (twoPow p) z = if p < k then z_p else false for k <= 64.
- F3: for 5 <= k < 64, (seed64 r)_k = d_r. If r < 32, r < 32 <= 2^k so testBit r k = false and d_r = false. If r >= 32, the bit is allOnes_k ^^ testBit (r-32) k = true ^^ false = true = d_r.

Proof. Assume h : forall w, o_{i0} ^^ o_{i1} = w_a ^^ w_b.
- Case i0 = i1: at w = twoPow a, LHS = x ^^ x = false, RHS = true ^^ [a = b] = true. Contradiction.
- Case i0 != i1, a, b >= 5: mask = e_{i0} ^^^ e_{i1}, weight <= 2 (bits true only at i0, i1). For every r,
  ip mask (obs (seed64 r)) = o_{i0} ^^ o_{i1} (F1, F2) = w_a ^^ w_b (h) = d ^^ d = false (F3), so
  ip ^^ false ^^ (false && d) = false. lin_indep gives mask = 0; but bit i0 of mask is true ^^ false = true. Contradiction.
- Case p = 4, q >= 5 (key lemma; applied to (a,b) and to (b,a) via xor_comm): mask = e_{i0} ^^^ e_{i1} ^^^ e_4, weight <= 3, c1 = chi = true, 3+1+1 <= 6.
  ip mask = (o_{i0} ^^ o_{i1}) ^^ o_4 = (w_4 ^^ d) ^^ !w_4 (h, F3, low_eq4) = !d, and !d ^^ true ^^ (true && d) = !d ^^ !d... concretely
  ((w4 ^^ d) ^^ !w4) ^^ true ^^ d = (true ^^ d) ^^ true ^^ d = false for all w4, d (finite check).
  lin_indep yields c1 = false, i.e. true = false. Contradiction.
Exhaustive: from 4 <= a, 4 <= b, a != b: a = 4 (then b >= 5), b = 4 (then a >= 5), or both >= 5.
