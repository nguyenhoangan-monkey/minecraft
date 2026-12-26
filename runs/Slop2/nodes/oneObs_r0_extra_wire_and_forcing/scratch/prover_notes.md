# Prover notes: oneObs_r0_extra_wire_and_forcing

Idea: evaluation at test seeds whose high bits (>= 5) are known (B1 points, B0 points, 2^a).
Re-audited blueprint s1-s6; it is closed:
- s2: pair_00_B1 gives a B1 point w1 with Y0 w1 = false in both branches of hY0.
- s3: isXor0 = false would give w1_a = true = d && false = false. So isXor0 = true and
  d w = w_a ^^ Y0 w (Bool: z = x ^^ y -> x = z ^^ y).
- s4: alpha0 in J gives d = w_m, m >= 5, m != a, so Y0 w = w_a ^^ w_m: false on B0, true at 2^a.
  Obs bit / AND: pair_11_B0 gives B0 point with Y0 = true. XOR p != q: pair_01_B0. XOR p = q:
  Y0 = false everywhere, contradicts 2^a.
- s5: hforce1 right branch with g = g_wit w1: all j in J give w1_m = true; e := alpha0 not in J
  gives d w1 = false, but d w1 = true ^^ false = true.
