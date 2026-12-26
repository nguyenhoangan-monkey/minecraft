# Prover notes: card57_allMix_out12_inJ_impossible

Idea: restriction method, reorganised around one uniform "key" fact so that the blueprint's
s3 XOR table and s7 table become instances of a single lemma.

Notation: o_q(w) = (obs w)_q, Z_t(w) := every seed bit s >= 5 with s != t is 0 at w.
B0 r = ofNat r (r < 32) and P_t = 2^t both satisfy Z_t; w_t = 0 on B0, w_t = 1 at P_t.
"f has K-form for t": exists kappa, q with f w = (kappa && o_q w) for every w in Z_t.

KEY (hkey). Let 5 <= t, and f, g have K-form (kappa,q), (kappa',q') for t. Then
w_t = boolBin X (f w) (g w) for all w is impossible.
Proof. On B0 r: boolBin X (kappa && o_q) (kappa' && o_q') = 0; at P_t it is 1.
- AND, some kappa false: value at P_t is 0, not 1.
- AND, both true: pair_11_B0 q q' gives r with o_q = o_q' = 1 on B0 r: value 1, not 0.
- XOR, both false: value 0 at P_t.
- XOR, (true,false): pair_11_B0 q q gives value 1 on B0 r. (false,true) symmetric with q'.
- XOR, both true: q = q' gives o ^^ o = 0 at P_t; q != q': pair_01_B0 q q' gives 0 ^^ 1 = 1 on B0 r.

Wire forms.
- o_i: K-form (true, i) for every t.
- digit j in J: = w_m with m >= 5, m != a, m != b, so K-form (false, _) for t in {a, b}.
- gate 0 = boolBin isXor0 o_i0 w_m0; when w_m0 = 0 it equals (isXor0 && o_i0). Since m0 >= 5,
  m0 != a, b, K-form (isXor0, i0) for t in {a, b}. On B1 it vanishes for some r
  (isXor0 = 0: pair_00_B1 i0 i0; isXor0 = 1: pair_11_B1 i0 i0, w_m0 = 1 on B1).
- o_i also vanishes on some B1 r (pair_00_B1 i i).

Step A (gate 1 = w_a). Gate 1 = boolBin X (u) (v), u, v inputs or gate 0. Gate 1 uses obs, so one
argument P (orient by commutativity) has an obs index in its support; a natAdd input has support
{64 + j}, so P is o_i or gate 0. Hence pv := tr P vanishes on some B1 r, and pv has the form
(kappa && o_q) whenever w_m0 = 0.
- X = AND: at that B1 r, w_a = 1 but pv && y = 0.
- X = XOR and V a digit alpha1 not in J: d_alpha1 = w_a ^^ pv. (survivor)
- X = XOR otherwise: V is o_i / digit in J / gate 0, so K-form for a; pv also K-form for a (Z_a
  forces w_m0 = 0). KEY with t = a refutes it.

Forcing branch: on B1 r (r from pv vanishing) every J digit is 1, so d_alpha1 = 0, but
d_alpha1 = w_a ^^ pv = 1 ^^ 0 = 1.

D <= 58 branch: alpha1 is the unique digit outside J (else |J| + 2 = 59 <= D). Every wire before
gate 2 has K-form for b: o_i, J digit, d_alpha1 = w_a ^^ pv = 0 ^^ (kappa && o_q) on Z_b, gate 0,
gate 1 = w_a = 0 on Z_b. Gate 2 = w_b contradicts KEY with t = b.
