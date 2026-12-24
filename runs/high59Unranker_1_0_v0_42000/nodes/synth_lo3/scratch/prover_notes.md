# Prover notes: synth_lo3

Idea: representation change — split each 64-bit constant multiplication of mix64 into a
delta-independent shared product plus a small delta-dependent correction on the top bits
(blueprint rev 1, `mul_append_split`).

Closed argument (verified numerically by the planner, re-derived here):
1. y = x0 ^^^ v0World δ. a := y ^^^ (y>>>30) = (a0[58..64) ^^^ δ) ++ a0[0..58), a0 = x0 ^^^ x0>>>30.
   (v0World flips bits 28,29,58,59; flips at 28,29 cancel with shifted 58,59; 58,59 survive.)
2. (H ++ Lo) * K = (P[s..s+m) + H*K mod 2^m) ++ P[0..s), P = (0++Lo)*K.  Nat proof:
   (h 2^s + l)k = (q + hk) 2^s + r where lk = q 2^s + r.
3. b := a*kMix1 = bTop ++ bLow[0..58), bLow = (0#6 ++ a0[0..58))*kMix1 shared.
4. b ^^^ b>>>27 = cTop ++ (bLow ^^^ bLow>>>27)[0..31) (bit analysis, 4 ranges).
5. c*kMix2 = (P2[31..64) + cTop*kMix2 mod 2^33) ++ P2[0..31), P2 shared.
6. Output = d ^^^ d>>>31.
Circuit: shared A0 (64), BLow (3664), CB (64), P2 (3449); per δ ∈ {1,2,3} synth_lo1 (≤1300).
Total 7241 + 3900 = 11141 ≤ 12600.
