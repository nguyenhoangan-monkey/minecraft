# Prover notes: synth_lo1

Idea: straight-line evaluation. The target body is a composition of seven word operations;
synthesize each by a generic gadget and accumulate with `Synthesis.comp` (`step`).

Words (pointwise in x):
AH = A0[58..64) ^ δ          (xorConst, 6)
U  = AH * kMix1 mod 2^6       (mulConst, 1 - 2^3 = 57 mod 64; cost 0+0+36)
BT = BLow[58..64) + U         (adc, cin = false; 30)
CM = BLow[31..37) ^ BT        (xor, 6)
CT = BT ++ BLow[37..58) ++ CM (pure wiring)
WZ = CT * kMix2 mod 2^33      (mulConst, chains [9;12,16,22,26,28,32] - [0;2,4,20,24]; 310+410+198 = 918)
DT = P2[31..64) + WZ          (adc; 165)
D  = DT ++ P2[0..31)          (wiring)
OUT = D ^ (D >>> 31)          (xor, 64)
Total 1225 <= 1300.

Bit sources: CT bit i: i<6 -> CM i; 6<=i<27 -> BLow (37+(i-6)); else BT (i-27).
D bit i: i<31 -> P2 i; else DT (i-31). (D>>>31) bit i = D (31+i) = DT i for all i (false past 33).
adc carry-in: ofBool false = 0, so a + b + 0 = a + b.
Constants hK3, hK4 are closed BitVec equalities, `decide`.
Final: after substituting the word equations, the target body is OUT by zeta/beta.
