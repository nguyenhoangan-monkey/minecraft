# Prover notes: decorationSeed_empirical_props

The informal proof is blueprint rev 1 (scratch/blueprint.md), which I audited and accept:

1. obsTable_eq: 64 closed evaluations of decorationSeed, kernel decide.
2. low bits: decorationSeed_xor_mask_setWidth at k = 0 gives setWidth 5 (o ^^^ 16) = setWidth 5 w,
   so o[j] = w[j] for j<4 and o[4] = !w[4] (16 has only bit 4 set among bits 0..4; mask = 16*1+16*0 = 16).
3. lin_indep: dual certificate. For each dual row d = dualRows[j], summing the row hypotheses
   (E_r ^^ c1 ^^ chi*h_r = 0) weighted by d[r] gives
   <mask, XOR_r d[r] O_r> ^^ c1*parity(d) ^^ chi*parity(d & vHi) = 0  (sum-swap, induction over r).
   Certificates C1-C3 (checked by kernel) evaluate the three terms, giving
   mask[piv j] = u62[j]*mask[62] ^^ u65[j]*chi (plus c1 equation at j=63).
   If (mask[62], chi) = (0,0): mask = 0 and c1 = 0. Otherwise mask agrees with u62, u65 or u62^u65 on
   bits < 62, each of which has >= 7 set bits below 62 (explicit witnesses), so card >= 7 > 6. Contradiction.
4. Table facts: closed decidable statements about obsTable, then transfer by obsTable_eq and the
   seed64 normalisations (seed64 r = ofNat r for r<32, allOnes ^^^ ofNat (r-32) otherwise).

All case analysis is finite and closed; every Bool identity is decided.
