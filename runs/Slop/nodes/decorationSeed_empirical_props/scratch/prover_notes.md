# Prover notes: decorationSeed_empirical_props

Informal proof = blueprint rev 1 (scratch/blueprint.md), audited and accepted. Idea: representation change
(replace the function o by its 64-entry table, kernel-checked) + a dual-basis certificate for linear independence.

1. Table: `decorationObs 1 0 (seed64 r) = obsTable[r]` for all 64 r — closed kernel computation.
2. Low bits: `decorationSeed_xor_mask_setWidth w 1 0 (k := 0)` gives `setWidth 5 (o ^^^ 16) = setWidth 5 w`;
   bit j of 16 is [j = 4] for j < 5, hence o[j] = w[j] (j < 4) and o[4] = !w[4].
3. lin_indep. Row hypothesis E_r ^^ c1 ^^ chi*h_r = 0, E_r = <mask, O_r>, h_r = [32 ≤ r].
   Sum swap (induction on k ≤ 64): for any d,
   <mask, XOR_{r<k, d[r]} O_r> ^^ c1*<d,1>_k ^^ chi*<d,vHi>_k = 0
   (step adds D*(E_k ^^ c1 ^^ chi*h_k) = D*0; 8-variable Bool tautology).
   Certificates C1–C3 (closed, kernel): for d = dualRows[j], rowComb = dualPiv j ^^^ u62[j]*e62,
   <d,1> = [j=63], <d,vHi> = u65[j]. Hence
   mask[t] = u62[t]*mask62 ^^ chi*u65[t] (t<62), mask63 = u62[62]*mask62 ^^ chi*u65[62],
   c1 = u62[63]*mask62 ^^ chi*u65[63].
   Case (mask62, chi): (0,0) ⇒ mask = 0, c1 = 0. Otherwise mask agrees below 62 with u62, u65, or u62^u65,
   each of which has ≥ 7 bits set below 62 (closed check), so popcount(mask) ≥ 7 > 6, contradiction.
4. Seven table facts: closed decidable statements about obsTable; transferred by step 1 plus
   seed64 r = ofNat r (r<32), allOnes ^^^ ofNat (r-32) (r ≥ 32).
All cases closed; no handwaving.
