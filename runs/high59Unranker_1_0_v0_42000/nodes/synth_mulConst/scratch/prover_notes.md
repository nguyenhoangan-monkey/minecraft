# Prover notes: synth_mulConst

All children of the blueprint are now either proved peers (synth_adc, synth_subWord in §10) or
short; prove everything inline.

Idea: representation change (multiplication by constant = shifted-sum chain), then list induction.

1. `Y <<< p = Y * (1#w <<< p)` (shiftLeft_eq_mul_twoPow, twoPow def).
2. foldl generalization: `foldl (·+Y<<<p) (Y*acc) ps = Y * foldl (·+1<<<p) acc ps`, induction on ps
   generalizing acc, using mul_add.
3. Hence `shiftSum Y p₀ ps = Y * shiftSum 1 p₀ ps`; `X*K = X*(P-Q) = XP - XQ` (mul_sub).
4. Bit identity (p ≤ w, i < w), via Nat: α=a.toNat, η=y.toNat, m=w-p, 2^w=2^m*2^p.
   (y<<<p).toNat = η*2^p % (2^m*2^p) = (η%2^m)*2^p. N := α + (η%2^m)*2^p.
   LHS = testBit (N % 2^w) i = testBit N i.
   i<p: testBit N i = testBit (N%2^p) i = testBit (α%2^p) i = testBit α i.
   i≥p: testBit N i = testBit (N/2^p) (i-p), N/2^p = α/2^p + η%2^m;
        RHS = testBit ((α/2^p%2^m + η%2^m)%2^m) (i-p) = testBit ((α/2^p + η%2^m)%2^m) (i-p)
        = testBit (α/2^p + η%2^m) (i-p) since i-p<m.
5. addShift: p ≥ w → X<<<p = 0, target ⊆ wordBits A. p ≤ w → synth_adc on (A.extractLsb' p m, X.setWidth m, false),
   sources land in wordBits A / wordBits X / constBits; target bits from (4).
6. chain: induction on ps generalizing A with step (5); seed X<<<p₀ bits are bits of X or false.
7. assemble: union of two chains, then synth_subWord, cost matches syntactically.
