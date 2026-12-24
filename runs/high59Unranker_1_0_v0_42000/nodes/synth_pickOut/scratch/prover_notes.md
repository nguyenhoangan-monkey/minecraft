# Prover notes: synth_pickOut

Idea: representation change words -> bits (blueprint, all [ELEM]).

1. Bits of candidate c δ = cosetRep c ^^^ v0Target δ, for i < 59:
   - cosetRep: c[i] (i<23), true (i=23,24), c[i-2] (i>=25)   [root's hrep]
   - v0Target: δ0 at 23 and 53, δ1 at 24 and 54, false elsewhere (δ has width 2).
   So bits are c[i] (i<23), !δ0 (23), !δ1 (24), c[51]^^δ0 (53), c[52]^^δ1 (54), c[i-2] otherwise.
   All bits other than 23,24,53,54 are literally bits of C, so they are sources (cost 0).
2. pick3 bits, closed Bool^4 identities checked by `decide`:
   bit0 = (d && (c && (a^^b))) ^^ ((d^^true) && (a ^^ ((a^^true) && ((b^^true) && c))))
   bit1 = (d && ((a&&b) ^^ (c && (a^^b)))) ^^ ((d^^true) && ((a^^true) && ((b^^c) ^^ (b&&c))))
   (truth table in blueprint section 4).
3. Gate trees via Synthesis.binary (xor/and), unshared: D0 = 11 gates, D1 = 13 gates.
   b23 = true ^^ D0 (12), b24 = true ^^ D1 (14), b53 = C51 ^^ D0 (12), b54 = C52 ^^ D1 (14).
   Total 52 <= 80. Union with of_subset (wordBits C) costs 0. mono to target with the
   bit inclusion of step 1.
