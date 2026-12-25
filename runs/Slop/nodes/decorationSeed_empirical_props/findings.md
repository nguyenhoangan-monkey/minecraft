# Findings: decorationSeed_empirical_props

## Revision 1 (informal planning)
1. **Data verified independently.** A fresh Python port of `decorationSeed` (scratch/verify.py) reproduces all 64
   entries of `obsTable` in `Minecraft/Slop.lean` exactly (`obsTable[r] = decorationSeed (seed64 r) 1 0`).
2. **Dual certificate, row-combination form (the form the proof uses).** With bit r of a u64 = `getLsbD r`:
   for all j < 64, `XOR_{r : dualRows[j][r]} obsTable[r] = dualPiv j ^^^ (u62Cert[j] ? twoPow 64 62 : 0)` where
   `dualPiv j = twoPow j (j<62), twoPow 63 (j=62), 0 (j=63)`; `parity(dualRows[j]) = [j=63]`;
   `parity(dualRows[j] &&& 0xffffffff00000000) = u65Cert[j]`. Independent Gaussian elimination: rank 64,
   nullity 2, nonzero null weights 29, 36, 37.
3. **All 7 table facts hold** (0 failures); worst first-witness r for the pair facts is ≤ 41.
4. **Scaffold caveat.** The proof-graph scaffold defines `gf2DotAux`/`gf2InnerProduct` locally and does not import
   `Minecraft.Computability.CircuitIR`, so `gf2Dot_xor_right` etc. are unavailable there; the plan re-proves the
   needed helpers under `obs_*` names. `obsTable`, `dualRows`, `u62Cert`, `u65Cert` must be added to the
   definitions block (copy from `Minecraft/Slop.lean` lines 147–191).
5. **Witnesses for the weight argument** (indices < 62 where the forced mask bit is 1): case (mask62,chi)=(T,F):
   {1,3,7,9,10,15,16}; (F,T): {2,3,4,5,8,9,10}; (T,T): {1,2,4,5,7,8,11}.
