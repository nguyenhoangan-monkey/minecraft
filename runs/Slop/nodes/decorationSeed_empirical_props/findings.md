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

## Formal proof (prover, direct)
- **Proved directly; no subgoals.** All four blueprint children (`obsTable_eq`, `obsTable_lin_indep`,
  `obsTable_bit_facts`, `obsTable_pair_facts`) are discharged inline as `have`s in one theorem; verified with axioms
  `propext, Classical.choice, Quot.sound` only.
- **Divergence:** blueprint steps s2–s5 (marked [LEMMA]/[CRUX]) were not split out, because every closed check
  (`hTab`, T1–T4, P1–P3, C1–C3) passes `decide +kernel` (with `maxRecDepth 100000`) inside the single declaration
  within the heartbeat budget. The [CRUX] (`lin_indep`) lives in the `lin_indep` bullet of `-- [START_PROOF]`:
  sum-swap `swap` (induction on k with an 8-variable Bool tautology `taut`), certificate `key`, then the
  `(mask[62], chi)` weight case split via `hweight`.
- Lean gotchas met: `simp` on `setWidth 5 (x ^^^ 16#64)` normalises to `16#5`, so use `simp only [getLsbD_setWidth,
  getLsbD_xor]`; `simp only [gf2DotAux]` unfolds `gf2DotAux 64` completely, so state the one-step unfold by `show`;
  `(0 : u64)` is not syntactically `0#64` for `BitVec.getLsbD_zero`; `simp` turns `getLsbD` into `x[i]` in card
  filters, breaking `omega` atom matching — use `simp only [Bool.toNat_true]`.
