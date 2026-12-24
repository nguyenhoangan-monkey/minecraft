# Prover notes: synth_hi3

Idea: V0-differential sharing of the first kMix1 product (representation change: the sum
`(x0 ^^^ v0World δ) + kGolden` is re-expressed by fields of one shared 59-bit sum `S`).
The informal proof is the blueprint's Section 3 (closed; carry identity worked out in h1.b).

Glue plan (this node):
1. Shared stage from Src0 = wordBits X0 ∪ constBits n:
   S = A1 + K1 (adc with cin=false, 295), Plo (xorWord 28), BM = P * kMix1 (mulConst 3664).
2. Per member δ ∈ {1,2,3} from Src0 ∪ Shared: X28 (10), xh (6), XHi (30), AMid (6),
   wz' (1181), BTop (180), mixTail B (3577) = 4990.
3. Pointwise identity e6: mix64 ((x0 ^^^ v0World δ) + kGolden) = mixTail(B) from
   h1 (carry identity), h2 (xorshift split), add_mul, s10, s9, and `rfl` for mix64's unfolding.
4. Combine: comp shared (union of the three members), mono to 21900.

Children: synth_adc, synth_mulConst (verbatim shared with synth_lo3), synth_mixTail,
hi_add_kGolden_split [CRUX], hi_xorshift30_split, getLsbD_add_setWidth_shiftLeft,
setWidth_shiftLeft_mul — unless proved inline.
