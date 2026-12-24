# Findings: synth_hi3

## Revision 1 (informal planner)

Established facts, each checked by `scratch/check_hi.py` or a `#check` probe (`scratch/probe*.lean`).

- **Design fits:** shared stage 3987 (S 295, Plo 28, BM 3664), per member 4990
  (X28 10, xh 6, XHi 30, AMid 6, wz' 1181, BTop 180, mixTail 3577), total 18957 ≤ 21900.
  Without sharing the first `kMix1` product: 23,067 > 21900, so sharing is necessary.
- **Whole design is exact** for pinned `x0` and `δ ∈ {1,2,3}`: `((X ^^^ X>>>30)·kMix1) = B` and
  `H = mix64 X` on 60,000 random samples and 21 edge cases.
- **Carry identity (h1)** holds with `S = (x0[30..57] ++ 1#2 ++ x0[0..27]).setWidth 59 +
  (kGolden.setWidth 58).setWidth 59`; it FAILS for `δ = 0` (192/4000) and for unpinned `x0`
  (2000/2000). Arithmetic: `kGolden = 39·2^58 + 148760293·2^30 + 3·2^28 + 256539669`; with
  `T = l + gL`, `S = (m + gMid + 1)·2^30 + T`, and the 2-bit field `d − 1 + c₀ ≤ 3` never wraps.
- **xorshift split (h2)** holds in free `S : BitVec 59`, `X28 : BitVec 2`, `XHi : BitVec 6`
  (50,000 samples); supports of `P` and `Q` are disjoint, so `P + Q = P ||| Q`
  (`BitVec.add_eq_or_of_and_eq_zero`).
- `mix64 y` is definitionally `mixTail ((y ^^^ y >>> 30) * kMix1)` (`rfl` accepted in a `#check`).
- `hK` constants exact: kMix1/64 (0;[11,16,18,24,29,32,43,46] − 3;[6,9,13,21,26,34,36,39,51,53,55,62]),
  kMix1/36 = 0xd1ce4e5b9 (0;[11,16,18,24,29,32] − 3;[6,9,13,21,26,34]),
  kMix2/64 (9;[12,16,22,26,28,41,43,46,52,56,58,60,63] − 0;[2,4,20,24,32,34,38,54]).
- `++` is `infixl:65` (same as `+`), binds tighter than `^^^`; parenthesise appends.
- `BitVec.getLsbD_ge` does not exist; use `BitVec.getLsbD_of_ge`.

Plan of record: `scratch/blueprint.md` (children: s6 synth_adc, s9, s10, s11 synth_mulConst —
verbatim parent statements; h1 hi_add_kGolden_split [CRUX]; h2 hi_xorshift30_split;
h3 synth_mixTail; cites proved synth_xorWord, synth_xorConstWord).

## Formal prover (attempt 2)

Kernel-checked in `proof_scaffold.lean` (no `bv_decide`, no `native_decide`), as `have`s in the
proof block:
- **h1 [CRUX] `hi_add_kGolden_split`**, proved inline in two parts: `v0World_fields` (bitwise range
  split; uses `hpin` through `x0[28] = x0[29] = false`) and `kGolden_carry` (toNat). The trick
  that made `omega` work: name the two carries first,
  `L + gL = c0·2^28 + t` and `M + gMid + 1 = s58·2^28 + u`, then prove
  `S.toNat = s58·2^58 + u·2^30 + c0·2^28 + t` and the four fields of `S` (`% 2^28`,
  `/2^28 % 4`, `/2^30 % 2^28`, `/2^58 % 2`) one `omega` each, and only then the final `omega`.
  A single `omega` on the fully unfolded goal FAILS (incomplete: no dark/grey shadows).
  Also: `simp only [kGolden, BitVec.toNat_ofNat]` and `revert δ; decide` on `BitVec 2` made the
  file time out (>300 s); use `kGolden.toNat = 11400714819323198485 := rfl` and an `omega`
  case split on `δ.toNat` instead.
- h2 `hi_xorshift30_split` (via `BitVec.add_eq_or_of_and_eq_zero` + range splits), s9
  `getLsbD_add_setWidth_shiftLeft` and s10 `setWidth_shiftLeft_mul` (generic widths, `Nat`
  lemmas `Nat.testBit_mod_two_pow`, `Nat.testBit_div_two_pow`, `Nat.mod_mul_right_div_self`,
  `Nat.mul_mod_mul_right`), h3 `mixTail` (xorWord 64 + mulConst kMix2 3449 + xorWord 64; the
  kMix2 `hK` closes by `decide`), and the full e1–e7 assembly (18957 ≤ 21900).

### Divergence
- Blueprint `[LEMMA]` steps h2, s9, s10, h3 and the `[CRUX]` h1 were proved inline instead of
  becoming children: each turned out to be 10–40 lines. **The `[CRUX]` lives in the proof block:
  `v0World_fields` + `kGolden_carry`, combined as `hi_add_kGolden_split`.**
- Remaining subgoal block: `synth_xorWord`, `synth_xorConstWord` (PROVED nodes, edges only) and
  `synth_adc`, `synth_mulConst` (existing open nodes, statements copied verbatim from
  `get_accessible_nodes`; shared with `synth_lo3`/`synth_matchBit`). No new node is created.
- Decompose gate: many compile runs (identity probes t0–t4, full scaffold ×2); library search
  by local `#check`/compile probes (online search down). Obstacle: what is left is the generic
  circuit construction for a ripple-carry adder and a constant multiplier, which already exist
  as separate nodes in the tree; re-proving them here would duplicate those nodes.
