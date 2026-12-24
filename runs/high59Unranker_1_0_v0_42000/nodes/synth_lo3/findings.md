# Findings: synth_lo3

## Revision 1 (informal planner)

Established facts (numerically by `scratch/check_lo3.py`, 100,000 samples each; Lean shapes by
`#check` probes in `scratch/probe.lean`):

- **Sharing identity, for every `x0 : u64` and every `δ : BitVec 2` (no hypothesis):**
  `mix64 (x0 ^^^ v0World δ) = d ^^^ (d >>> 31)` with
  `a0 = x0 ^^^ (x0 >>> 30)`, `bLow = (0#6 ++ a0.extractLsb' 0 58) * kMix1`,
  `P2 = (0#33 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31) * kMix2`,
  `bTop = bLow.extractLsb' 58 6 + (a0.extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6`,
  `cTop = bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)` (33 bits),
  `d = (P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31`.
- **`mul_append_split`** (generic, widths 0..11 tested):
  `(H ++ Lo) * K = (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++ ((0#m ++ Lo) * K).extractLsb' 0 s`.
  This one identity replaces the root plan's masks + s9 + s10 for the L stage (and could do
  the same for H3/H4 of `synth_hi3`).
- Bit identities (multiplication-free): `y ^^^ (y >>> 30) = (a0[58..64) ^^^ δ) ++ a0[0..58)`
  for `y = x0 ^^^ v0World δ`; and with `b = bTop ++ bLow[0..58)`,
  `b ^^^ (b >>> 27) = cTop ++ (bLow ^^^ bLow >>> 27)[0..31)`. Split points 58 and 31 are the
  only correct ones (57/32 fail by the bit analysis).
- Costs: shared 64 + 3664 + 64 + 3449 = 7241; per member 1225 (6 + 36 + 30 + 6 + 918 + 165 +
  64); total 10916; stated bounds 7241 + 3·1300 = 11141 ≤ 12600.
- NAF chains verified exactly: kMix1/64, kMix2/64 (root lists), kMix2 mod 2^33 =
  `9,[12,16,22,26,28,32] − 0,[2,4,20,24]`, kMix1 mod 2^6 = `0,[] − 3,[]`.
- Unknown in this environment: `BitVec.getLsbD_ge`, `BitVec.zero_append` (use
  `BitVec.getLsbD_of_ge`; handle `0#m ++ x` via `toNat_append`).

Plan of record: `scratch/blueprint.md` — children `synth_xorWord` (existing), `synth_mulConst`
(root s11 verbatim), `synth_lo1` (per-member sub-circuit, 1300), `mul_append_split`,
`xorShr30_v0World_split`, `xorShr27_append_split`; the sharing identity and the assembly are
proved inline.

## Formal prover (attempt 1)

Proved inline in `proof_scaffold.lean` (kernel-checked, no `bv_decide`/`native_decide`):
- `mul_append_split` (generic widths, `toNat` argument), `xorShr30_v0World_split`,
  `xorShr27_append_split` (bitwise range splits), the sharing identity `hC6`
  (`simp only [mix64]; rw [s5, mul_append_split (m := 6) (s := 58), s6, mul_append_split (m := 33) (s := 31)]`
  works directly, no width-defeq trouble), `hK1`/`hK2` by `decide` (fast), and the full
  assembly c1..c7 with cost bound `norm_num [shiftSumCost]` (11141 ≤ 12600).
- Lean notes: proved sibling lemmas are NOT in the header; cite them by re-declaring the
  exact statement in the subgoal block (done for `synth_xorWord`). Final target inclusion
  needs `exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) δ)).symm` (a `rw` fails on
  the un-beta-reduced lambdas). `synth_mulConst` argument order is `X K p₀ q₀ ps qs hK`.

### Divergence
- Blueprint steps s4, s5, s6 (`[LEMMA]`s) were proved inline as `have`s instead of children —
  they turned out to be 10–30 line proofs, so delegating them would only cost dispatches.
- Subgoals: `synth_xorWord` (existing PROVED node, edge only), `synth_mulConst` (root s11
  verbatim, generic multiply-by-constant gadget; needs a ripple-carry adder construction),
  `synth_lo1` (blueprint s3 verbatim, per-member 1300-gate sub-circuit). Both open children
  are separate, generic circuit results named by the plan of record; neither mentions `mix64`
  or the V0 sharing.
- No `[CRUX]` in the blueprint; the only arithmetic content (`mul_append_split`) and the
  sharing identity are discharged in this node's proof block.
- Decompose gate: 5 compile runs (probe of identities ×4, scaffold ×4), library search done by
  local probes (`#check`/compile); obstacle: the remaining content is circuit construction for
  constant multiplication and adders (`synth_mulConst`, `synth_adc` inside `synth_lo1`), which
  are self-contained gadget lemmas, not part of the sharing argument.
