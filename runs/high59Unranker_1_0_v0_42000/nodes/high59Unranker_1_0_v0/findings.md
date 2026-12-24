# Findings: high59Unranker_1_0_v0

## Revision 1 (informal planner, dispatch #2)

Established facts. Each was checked numerically by the scripts in `scratch/` or by a `#check`
probe.

- **Reduction.** The goal is exactly `high59Unranker_of_twoOfFour` (public, in TwoOfFour.lean)
  applied to a circuit for `twoOfFour` of cost ≤ 42000. `NoV0Triple` is only passed through.
- **Feasibility of the budget.** A bit-sliced gate-level simulation of the planned circuit
  (`scratch/gate_sim.py`) uses **35,457** XOR/AND/const gates. Its output equals `twoOfFour`
  on 64/64 samples (half from real worlds). Per stage: L 10,902; H 18,980; three match
  tests 1,816 each; mux 24; glue 103.
- **Sharing is necessary.** Under the planned gadget costs:
  - Without the `V₀` sharing of the first `mix64` (L), the total is 46,643 > 42,000.
  - With plain binary (not NAF) constant multipliers, it is 43,962 > 42,000.
  - Without H sharing it is about 39.7k, which fits 42,000 but leaves little slack.
- **Sharing identities**, verified on tens of thousands of random samples:
  - L sharing holds for every `x0` and every `δ`.
  - H sharing (carry into bit 30) needs both `x0[28..29] = 0` and `δ ≠ 0`. It fails for
    `δ = 2, 3` with unpinned bits and for `δ = 0` (85/2000) even when pinned.
- **Consistency identity:** for all `o` and `x`,
  `consistent o x = (multHi59 (mix64 s) (mix64 (s + kGolden)) == x ^^^ o.extractLsb' 5 59)`
  with `s = worldOf o x ^^^ kSilver`. Verified on 8000 samples, 4000 of them positive.
- **NAF constants.** These P/Q position lists are exact:
  - `kMix1`, w=64: P = [0,11,16,18,24,29,32,43,46], Q = [3,6,9,13,21,26,34,36,39,51,53,55,62]
  - `kMix2`, w=64: P = [9,12,16,22,26,28,41,43,46,52,56,58,60,63], Q = [0,2,4,20,24,32,34,38,54]
  - `kMix2` mod 2^33 and `kMix1` mod 2^36: the prefixes of these lists below the width
  - `kMix1` mod 2^6 = 0x39: P = [0], Q = [3]
- **Visibility.**
  - `worldOf_high59` and `low5_1_0` are module-private: `#check` reports unknown identifier.
  - `mixedParityNormMultipliers` and `multAHi59` are `public def` without `@[expose]`, so
    they are likely opaque.
  - Prove consistency from the `@[expose]` `Reference.lean` definitions instead.
- **Tooling.** `lean_search_tool_bin`'s leansearch backend returned HTTP 500 this round;
  loogle exact-name lookups worked.

Plan of record: `scratch/blueprint.md` (16 child lemmas, Cslib `Synthesis gf2Interp`
calculus, word gadgets, V₀ sharing).

## Formal prover, dispatch #3 (phase `formal`)

### Established in Lean (all in the submitted `proof_scaffold.lean`, compiled with target name)
- **s1 bridge**: `def gf2ToLUTProgram` (in START_DEFINITIONS) + two inductions on `Program`
  (`Program.eval.eq_2`, `Program.cost_gate`); `eval` agrees and LUT cost = gate count.
- **s2 decoders**: `obsOf/cosetOf/selOf (inputWires [2^57,2] o g)` = `o / guessCoset g /
  guessSel g` via `getLsbD_ofFnLE` + `inputWires_castAdd/guessCoset/guessSel`.
- **s3 `fastTwoOfFour = twoOfFour`**, with no `bv_decide` of mine:
  - `pick p t = pick3 (p 1) (p 2) (p 3) t` by `List.filter_congr`;
  - `(nextLongJ.run (lo, hi)).1 = signExtend(hi32) <<< 32 + signExtend(lo32)` is `rfl`;
    `decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w` by `rfl` + `simp`;
  - blueprint (iv) (bits 1..59 of `nextLongJ ||| 1` = `multHi59` formula): `toNat` normal form
    (`toNat_signExtend`, `toNat_append` + `Nat.shiftLeft_add_eq_or_of_lt`, `toNat_sub`, …) then
    `split_ifs <;> simp_all <;> omega`. `bv_omega` alone FAILS on it.
  - blueprint (v) (low five bits always agree): bitwise, using `worldOf_getLsbD_low`.
  - link to `matchBit`: `worldOf_candidate` + xor assoc/comm.
- **s16 assembly** (proved inline): chain of `Synthesis.comp` steps, 2 + 64 + 12600 + 21900 +
  59 + 3·59 + 3·2150 + 80 = 41332 ≤ 42000. Bits of `obsOf`, `cosetOf`, `cosetRep (cosetOf x)`,
  the raw world word, and `O[5..63]` are shown to be input wires or the constant `true`.
  `X0 = rawW ^^^ (kSilver ^^^ 16#64)` proved bitwise. `hpin` comes from `cosetRep_x0_pinned`.
- **s17 root glue**: `exists_circuit_outputs` → bridge → `high59Unranker_of_twoOfFour`.

### Axiom facts (important for every node in this tree)
- The imported TwoOfFour lemmas (`high59Unranker_of_twoOfFour` via `candidate_inj`,
  `candidate_cosetIndex`, `worldOf_high59`, `worldOf_decorationSeed`; also `cosetRep_x0_pinned`,
  `worldOf_candidate`, `worldOf_getLsbD_low`) carry `*._native.bv_decide.ax_*` axioms. Any
  proof of the root through `high59Unranker_of_twoOfFour` inherits them.
- In this environment `bv_decide` that reaches the SAT stage ALSO emits a `_native` axiom
  (checked: a 64-bit Bool identity gave `test_bits._native.bv_decide.ax_1_5`). Goals that
  `bv_decide`'s preprocessing closes (e.g. `x ^^^ x = 0`) do not.
- `lean_verifier_tool_bin` reports `is_valid: true` even for `native_decide`; it does not
  police axioms. **`state_manager_bin submit` DOES: submission #1 was rejected for exactly the
  imported `_native.bv_decide` axioms above (sorryAx from subgoals was accepted).**
- **Consequence for the whole tree: no `bv_decide` that reaches the SAT stage, and no citing of
  any `bv_decide`-proved project lemma** (`high59Unranker_of_twoOfFour`, `twoOfFour_covers_iff`,
  `cosetRep_x0_pinned`, `worldOf_candidate`, `worldOf_getLsbD_low`, `worldOf_high59`, …).
  The blueprint's `bv_decide` steps (L1, L4, H1, H2, CI (iv)/(v)) must be done by bitwise
  `BitVec.eq_of_getLsbD_eq` + `simp only [getLsbD_*]` + case splits on index ranges, or by
  `BitVec.eq_of_toNat_eq` + `toNat_*` normal form + `omega` (see `hJbits` in the root proof for
  a worked 64-bit example with signExtend/append/sub). Concrete constant bits: `by decide`
  (e.g. `kSilver.getLsbD 28 = true := by decide`, `∀ i < 5, Nat.testBit 16 i = … := by decide`).
- The root now re-proves, kernel-checked: `cosetRep` bit formula (`hrep`), low five world bits
  (`hlow5`), `worldOf_candidate` (`hcand`), `cosetRep_x0_pinned` (`hpin`), and the coverage
  argument replacing `high59Unranker_of_twoOfFour` (`hsurj`, `hworld`, `hpc`, `hguess`).
- The header's dangling docstring attaches to the first declaration of START_DEFINITIONS, so
  that declaration must not carry its own `/-- -/` docstring (parse error otherwise).

### Decomposition (submitted)
**Mathematical strategy.** Representation change (unranker statement → word-level
`Synthesis gf2Interp` bound for `fastTwoOfFour`), then the V₀-differential shared circuit of the
blueprint. Root proves s1, s2, s3, s16, s17; the children are exactly s16's six dependencies.

**Proposed lemmas (statements verbatim from blueprint):** `synth_xorWord` (s4),
`synth_xorConstWord` (s5), `synth_lo3` (s12), `synth_hi3` (s13, [CRUX]), `synth_matchBit`
(s14), `synth_pickOut` (s15).

**Integration.** s5 builds `X0` (64) and the three targets (3·59); s4 builds the target base
(59); s12/s13 the shared `mix64` stages; s14 three times (with `T = candidate C δ ^^^ O[5..63]`,
target `{fun x => matchBit (obsOf x) (cosetOf x) δ}` by defeq); s15 the output, which is
`fastTwoOfFour` by defeq.

**Divergence.**
- s1, s2, s3 and the s16 assembly are proved in the root instead of being delegated, so the
  root's children are s16's dependencies (one level flattened). Every child is a bounded
  sub-circuit or a one-line-per-bit gadget, massively easier than the root.
- s6–s11 are not declared here: only s12/s13/s14 use them. Each of those children should
  declare them with the blueprint statements verbatim (chain rule; same statement → same node).
- **The [CRUX] (s13, shared H stage, needs `x0[28..29] = 0` and `δ ∈ {1,2,3}`) is carried by
  the child `synth_hi3`, unchanged.** Its `hpin` is discharged in the root by
  `cosetRep_x0_pinned`.
- s3 (iv)/(v) are proved without `bv_decide` (see above), unlike the blueprint's suggestion.
- s17 no longer cites `high59Unranker_of_twoOfFour` (its axioms are rejected); the root unfolds
  `High59Unranker` with `rs = [2^57, 2]` and re-proves the coverage direction inline.

**Decompose gate.** 11 verifier runs on genuine attempts (drafts, s3 pieces, assembly, (iv)
without bv_decide); 2 searches (leansearch HTTP 500, loogle Mathlib-only). Obstacle: what
remains is six independent circuit constructions — two of them (12.6k and 21.9k gates) each
need ~6 further gadget/algebra lemmas (adders, NAF constant multipliers, shifted-add and
high-window identities, the carry identity) — too large for one file; the root's own content
is fully proved.
