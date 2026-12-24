# Findings: prefix27 (root)

Append-only. Revision 1 of the blueprint, written 2026-12-24.

## Environment facts (checked with `#check` probes against the problem's own imports)
- `Finset.sum` / `Finset.card_filter` / `Fintype.sum_*` are NOT available: the problem imports only
  `Minecraft.Reference`, `Mathlib.Data.FinEnum`, `Mathlib.Data.Fintype.Prod`. Every counting argument has to
  use cardinality lemmas (`Finset.card_equiv`, `card_union_of_disjoint`, `card_product`, `card_image_*`,
  `card_le_card`, `card_le_two`) and `List.sum`/hand-rolled list folds instead of big operators.
- Available core BitVec lemmas (exact shapes in blueprint §3): `getLsbD_add`, `getLsbD_add_add_bool`
  (carry-in form `x + y + setWidth w (ofBool c)`), `carry_succ`, `carry_zero`, `getLsbD_cons`,
  `cons_msb_setWidth`, `msb_cons`, `setWidth_cons`, `setWidth_xor`, `setWidth_add`, `setWidth_mul`,
  `getLsbD_ushiftRight`, `getLsbD_shiftLeft`, `getLsbD_twoPow`, `ushiftRight_xor_distrib`,
  `shiftLeft_xor_distrib`, `eq_of_getLsbD_eq`, `toNat_setWidth`, `toNat_add`, `toNat_ushiftRight`.
  `Bool.atLeastTwo a b c` unfolds to `a && b || a && c || b && c`, syntactically the problem's `carryOut`.
- No `BitVec.and_xor_distrib_*` lemma under the names tried; use `ext` + `Bool.and_xor_distrib_right`.
- `lean_search_tool_bin` returned HTTP 500 on every query in this session; names were settled by probes.

## Mathematical facts established (numerically, scripts in scratch/)
- Bits 27..29 of `kGolden` are `111`; `G mod 2^30 = G mod 2^27 + 7*2^27`. Hence carry27 = 1 forces carry30 = 1.
- 64-bit -> 27-bit reduction (step s4): the seed prefix image equals the image of
  `prefixMap xl xh c = (xl ^ xh, (xl + Gl) ^ (xh + Gh + c))` over 27-bit `xl, xh` and `c` with
  `c = 1 or carry27(xl, Gl) = 0`. Witness seed for the converse: `x = xl + 2^27 c + 2^30 xh`, `s = x ^ S`.
- The paper automaton is the subset construction of that 27-bit adder pair: with
  `R_g = carryRunFrom {(0, g)}`, `t ∈ R_g(a, A, n)` iff some `xl, xh` reproduce the low `n` bits with
  carries `t` at bit `n` (verified on ~12k random instances, both directions).
- `carryRun = R_false ∪ R_true`; paper acceptance = `R_false ∪ R_true` nonempty; occurrence =
  `R_true` nonempty or `(false, _) ∈ R_false`.
- Pair-state DP `(R_false, R_true)`: at most 9 reachable states per level (30 over all levels); at level 27
  the counts give 42235816407968 (paper) and 32093389114384 (exact). One of the two components is always
  empty from level 1 on.
- Example of the overcount: `(a, A) = (0x6f09523, 0x6af2251)` is paper-accepted (`R_false = {(1,0)}`,
  `R_true = ∅`) and has 0 valid but 512 invalid (k30 = 0, k27 = 1) preimages - confirmed exhaustively.
- Observation certificate: the kernel of `(d, D) ↦ observe(J d, J D)` projects onto the low 10+10 bits
  as `{0, (1, 1)}` (bit 0 of d together with bit 0 of D). Explicit parity masks for the other 19
  functionals are in blueprint step s13; verified on all 128 unit vectors and 100000 random inputs. The
  bound 2 in ExampleLowBitsPinned is attained.
- Inverses: `kMix1⁻¹ = 0x96DE1B173F119089`, `kMix2⁻¹ = 0x319642B2D24D8EC3` mod 2^64.
- The xorShift-27 propagation lemma holds for every `r` (no `r ≤ 37` bound needed); the bound in
  LowBitPropagation is harmless.
- Literature: the note is the user's own; a web search found no published source for the carry automaton.

## Formal prover (phase `formal`), 2026-12-24

### Outcome
`prefix27` is proved directly in `proof_scaffold.lean`: the `-- [START_SUBGOALS]` block is empty. The
§3.0 definitions of the blueprint are hoisted verbatim into `-- [START_DEFINITIONS]` (with a `--`
comment instead of a docstring on `carryRunFrom`, because the immutable header ends in a dangling
docstring). Axioms: propext, Classical.choice, Quot.sound only; kernel computation is `decide +kernel`.

### Mathematical strategy (as in the blueprint)
Reduce the 64-bit seed prefix to a pair of 27-bit adders (s4), identify the paper automaton with the
subset construction of those adders (s5/s6), count accepted pairs through a dynamic program over the
pair-state automaton (s8/s9), and get the example bounds from a GF(2)-linear decoder certificate
(s13) plus the low-bit propagation (s1-s3) and a product-cardinality argument (s15).

### Divergence
Every blueprint `[LEMMA]` step (s1, s2, s4, s5, s8, s9, s13, s15) is proved as a named `have` inside
`-- [START_PROOF]` instead of being spawned as a child; the `[ELEM]` steps are the glue between them.
The blueprint marks no `[CRUX]`; its difficulty was spread over s4 (carry-chain reduction), s5
(subset-construction invariant) and s8 (DP counting), and all three are discharged in this file:
- s4 `seedPrefix_image_eq`: bitwise carry-chain identity for `kGolden` (`hK`), not `toNat`+`omega`
  (the numeric route timed out at 550 s).
- s5 `mem_carryRunFrom_iff` / `mem_run27`: induction on `n` generalizing the carry pair, with carry
  locality and single-bit replacement lemmas.
- s8 `card_filter_autRun`: induction on `N` for all predicates `P`; weighted-count identities for
  `addEntry`/`dpStep`, the run of a `BitVec.cons` pair, a `Bool × Y` card split, and
  `Finset.card_nbij'` with `msb`/`setWidth` against `cons`.
- s13 `decode_observe`: linearity of `observe` and `decode`, a "linear map vanishing on unit vectors is
  zero" lemma by induction on `setWidth n`, and the 4 × 64 unit-vector checks by `decide +kernel`
  (about 45 s of kernel time).
- s9 `dpTable_pair_values` is a single `decide +kernel` (about 5 s).

### Lean facts worth knowing for this tree
- Elaboration pitfall: `elabAppArgs` and `linter.constructorNameAsVariable` whnf binder types at
  default transparency, which evaluates concrete Finsets. A named hypothesis or elaborated term of type
  `t ∈ carryRunFrom _ _ _ 27` (recursion depth > 512) or `p ∈ Finset.univ` over `BitVec 27 × BitVec 27`,
  `u64 × u64` or a product Finset blows up (max recursion or heartbeats); `cases`/`obtain` with such a
  goal also fail. Workaround: keep these memberships only in goals and in `simp`/`rw` lemmas
  (`mem_run27` is an iff used as a simp lemma), and `simp` the goal before `rintro`/`obtain`.
  Memberships at a variable level `n` or over plain `u64` are harmless.
- `rw [BitVec.xor_zero]` does not match `x ^^^ 0` with an `OfNat` literal; prove the instance with
  `simp` first.
- `omega` ignores a hypothesis like `false = true ∨ P`; use `resolve_left`.
- `Finset.card_union_of_disjoint` on `Finset (Bool × Y)` needs `[DecidableEq Y]`; `Finset.map` with an
  explicit embedding does not simp cleanly, use `image` plus `card_image_of_injective`.
