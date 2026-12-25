# Findings: decoration_seed_1_1_3_2pow58_impossible

Numerical facts for a four-layer `(1, 1)` proof. Independent checks are in
`runs/Slop2/scratch/verify_empirical.py`.

## Low five bits

`16 * 1 + 16 * 1 = 32 ≡ 0 (mod 32)`, so
`decorationSeed_xor_mask_setWidth` at `k = 0` gives

```
(decorationObs 1 1 w).getLsbD j = w.getLsbD j    for every j < 5.
```

Bits `0..4` are free observation wires. The `(1, 0)` facts `low_lt4` and
`low_eq4` do not apply.

## 64-seed table

Use the same seeds as `Example_1_0`:

```
seed64 r = if r < 32 then r else allOnes ^^^ (r - 32)
```

`decorationObs 1 1 (seed64 r)` for `r = 0, ..., 63`:

```
0xa7b093feab808800, 0x85f052765e32b1c1, 0xff4313730d9dcc62, 0x736ccb7d7e8c6843,
0x2e6a36b6793d3444, 0x091f2922fdff7f85, 0xdc7e808089bf2326, 0x4374c503d90300e7,
0x36b962794f64c488, 0xbe946b917436a709, 0xa0437bb400f8106a, 0x01e793f8011880ab,
0xc911bc4a6b27370c, 0xc56dd6371458f08d, 0x5e8c79d871d5c9ce, 0x0e407956f71fad4f,
0x59de1881162451f0, 0xc8f0f26a1f03fe71, 0xfa640f7194df72f2, 0xca11a811d11d6f53,
0x424e9d2193efe074, 0x3f8008200984dcd5, 0xf2964b94f96d1096, 0x6a848e6b4a16eb97,
0x75865ae21d468258, 0x5a866b6fe41f3099, 0x86d80a8b1ca8de5a, 0x06b295b2357f131b,
0xd789af144512dfbc, 0x9899503d364de9bd, 0x8a379409942efade, 0xfe791cea328539bf,
0x047c8f328c29847f, 0x7c9a31040fd6ef9e, 0xc2d175876a55ff3d, 0x9b481da7e8f78e1c,
0x465cff9cecc7b0bb, 0x05abec49f791e7da, 0x4f805b8075a0e3d9, 0xb991f682c5371918,
0x6f5e0941f1ba3337, 0x8a7a0566e34fb376, 0xaa49a43528f8e055, 0x483efee328fcce74,
0x27bd9e28200d5993, 0x4d64ec363ca0df32, 0x5c8c3796a6f2c871, 0xc02643747a280a70,
0x748a3353a0d8be8f, 0x1d14c2dd2a858b2e, 0x4329c50e47b906cd, 0x5d3120b7d592cacc,
0x41e9c91fa9007fab, 0x2c5e65e3a8a51cca, 0xef242f8fe5b3db49, 0xda0f97327e675988,
0x9e80149f0cc32287, 0xc938f0824f0c84a6, 0xe959d6ac40814c05, 0x2eb31e808e0f8404,
0x06ab6ce64afa1c23, 0xa62bc97d417672e2, 0xa97ffd06835b10e1, 0xaeb59e2ee1f8a540
```

On this table, bits `0..4` of the observation match bits `0..4` of the seed.

## Dual-basis certificate

The 64 observation columns on `seed64` have GF(2) rank 64. Dual rows
`dualRows[i]` satisfy `⟨dualRows[i], obsColumn k⟩ = δ_{ik}`:

```
0xba52f6a28a82a2a8, 0xef602b6b412691f0, 0xd3df82cb98ca8530, 0x7b7a1590293ff150,
0x174c4f98e955fb79, 0x4049e743876b188c, 0xce82eb7e62947ae6, 0xe03cdd22ba9808d3,
0x9c39c030a3479a71, 0xba2f16a631180685, 0x57d29982df8f2363, 0x8e66277318101a21,
0x1619bc32511c61cb, 0x469729814df8d6c1, 0x1900e525507db034, 0x772b61fff9ecc55f,
0xc4c10c14fab8ecda, 0x4b6c678f06a3837f, 0xd7624c22531386b8, 0x2c8b72b8317a8c8e,
0x75bee269aaff69ce, 0x56a83c9aac909e1c, 0x695c44fde5ee6609, 0x65f890fcf84f8d76,
0x1d7edc95ef6f7551, 0x4860f5b21d78c3fa, 0xb5934bca19bc2a94, 0xb97c140f10b3afdc,
0xd2a75fc1ca151be2, 0x7822c9b0e40bc4e0, 0x323bae3c0a9810f0, 0x6a6c21dd4f1cc436,
0xaea71b72d9e039f9, 0x2ce3215333c5d367, 0x47ab549142facfd0, 0xe7dbb3c93f61d11c,
0xe2c268b9d44d658c, 0x9d6d5341c9f9f1e0, 0xd52ba30bd7d60299, 0x5d1bb42cc37c4517,
0xe92161a37208a570, 0x336eaf092893f805, 0xc664da5086e1beff, 0xb33d07a4560cd89d,
0x40323f7914d01d50, 0x077ca57f72fdc6c2, 0x870476b3662d592a, 0x95ac5803458b5b4a,
0x6fe3780bd4867b27, 0x11a063f389c7c2c5, 0xb4d59f43561c35c2, 0x8b39719bf4053f8f,
0xefab0f4b94d6e464, 0x768f87ba0373f06f, 0x5594bc7d1f500342, 0x65418b74e41edeff,
0x2e04dd4d9cb1377a, 0x2a0677fb6dc95a0a, 0x062246c7bab9bd73, 0xebc6e2c5e235f619,
0xfacdd8e4d561a3a0, 0xbf5b96314fdd204d, 0x8a8b532792a41ad7, 0x575a39f46b277434
```

The unique observation masks for the constant and high-half columns are:

| target | mask | weight |
| --- | --- | ---: |
| `allOnes` | `0x3f5b2c08dc204ae4` | 28 |
| `v_hi = 0xffffffff00000000` | `0x7128f21c65f8eef5` | 35 |
| `allOnes ^^^ v_hi` | `0x4e73de14b9d8a411` | 31 |

A combination of at most 6 observation bits therefore cannot equal `0`,
`allOnes`, `v_hi`, or `allOnes ^^^ v_hi`. For every pair `a, b`, the mask of
`(v_a ∧ v_b) ⊕ v_hi` has weight at least 18.

`(1, 0)` has observation rank 63, so its dual certificate needs the extra
columns `1` and `v_hi`. At `(1, 1)` the observation matrix is already
invertible.

## Table facts, with the high half starting at bit 5

These hold on the 64-seed table:

- every observation bit is set on some seed in `0..31`;
- every observation bit is clear on some seed `0xffffffffffffffe0 | k`,
  `k < 32`;
- for every pair of observation bits `l, i`, some test seed has
  `o_l ⊕ [r ≥ 32] = 1` and `o_i = 0`;
- for every pair `i, j`, some seed in `0..31` has both observation bits set;
- every pair of distinct observation bits realises all four Boolean patterns
  on the lower 32 seeds and on the upper 32 seeds.

These `(1, 0)` facts fail at `(1, 1)`, and only for bit 4:

- some observation bit is set on seeds `0..15`;
- some observation bit is clear on `allOnes ^^^ r` for `r < 16`;
- some observation bit is clear on seeds `16..31`.

On those three families bit 4 of the seed is constant, and `o_4 = w_4`.

## Mixed-radix

`rs.prod ≤ 2 ^ 58` does not imply `digitWidth rs ≤ 58`. The usable lemmas
are the same as in the rewritten `(1, 0)` proof:

- `rs.prod = 2 ^ M` implies `digitWidth rs = M`;
- if `M` encoded bits are forced to `1` and `rs.prod ≤ 2 ^ (M + 1)`, then
  either `digitWidth rs ≤ M + 1` or every bit outside that set is `0`.

A full all-ones fiber classification is optional. Use it only if a surviving
`|S_guess| = 56` regime needs the extra active bits.


## Additional Verified Findings for Full 4-Layer `(1, 1)` Proof (Revision 1)

Independent verification scripts are in `scratch/verify_all_props.py`,
`scratch/verify_triples_and_3gate.py`, and `scratch/adversarial_check.py`.

### 1. Full-Rank Dual-Basis 7-Bit Witnesses

Because the 64×64 observation matrix on `seed64` has full GF(2) rank 64,
`obsRowCombAux dualRows[j] 0 obsTable.toList 0#64 = BitVec.twoPow 64 j.val` for
every `j : Fin 64` (no `j = 62`/`63` special cases). Each of the three nonzero
target masks has weight ≥ 28; explicit 7-bit witnesses suffice for weight-≤6
linear independence:

- `onesMask = 0x3f5b2c08dc204ae4#64` (weight 28): set bits `{2, 5, 6, 7, 9, 11, 14}`.
- `vHiMask  = 0x7128f21c65f8eef5#64` (weight 35): set bits `{0, 2, 4, 5, 6, 7, 9}`.
- `xorMask  = 0x4e73de14b9d8a411#64` (weight 31): set bits `{0, 4, 10, 13, 15, 19, 20}`.

### 2. Three-Gate Obs-Only Exclusion (`S_obs ⊆ {0, 1, 2, 3, 4}`)

Unlike `(1, 0)`, bits `0..4` cost 0 gates at `(1, 1)`, so a 3-gate obs-only
circuit outputting a single bit `w_k` (`k ≥ 5`) must be ruled out directly.
Exhaustive enumeration over all symbolic 3-gate GF(2) circuits on 4 variables
(244 distinct truth tables) confirms that **every** ≤3-gate obs-only gate
satisfies one of five semantic shapes (`ObsCone3Shape`):

1. Obs-affine of length `≤ 4` plus optional constant `b` (killed by `lin_indep`, weight `≤ 6`).
2. Zero whenever `o_a = false` (killed by `pair_pattern_hi`, giving `o_a = false` on `32..63`).
3. Zero whenever `o_a = o_b` (killed by `pair_pattern_hi`, giving `o_a = o_b` on `32..63`).
4. Whenever `o_a = false`, equals an obs-affine form `(L, b)` with either `|L| ≤ 1` (`b ∈ Bool`) or `|L| = 2, b = false` (killed by `pair_pattern_lo`/`pair_pattern_hi`, `pair_not_imp_hi_b`, and `triple_not_imp_hi`).
5. Zero whenever `o_a = false ∧ o_c = false` (killed by `pair_pattern_hi`, giving `(0, 0)` on `32..63`).

Verified on `obsTable` via `orMaskList`:
- `pair_pattern_lo` and `pair_pattern_hi`: all 4 Boolean patterns for every `i ≠ j` on `0..31` and `32..63` (512 passes of length 32).
- `pair_not_imp_hi_b`: for every `b : Bool`, `l i : Fin 64`, some `r : Fin 64` has `(o_l(r) ^^ b ^^ [r ≥ 32]) = true ∧ o_i(r) = false` (128 passes).
- `triple_not_imp_hi`: for every `c d i : Fin 64`, some `r : Fin 64` has `(o_c(r) ^^ o_d(r) ^^ [r ≥ 32]) = true ∧ o_i(r) = false` (2080 passes for `c ≤ d`).

### 3. Triple-AND / Triple-AND-XOR Table Facts & 6 Separating Seeds `sep6`

In the `(|S_obs|, |S_guess|, |S_mix|) = (5, 58, 1)` regime with `g0, g1 ∈ G_obs`,
`g2 = g1 ⊕ w_m = w_b` (`b, m ≥ 5, b ≠ m`) requires refuting `o_i ∧ (o_p ⊕ o_q) = w_b ⊕ w_m`
and `o_i ∧ o_p ∧ o_q = w_b ⊕ w_m`:

- `triple_and_xor_not_zero`: for all `i, p, q : Fin 64` with `p ≠ q`, some `r : Fin 64` has `o_i(seed64 r) = true ∧ o_p(seed64 r) ≠ o_q(seed64 r)` (0 misses, 2016 `orMaskList` passes).
- On `seed64` alone, exactly **7** unordered triples have `o_i ∧ o_p ∧ o_q = false` on all 64 rows:
  `(1, 22, 56), (5, 55, 61), (10, 25, 50), (22, 35, 56), (27, 35, 49), (45, 54, 60), (54, 55, 61)`.
- Adding **6 separating seeds** `sep6 : Fin 6 → u64` whose bits `k ≥ 5` equal `k.testBit t` separates every pair `b ≠ m` (`5 ≤ b, m < 64`), and on all 6 seeds every one of the 7 zero-triples still evaluates to `false`:
  - `sep6 0 = 0xaaaaaaaaaaaaaaa1#64`, `obs = 0x683842ecc1def541#64`
  - `sep6 1 = 0xccccccccccccccc0#64`, `obs = 0xc62127be0350b560#64`
  - `sep6 2 = 0xf0f0f0f0f0f0f0e0#64`, `obs = 0xc6c4a914500d5020#64`
  - `sep6 3 = 0xff00ff00ff00ff01#64`, `obs = 0x91b99eb6655a9da1#64`
  - `sep6 4 = 0xffff0000ffff0000#64`, `obs = 0x8e353bdc39ec48a0#64`
  - `sep6 5 = 0xffffffff00000003#64`, `obs = 0xc8b15c3c21af2b83#64`
  Certified across all `64^3` triples via 2080 `orMaskList` checks (`m6 &&& ~~~m64 = 0#64`).

### 4. New Structural Circuit & Mixed-Radix Mechanisms for `(1, 1)`

- **`digitBits_allOnes_forcing_plus2`**: If `|J| = M` and `rs.prod ≤ 2 ^ (M + 2)`, then either `digitWidth rs ≤ M + 2`, or any guess setting all of `J` to `true` sets **at most one** bit outside `J` to `true` (proved directly from `digitBits_support_bound`).
- **`guessOnly_zero_on_S_guess`**: Whenever `G_const c = ∅` and `|S_guess c| = digitWidth rs`, the evaluation map `Φ : (Fin D → Bool) → (S_guess c → Bool)` is surjective between equal-size finite sets, hence injective; since `G_const = ∅`, `Φ 0 = 0`, so clearing all bits in `S_guess` forces every guess digit and every gate in `G_guess` to `false` (handles `|G_guess| = 1, 2` uniformly).
- **Pigeonhole Injection (`2 ^ 58 + 1 ≤ rs.prod`)**: In `|S_guess| = 56` (when `α₁ = w_b ⊕ w_a`, `α₂ ∈ {w_c ⊕ w_a, w_c ⊕ w_b}`) and in `|S_guess| = 57, |G_guess| = 1` (Shapes (ii) and (iii.1)), the 58 pure-seed linear coordinates surject onto `{0, 1}^{58}` while `α₀ = w_a ⊕ o_{i₀}` takes both `0` and `1` on the zero fiber `r ∈ 0..31`, giving an explicit injection from `Option (Fin 58 → Bool)` into `Fin rs.prod`, contradicting `rs.prod ≤ 2 ^ 58`.
- **Low-bit `u ∈ {0..4} \ S_obs` handling**: In `|S_obs| = 4` (`R57a` and `R58b`), if the unique missing low bit `u` lies in `S_guess` and `α₀ = w_a ⊕ o_u`, all-ones forcing at `w = allOnes ^^^ 2^a` (where `w_u = 1 = o_u`, `w_a = 0`, and all `S_guess` bits are `1`) yields `α₀ = 1`, while `i₀ ≠ u` uses `pair_pattern_hi` `(1, 0)`. In `R58b` (`|G_mix| = 3`, `r₀` unused), the sole case where `r₁` can output a low bit `u < 5` (`r₀ = o_u ⊕ w_{m₀}`, `r₁ = r₀ ⊕ w_{m₀} = o_u`) forces `r₂` to output a high bit `b ≥ 5` with `r₁` acting as an obs wire, killed immediately by `gate1_covered_impossible`.


## Formal Decomposition Plan (`formal` Phase)

### 1. Mathematical Strategy
Reduce `DecorationSeedTheorem 1 1 3 (2 ^ 58)` via `circuitDecoder_bitVec_iff` and `concreteUFast_gf2Fast` to a GF(2) circuit `c` of size `≤ 3` inverting `decorationObs 1 1` over mixed-radix bases `rs` with `rs.prod ≤ 2 ^ 58`. Factor the refutation into six mutually independent, orthogonal lemmas matching `scratch/blueprint.md` Revision 2:
1. Empirical 64+6-seed certificate `DecObsProps11 (decorationObs 1 1)` (2-adic `low5` truncation, full-rank GF(2) dual basis up to weight 6, `orMaskList` pairwise/triple checks, and the 6 separating seeds `sep6` verified in-kernel against `decorationObs 1 1`).
2. Pure natural-number mixed-radix support bounds (`rs.prod = 2 ^ M → digitWidth rs = M` and strict/non-strict `2 ^ |trueBits rs g| ≤ rs.prod`).
3. Basic circuit invariants (`Injective c.outputs`, nonempty wire supports, `2 ^ |S_guess| ≤ rs.prod`, output partition, `|S_mix| ≤ |G_mix|`) plus the 5-shape 3-gate obs-only exclusion pinning `S_obs c ⊆ {0, 1, 2, 3, 4}`.
4. Disjoint impossibility proofs for the three forced guess-cardinality regimes `|S_guess c| = 58`, `57` (`[CRUX]`), and `56`, using equal-cardinality bijection `Φ`, all-ones forcing (`+1` and `+2`), unified linear/AND exclusion, and the `Option (Fin 58 → Bool) ↪ Fin rs.prod` pigeonhole injection.

### 2. Proposed Lemmas
Hoisted shared vocabulary in `-- [START_DEFINITIONS]`: `boolBin`, `seed64`, `sep6`, `DecObsProps11`, `trueBits`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `CircuitInverts`.

Subgoals in `-- [START_SUBGOALS]` (all six mutually independent):
- `decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1)` — finite empirical & 2-adic certificate (no circuits or mixed-radix).
- `mixed_radix_bounds (rs : List ℕ) : (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧ (∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))` — pure mixed-radix arithmetic.
- `circuit_basic_and_obs_lt_five` — basic invariants + 3-gate obs-only exclusion (`S_obs c ⊆ {0, 1, 2, 3, 4}`).
- `regime_card58_impossible` — refutes `(S_guess c).card = 58` with `digitWidth rs = 58`.
- `regime_card57_impossible` — **`[CRUX]`** refutes `(S_guess c).card = 57` with `rs.prod ≤ 2 ^ 58` and the support bound `hsupp`.
- `regime_card56_impossible` — refutes `(S_guess c).card = 56` with `rs.prod ≤ 2 ^ 58` and `hsupp`.

### 3. Integration Plan
In `-- [START_PROOF]`, unpack `DecorationSeedTheorem 1 1 3 (2 ^ 58)` via `circuitDecoder_bitVec_iff.mp` and `concreteUFast_gf2Fast` to obtain `rs, c` with `rs.prod ≤ 2 ^ 58`, `c.size ≤ 3`, and `CircuitInverts (decorationObs 1 1) rs c`. Cite `decorationObs_1_1_props`, `mixed_radix_bounds rs`, and `circuit_basic_and_obs_lt_five`. From `S_obs c ⊆ {0, 1, 2, 3, 4}`, `(S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`, `2 ^ (S_guess c).card ≤ rs.prod ≤ 2 ^ 58`, and `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, deduce `(S_guess c).card ∈ {56, 57, 58}` by `omega`. Dispatch `56` to `regime_card56_impossible`, `57` to `regime_card57_impossible`, and `58` (first deriving `digitWidth rs = 58` from `mixed_radix_bounds` and `rs.prod = 2 ^ 58`) to `regime_card58_impossible`.

### 4. Divergence
None — `scratch/blueprint.md` Revision 2 is realized verbatim: `[s1]` and `[s8]` are proved inline in `-- [START_PROOF]`, `[s2]`–`[s7]` become the six subgoals in `-- [START_SUBGOALS]`, and the `[CRUX]` step `[s6]` is carried directly by `regime_card57_impossible`. Early decomposition applies cleanly here because each of the six subgoals is an independent mathematical theorem of a separate domain (mirroring the 4-layer architecture of `Example_1_0.lean`), verified in-kernel (`sep6` and `decorationObs 1 1 (sep6 t)` checked via `decide +kernel`).
