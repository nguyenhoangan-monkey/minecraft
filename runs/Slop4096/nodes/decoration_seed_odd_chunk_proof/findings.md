# Established Findings: `decoration_seed_odd_chunk_proof`

## 1. Exact Unfolded Target Specification
From `runs/Slop4096/problem.lean` (importing `Minecraft.Decoration.Definition` and `Minecraft.Decoration.SeedSpace`), the goal is:
```lean
theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))
```
Unfolding `DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, and `ConcreteUFast`, this is equivalent to: for every `chunkX, chunkZ : BitVec 64`, there exist `N : Nat` (`1 ≤ N ≤ 2^58`), a mixed-radix list `rs : List Nat` with `rs.prod = N`, and an `AffineLUTSpec u64 rs 64` (a `LUTCircuit (64 + digitWidth rs) 64` of `affineLUTCost ≤ 4096`) such that for every `world : u64` there exists `g : Fin rs.prod` with
`bvOfFn (c.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world`.

No loophole exists in the cost or unranking model:
- `LUTCircuit.exists_gf2` (`Minecraft/Computability/Unranker.lean`) proves every `LUTCircuit` with `affineLUTCost ≤ 4096` compiles to a standard `Gf2Circuit` (`const`, `xor`, `and` gates only) of size `≤ 4096`.
- `digitBits rs g` is independent of `o`, so `{eval c (inputWires rs o g) | g : Fin rs.prod}` has cardinality at most `N ≤ 2^58` for every `o`.
- Unlike `PrunedCircuitIRFast` in `Minecraft/Xoroshiro/`, `DecorationCostClass` has no free downstream solver circuit: the entire reconstruction from `(o, g)` to `world : u64` must cost `≤ 4096` gates.

## 2. Established Positive Results (Proved Reductions)
Let `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`.
1. **Low-bit mask structure (`mask_low_bits_spec`)**:
   - `16 ∣ mask.toNat`, so `mask.getLsbD j = false` for all `j < 4`.
   - `mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)`. In particular, `mask.getLsbD 4 = false` whenever `chunkX` and `chunkZ` have the same parity (even-even OR odd-odd), and `true` when they have opposite parity (odd-even or even-odd).
   - `x.getLsbD 0 = false → 2 ∣ x.toNat`.
2. **Exact 59-bit high-part lifting reduction (`decoration_seed_of_high59_unranker`)**:
   - By `decorationSeed_xor_mask_setWidth` (`k = 0`), `(o ^^^ mask).setWidth 5 = world.setWidth 5`.
   - Any `LUTCircuit (64 + digitWidth rs) 59` `cHigh` unranking `world.extractLsb' 5 59` with `0 < rs.prod ≤ 2^58` and `cHigh.program.cost affineLUTCost + (if mask.getLsbD 4 then 2 else 0) ≤ 4096` lifts directly to `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` via `low5.append cHigh` (cost 0 wiring for bits 0..4, composed with `xorConstInto true 4` of cost 2 iff `mask.getLsbD 4 = true`).
3. **Complete proof of the even-even quadrant (`even_even_high59_unranker`)**:
   - Whenever `2 ∣ chunkX.toNat ∧ 2 ∣ chunkZ.toNat`, `decorationSeed_xor_mask_setWidth` (`k = 1`) fixes `world.setWidth 6 = (o ^^^ mask).setWidth 6`.
   - With `rs = [2^58]`, `cHigh = (xorConstInto (mask.getLsbD 5) 0).comp (Circuit.wiring _ wireEvenHigh)` has gate cost `2` (total lifted cost `2 ≤ 4096`, since `mask.getLsbD 4 = false`) and reconstructs `world.extractLsb' 5 59` for every `world` via witness `world.toNat / 64`.
   - Verified empirically on 4,608 concrete `(chunkX, chunkZ, world)` test cases including boundary wrap-around values (`2^64 - 2`, `2^59`, `2^60`, `2^63`).

## 3. Whitebox Analysis of Odd Chunks & Ruled-Out Approaches
For odd chunks (where `chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true`), e.g. `(chunkX, chunkZ) = (1, 0)` where `decorationSeed w 1 0 = (16 * a(w)) ^^^ w`, only 5 bits of `w` (`w[0..4]`) are determined by the 2-adic structure. On each coset `W_L = {w | w % 32 = L}` (size `2^59`), the map reduces to `y = x ⊕ A_L(x)` where `x = w[5..63]`, `y = o[5..63]`, and `A_L(x) = a(L + 32x)[1..59]`.

The following approaches have been investigated and **ruled out**:
1. **Pure 2-adic bit extraction**: Fails on all 3 odd-chunk parity classes (`(Odd, Even)` mixes `a[1]` into bit 5, `(Even, Odd)` mixes `b[1]` into bit 5, `(Odd, Odd)` mixes `a[1] ⊕ b[1]` into bit 5). Verified on `(1, 0)`, `(0, 1)`, `(1, 1)`.
2. **Single-bit or linear/affine correlations & affine polytope/triangle exclusions on `(o, w)`**:
   - Theoretical obstruction: any deterministic affine triangle exclusion `Pr[ℓ_1(o, w) = 1 ∧ ℓ_2(o, w) = 1] = 0` (analogous to `inTriangle` in `Minecraft/Xoroshiro/Decomposition.lean`) satisfies `E[(-1)^{ℓ_1}] + E[(-1)^{ℓ_2}] - E[(-1)^{ℓ_1 ⊕ ℓ_2}] = 1`, forcing a linear Walsh-Hadamard bias `≥ 1/3` (and any `k`-bit forbidden pattern forces bias `≥ 1/(2^k - 1)`).
   - Empirical whitebox verification (cross-checked bit-for-bit against `hTab` in `Minecraft/Decoration/Naive.lean`):
     - Full `64 × 63` avalanche matrix `w ↦ a(w)` (`N = 4000`): all entries lie in `[0.4723, 0.5300]` (full strict avalanche).
     - Single-bit deviations of `a`, `b`, `D(w, 1, 0)` from 0.5 (`N = 200,000`): all `≤ 0.0034`; `parity(a) = 0.49949`, `parity(b) = 0.49945`.
     - Full 14-bit Walsh-Hadamard transforms on `(w[5..11], a[1..7])` (`M = 200,000`, max bias `0.00963` vs random expectation `0.00985`) and top bits `(w[57..63], a[53..59])` (`N = 100,000`, max bias `0.01278` vs random expectation `0.01393`): zero detectable linear bias.
     - All `4096 / 4096` 12-bit tuples realized in 50,000 samples for `(w[0..5], D[5..10])`, `(w[5..10], a[1..6])` at `L = 0`, and near the 32-bit sign-extend boundary `(a[30..33], b[30..33], w[34..37])`.
     - Modular chi-squared tests of `(w % m, D(w, 1, 0) % m)` for `m ∈ {3, 5, 7, 9, 15, 17}` (`N = 100,000`): all consistent with independence.
     - Simple symmetries (`~w`, `-w`, `w ^ 32`, `w ^ 2^63`, `w + 32`, `w ^ kSilver`): max bit deviation `≤ 0.0152` on `K = 10,000`.
3. **Direct Xoroshiro128++ `From2NextLongs` inversion**: `From2NextLongs : (lo, hi) ↦ (r1, r2)` is a bijection on `u64 × u64`, so `a[1..59]` (59 bits from the top halves of `r1, r2`) has zero constraints from Xoroshiro128++ alone; the 40-bit circuit in `Minecraft/Xoroshiro/` requires all 128 bits of `(r1, r2)` as input, whereas `decorationSeed` exposes only 64 bits XORed with `w` and hides 68 bits of `(r1, r2)`.
4. **Forward-evaluation pairing (`if D(w_0) == o then w_0 else w_1`)**: Fails for two independent reasons:
   - Gate budget: a full forward `decorationSeed` circuit was planned in `runs/Slop` at `29,932` gates, already far above `4096`. Stage costs there: `mix64 = 8,916`, `xSetSeed = 18,210`, `nextLongJ = 1,794`.
   - Collisions: For any fixed nonzero `Δ` divisible by 32, there are `2^63` pairs `(w_0, w_0 ⊕ Δ)` mapping into the same `2^59`-element coset, yielding ~16 expected colliding pairs `D(w_0) = D(w_0 ⊕ Δ)` where any binary test on `D(w_0) == o` misses `w_0 ⊕ Δ`.
5. **Hardcoded pair elimination (generalizing `Minecraft/Decoration/Naive.lean`)**: Eliminating `K` seeds by tabulating pairs requires storing `Ω(K)` seeds; reaching `N = 2^58` requires `K = 2^58`, impossible within `4096` gates.
6. **Guessing 58 bits of `a[1..59]`**: On one 5-bit coset the image of `a(w)[1..59]` has size about `(1 - 1/e) · 2^59 ≈ 0.632 · 2^59 > 2^58`, so those 59 bits are not a `2^58` guess space.
7. **Guessing 58 bits of `lo` or `hi`**: `mix64` mixes high bits into bit 0, `s[0..4]` determines no bits of `lo`, and `mix64⁻¹` itself needs two 64-bit constant multiplies.
8. **Direct kernel refutation (`--action=refute`)**: Not currently viable. Information-theoretically `max_o |D⁻¹(o)| ≈ 15 << 2^58`, so no counting/pigeonhole counterexample exists. Refuting `DecorationSeedTheorem 1 0 4096 (2^58)` requires proving that NO `≤ 4094`-gate single-output GF(2) circuit on `122` inputs recovers `w[5]` from `(D(w, 1, 0), w[6..63])`, an unconditional `> 33n` non-uniform Boolean circuit lower bound over `{const, xor, and}` (far beyond the known `3.1n` barrier).

## 4. Literature Context Checked
- SplitMix64 (`mix64` with Stafford Mix13 constants `0xbf58476d1ce4e5b9`, `0x94d049bb133111eb`) is bijective and invertible from its 64-bit output, with near-optimal avalanche designed to eliminate linear/differential biases.
- Xoroshiro128++ (`rotl(lo + hi, 17) + lo`) is bijective on two 64-bit outputs; existing algebraic attacks require observing full sequential outputs to form a linear-carry system.
- No published algebraic or circuit-size-4096 attack is known that reduces single-output `decorationSeed` inversion from `2^59` to `2^58` on odd chunks.


---

## 5. Formal Prover Decomposition, Inductive Proofs & Divergence

### 5.1 Mathematical Strategy
Following the 2-adic structure of `decorationSeed` (`Minecraft/Decoration/SeedSpace.lean`), the three provable components (`[s1]` mask low bits, `[s2]` exact 59-bit-to-64-bit `LUTCircuit` lifting, and `[s3]` the complete 2-gate even-even quadrant) are already proved inline in `proof_scaffold.lean`, using `BitVec.eq_of_getLsbD_eq` for the bitwise reconstructions.

This eliminates 25% of `u64 × u64` (`even-even`, proved with a 2-gate circuit), strips the low 5 bits (`64 → 59` bits), strips all wrapper definitions (`DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, `ConcreteUFast`, `ℝ`), and resolves `mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)` across all four parity quadrants so that each remaining odd-chunk quadrant has a clean fixed constant gate budget.

### 5.2 Proposed Lemmas (and Shared Definition)
In `-- [START_DEFINITIONS]`:
- `High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop`: asserts existence of `rs : List Nat` (`0 < rs.prod ≤ 2^58`) and `cHigh : LUTCircuit (64 + digitWidth rs) 59` with `cHigh.program.cost affineLUTCost ≤ budget` surjectively recovering `world.extractLsb' 5 59` from `inputWires rs (decorationSeed world chunkX chunkZ) g`.

In `-- [START_SUBGOALS]` (two remaining odd-chunk regimes):
1. `mixed_parity_high59_unranker (chunkX chunkZ : u64) (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) : High59Unranker chunkX chunkZ 4094`
   - Covers both opposite-parity quadrants. Bit 5 of `o` mixes `world[5] ⊕ mask[5] ⊕ a[1]` when `chunkX` is odd and `chunkZ` is even, and `world[5] ⊕ mask[5] ⊕ b[1]` when `chunkX` is even and `chunkZ` is odd. Fixed budget `4094` (`mask[4] = true` takes 2 gates in the lifting layer). The child proof may still case-split on which coordinate is odd, because those two RNG roles are distinct.
2. `odd_odd_high59_unranker (chunkX chunkZ : u64) (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) : High59Unranker chunkX chunkZ 4096`
   - Bit 5 of `o` mixes `world[5] ⊕ mask[5] ⊕ a[1] ⊕ b[1]`. Because `mask[4] = false` here, lifting costs `0` gates, giving the **exact zero-slack budget `4096`** (logically equivalent to `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` on odd-odd chunks!).

### 5.3 Integration Plan
Inside `-- [START_PROOF]`:
1. The live scaffold already contains `hmask_spec`, the lifting helper `hlift`, and the 2-gate even-even constructor `heven_even`.
2. Fix `chunkX, chunkZ : u64`, extract `hmask`, `hbit4`, `hdivX`, `hdivZ` from `hmask_spec chunkX chunkZ`, and case-split on `(chunkX.getLsbD 0, chunkZ.getLsbD 0)`:
   - `(false, false)`: `hbit4` evaluates `mask.getLsbD 4 = false` (budget `4096`), discharged inline by `hlift` + `heven_even`.
   - `(true, false)`: `hbit4` evaluates `mask.getLsbD 4 = true` (budget `4094`), discharged by `hlift` + `mixed_parity_high59_unranker`.
   - `(false, true)`: `hbit4` evaluates `mask.getLsbD 4 = true` (budget `4094`), discharged by `hlift` + `mixed_parity_high59_unranker`.
   - `(true, true)`: `hbit4` evaluates `mask.getLsbD 4 = false` (budget `4096`), discharged by `hlift` + `odd_odd_high59_unranker`.

### 5.4 Divergence from Blueprint
- **Steps `[s1]` (`mask_low_bits_spec`), `[s2]` (`decoration_seed_of_high59_unranker`), and `[s3]` (`even_even_high59_unranker`)**: These three reductions are proved inline in `-- [START_PROOF]`. They certify the even-even quadrant and the lifting layer at the root.
- **Where the `[CRUX]` `[s4]` (`odd_chunk_high59_unranker`) went**: The `[CRUX]` now resides in the two remaining child lemmas `mixed_parity_high59_unranker` and `odd_odd_high59_unranker`. Opposite-parity chunks share the 4094-gate budget because `mask.getLsbD 4 = true` on both, while odd-odd keeps the exact zero-slack `4096`-gate budget. The mixed-parity child may still split internally on which coordinate is odd, since bit 5 mixes with `a[1]` in one quadrant and `b[1]` in the other.
- **Lean-verified odd-chunk bit-5 obstruction**: Confirmed in Lean (`decide`) that `(decorationSeed w chunkX chunkZ ^^^ mask).getLsbD 5 ≠ w.getLsbD 5` for `(1, 0)` at `w = 0`, `(0, 1)` at `w = 2`, and `(1, 1)` at `w = 1`, verifying directly that 2-adic bit-5 extraction terminates at `k = 0` on all three odd-chunk regimes.

## 6. External Log Extract: Semantics, Footholds, and Dead Ends
Only a small part of the source log applies to a single-chunk, odd-coordinate `≤ 2^58` LUT-circuit bound (`4094`/`4096` gates). BOINC operations, repeating-seed GPU/FPGA sweeps, `from2nextlongs` engineering, and in-game noise/bedrock oracles are omitted.

### 6.1 Exact Semantics & Modeling Pitfalls
These constraints keep later proof attempts from mis-modeling the target function or conflating it with `from2nextlongs`. Checked against `Minecraft/Reference.lean`.

- **Exact `xSetSeed` (SplitMix64 / Stafford13) chain**: `L1 = worldSeed ^^^ 0x6a09e667f3bcc909` (`7640891576956012809`), `H1 = (L1 + 0x9e3779b97f4a7c15) mod 2^64` (`11400714819323198485`). Both halves pass through `(x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9` (`13787848793156543929`), then `(x ^^^ (x >>> 27)) * 0x94d049bb133111eb` (`10723151780598845931`), then `x ^^^ (x >>> 31)`. The single-word inverse uses modular inverses `invA = 10871156337175269513` and `invB = 3573116690164977347`.
- **`nextLongJ` ("mojank nextLong") pitfall**: `decorationSeed` does not use two raw 64-bit `xNextLong` outputs. Each multiplier `a`, `b` calls `next64` twice (4 calls total), extracts the top 32 bits of each, and combines them via signed 32-bit addition `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64` — not bitwise `|` — before applying `| 1`.
- **Target equation & current frontier**: `decorationSeed = (16 * chunkX * a + 16 * chunkZ * b) ^^^ worldSeed` with `a`, `b` odd. For arbitrary/odd chunks, the known baseline is `2^59` (`decoration_seed_2adic_proof`), and beating `2^59` down to `2^58` for all chunks is completely open.
- **Do not conflate with `from2nextlongs`**: The `2^40` / `2^37.11` bounds assume 2 full consecutive 64-bit outputs with an unconstrained 128-bit state. That problem is necessary background, and it is a different target: `decorationSeed` compresses 4 truncated outputs through `xSetSeed`, `| 1`, linear combination, and `^^^ worldSeed`.

### 6.2 Genuine Mathematical Footholds
These are the techniques from the log that produced non-trivial structure on `xSetSeed`, `decorationSeed`, or mixed-radix guess spaces.

- **Mod-4 multiplier invariant** (`decoration_seed_minus_1_proof`, `Minecraft/Decoration/Naive.lean`): A mod-4 invariant of the decoration multipliers proves that for every observation at least one world seed is excluded as a preimage, yielding `2^59 - 1` encodable worlds via a 32-entry `hTab` witness table. The current Lean circuit bound is `32576` gates (`64 × 509`). As a blackbox exclusion it only reaches `2^(59 - eps)`, so hitting `2^58` requires whitebox integration with the actual `decorationSeed` algebra.
- **Non-power-of-two / mixed-radix guess spaces (Boolean tetrahedra)**: On `from2nextlongs`, forbidding invalid full-adder patterns (Boolean tetrahedra `K = {000, 001, 010, 100}`, forbidden `(1, 1)` bit pairs giving factor `(3/4)^3`, and a 12-bit tetrahedron leaving `1311/4096` states) cuts the guess space from `2^40` to `2^22 * 1311 * 27 = 148,465,778,688 ≈ 2^37.11` (`Minecraft/Xoroshiro/Statements.lean`, `coupled18`). This motivates exploiting non-power-of-two `rs : List Nat` products in `High59Unranker` rather than only trying to save whole bits.
- **`L30⁻¹` multi-bit flip invariants & carry firewalls in `xSetSeed`** (strongest `xSetSeed` structure in the log):
  - Flipping masks in the family `{1<<29 | 1<<59}`, `{1 | 1<<30 | 1<<60}`, …, `{1<<3 | 1<<33 | 1<<63}` in `L1` annihilates through `L1 ^^^ (L1 >> 30)` so `L2` differs only in top bits and cannot propagate down to the LSB through `>> 27` and `>> 31`, preserving low-bit parities exactly.
  - Under five explicit conditions C1..C5 on `L1`, `L2[36]^^^L2[63]`, `H2[36]^^^H2[63]`, and bits of `L3`, `H3`, flipping `{3, 33, 63}` in `L1` preserves the parity of the first xoroshiro output's LSB and updates `L3`/`H3` by a single constant addition (`5543615925053292544` or `12903128148656259072 mod 2^64`).
  - Partitioning seeds into blocks `x(j) = x0 ^^^ L30⁻¹(j << 52)` (4096 seeds/block) freezes the left SplitMix64 branch while two 18-bit zero gaps in `L30⁻¹` act as carry firewalls across `+ kGolden`, collapsing the right branch to `381.22` average classes (`10.744×` fewer evaluations) and `256 → 22` phases (`14.88×` total speedup on `xSetSeed` linear constraints).
  - Key conceptual takeaway: exact input-output linearities do not exist, yet exact differential invariants do (linearity implies differential, not vice versa).
- **Small differential image of `+ kGolden`**: Over all `2^64` seeds `s`, the set `{s ^^^ (s + kGolden)}` has size strictly below `2^35.6`, computed by the carry recurrence `A_{i+1} = G_i ? A_i : A_i + B_i`, `B_{i+1} = G_i ? A_i + B_i : B_i`.
- **Inverse of `rotl(lo + hi, 17) + lo` in the `lo` variable**: Besides solving `hi = rotr(o1 - lo, 17) - lo`, one can also solve for `lo` given `(o1, hi)` (yielding 0 to 3 solutions depending on `(o1 + hi) mod 3`, via `A = 131073`).
- **Alternative algebraic bases still open**: Brute-force checks at `n = 2..10` showed no 64-coefficient linear transform linearizes both `+` and `⊕`, and the `+1` / `⊕` group has `n + 1` orbits making the 2-adic Haar basis canonical; remaining unrefuted candidates noted are the Mahler/Lucas (binomial-mod-2) basis, phase/Rademacher soft-bit view, and deferred-carry digit representations.
- **Special subcase `chunkZ = 0`**: When `chunkZ = 0`, `b` drops out completely (`k = 16 * chunkX * a ^^^ w`), reducing to only `state1` and `state2` (2 xoroshiro calls instead of 4). This is a diagnostic testbed for the odd-even half of `mixed_parity_high59_unranker` before tackling general even `chunkZ ≠ 0`.

### 6.3 Confirmed Dead Ends
Recording these prevents rediscovering failed routes.

- **Odd-factor / p-adic `gcd(chunkX, chunkZ)` leaks**: Only `2^r ∣ gcd(blockX, blockZ)` leaks `r` low bits (plus 1 parity bit); extending to general p-adic or odd gcd was explicitly retracted.
- **Standard algebraic/SAT attacks on `xSetSeed`** (201-agent survey, 0 bits saved):
  - Low-bit window elimination & Hensel lifting: Every output bit from position 7 upward depends on all 64 input bits (only 14 output bits depend on `< 64` inputs, still 56–63), and right shifts by 30 and 27 pull ~114 bits around the `a → a + G` cycle.
  - High algebraic degree: Constraints have degree 62–63 (same as a random permutation), ruling out cube attacks, Gröbner/XL/F4, and MQ solvers.
  - Half-word splitting & naive MITM: Shifts and carries mix 32-bit halves, neutral bits only exist in the lowest 4–6 bits, and naive `lo → hi` MITM fails due to full avalanche.
  - Corank trick: Only yields 0–1.5 bits on random linear-constraint matrices (from matrix rank, not SplitMix64).
- **Harmonic / Complex / Real lifting & spectral transforms**:
  - Lifting `decorationSeed` to `ℝ` breaks on modular addition.
  - Lifting to `ℂ` / FFT leaves `decorationSeed` flat on the random-map floor due to 32-bit clipping; an earlier FFT peak on `xSetSeed` was refuted as an n-bit slicing bug that dropped `>>> 30/27/31`.
  - Under dense odd multiplication (SplitMix64), DFT, WHT, Haar, DCT, Gray encoding, and multiscale frames all collapse to 0.54–0.59 detectability — beaten by plain trailing-zero count (0.61).
- **Linear approximations / LPN**: Single-bit avalanche of `xSetSeed` is indistinguishable from noise (50/50). The best linear approximation of `rotl(lo + hi, 17) + lo` has noise rate `1/3` (~67% accuracy), and LPN decoding for `decorationSeed` was analyzed and rejected as a dead end.
- **Brute SAT / Divide-and-conquer cubes**: Divide-and-conquer into cubes + UNSAT solving was too large for `decorationSeed`, and kissat timed out even on 12 raw consecutive `nextLong` calls.
- **Multi-chunk shortcuts**: Collinear doubling (`(X, Z) + (2X, 2Z)`) and 3-decoration-seed lattice/2-adic solvers require multiple chunk observations and do not apply to single-chunk `High59Unranker`.

## 7. Institutional Knowledge from `runs/Slop`
`runs/Slop` is the same `2^58` inversion problem at `65536` gates. Its constructive decoder is real, and it does not fit in `4096` gates.

- Even-even recovers 6 bits at `k = 1`. On even-even, `mask` bit 5 is `chunkX[1] ^^ chunkZ[1]`. One even coordinate is not enough, because bit 5 then depends on `b mod 4`.
- Forward circuit plan: `29,932` gates. `addCost 64 = 314`, `mulConstCost 64 = 4,362`, `mulConstCost 60 = 3,887`, `mix64 = 8,916`, `xSetSeed = 18,210`, `next64 = 820`, `nextLongJ = 1,794`. Wiring is free. Useful identities: signed `nextLongJ` combine equals `(hi32 + signMask) ++ lo32`, and the `16 * chunk` products drop to width 60 with four trailing zeros.
- The Slop odd-chunk decoder evaluates that forward circuit twice and costs `63,154` gates after the abstract coset theorem was proved. Two forward evaluations already exceed `4096`.
- The leftover Slop crux is `∑_o |fiber(o)|.choose 3 < 2^114`. Random-map expectation is about `2^61.42`. The bound is unproved. `|fiber(o)| ≤ 2^58` remains necessary for any `2^58`-guess unranker.
- Black-box barrier: an arbitrary bijection in place of `mix64`, or a balanced 2-to-1 map in place of `nextLongJ`, can make `|S(0)| > 2^58`. Fiber bounds need the concrete `mix64` and Xoroshiro algebra jointly with `^^^ w`.
- Failed fiber-bound routes: Walsh, additive combinatorics, 2-adic polynomials, carry-tetrahedron / `SolvesLCS` polytopes, low-bit buckets, Fubini fixing, Sidon cubes, ANF, impossible differentials, `s + kGolden` slides, rotational-XOR, and averaging over chunk coordinates. The trivial subspace `u1 = u2 = 0` has 3-collisions at reduced widths `n = 10, 12, 14`.
- Lean notes: `Fintype (BitVec n)` is unavailable from `Definition`; use `bvUniv`. Constant flips are `xorConstInto true`. Import `SeedSpace` rather than re-proving the 2-adic lemmas. Do not `decide` large circuits. Keep `2^58` sealed under `simp` when computing `digitWidth`.

---

## 8. Decomposition Reviewer Notes (Commit Gate on Root)
The root decomposition (`mixed_parity_high59_unranker`, `odd_odd_high59_unranker`) is **approved** to lock in the verified inline reductions (`hmask_spec`, `hlift`, `heven_even` closing 25% of all chunks) and give downstream planners the clean, wrapper-free `High59Unranker` API across the two distinct parity/budget regimes. Downstream planners and reviewers MUST work against the following constraints:

1. **No further empty case-splitting without a concrete mechanism**: The root approval already spent the "peel off elementary 2-adic structure" move. Neither child has a known proof sketch yet. Downstream planners must **not** merely subdivide `mixed_parity_high59_unranker` into `odd_even` + `even_odd` (or split `odd_odd_high59_unranker` on bit 1 of `chunkX`/`chunkZ`, or split `chunkZ = 0` vs `chunkZ ≠ 0`) unless the blueprint provides a genuine constructive `≤ 4094`/`4096`-gate inversion mechanism (or a verified obstruction) explaining why each resulting piece is strictly easier to prove.
2. **Test the unrefuted whitebox footholds before decomposing**: Section 6.2 lists unrefuted footholds (`L30⁻¹` multi-bit flip invariants & carry firewalls, `+ kGolden` differential image `< 2^35.6`, inverse of `rotl(lo + hi, 17) + lo` in `lo`, mixed-radix `rs` / Boolean tetrahedra, alternative algebraic bases) and the single-multiplier diagnostic `(1, 0)` where `b` drops out. Any next blueprint on a child must directly evaluate concrete candidates on small/diagnostic cases and include explicit supporting calculations and falsification attempts inside `blueprint.md` itself (not deferred to external logs).
3. **Exact budget & refutation semantics**:
   - `odd_odd_high59_unranker` (budget `4096`) is **logically equivalent** (zero slack loss) to `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` on odd-odd chunks, since wiring `o[0..4]` costs 0 gates. A valid refutation of `odd_odd_high59_unranker` directly refutes the root theorem.
   - `mixed_parity_high59_unranker` (budget `4094`) is sufficient for the root and loses at most 1–2 gates from the mandatory bit-4 flip (`xorConstInto true 4`).
   - If a uniform `≤ 4094`-gate `High59Unranker` construction is ever found for all odd chunks (or all chunks), extract it as a shared proved lemma so both branches can cite it via the DAG rather than duplicating proofs.

