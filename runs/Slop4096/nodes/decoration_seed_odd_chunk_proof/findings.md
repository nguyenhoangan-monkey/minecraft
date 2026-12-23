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
   - Gate budget: `kMix1 = 0xbf58476d1ce4e5b9` (popcount 36, NAF nonzero 23) and `kMix2 = 0x94d049bb133111eb` (popcount 29, NAF nonzero 23) are each applied twice in `xSetSeed`, requiring 4 full 64-bit constant multiplications plus `next64` additions (`~6,000–10,000+` GF(2) gates, far above `4096`).
   - Collisions: For any fixed nonzero `Δ` divisible by 32, there are `2^63` pairs `(w_0, w_0 ⊕ Δ)` mapping into the same `2^59`-element coset, yielding ~16 expected colliding pairs `D(w_0) = D(w_0 ⊕ Δ)` where any binary test on `D(w_0) == o` misses `w_0 ⊕ Δ`.
5. **Hardcoded pair elimination (generalizing `Minecraft/Decoration/Naive.lean`)**: Eliminating `K` seeds by tabulating pairs requires storing `Ω(K)` seeds; reaching `N = 2^58` requires `K = 2^58`, impossible within `4096` gates.
6. **Direct kernel refutation (`--action=refute`)**: Not currently viable. Information-theoretically `max_o |D⁻¹(o)| ≈ 15 << 2^58`, so no counting/pigeonhole counterexample exists. Refuting `DecorationSeedTheorem 1 0 4096 (2^58)` requires proving that NO `≤ 4094`-gate single-output GF(2) circuit on `122` inputs recovers `w[5]` from `(D(w, 1, 0), w[6..63])`, an unconditional `> 33n` non-uniform Boolean circuit lower bound over `{const, xor, and}` (far beyond the known `3.1n` barrier).

## 4. Literature Context Checked
- SplitMix64 (`mix64` with Stafford Mix13 constants `0xbf58476d1ce4e5b9`, `0x94d049bb133111eb`) is bijective and invertible from its 64-bit output, with near-optimal avalanche designed to eliminate linear/differential biases.
- Xoroshiro128++ (`rotl(lo + hi, 17) + lo`) is bijective on two 64-bit outputs; existing algebraic attacks require observing full sequential outputs to form a linear-carry system.
- No published algebraic or circuit-size-4096 attack is known that reduces single-output `decorationSeed` inversion from `2^59` to `2^58` on odd chunks.


---

## 5. Formal Prover Decomposition, Inductive Proofs & Divergence

### 5.1 Mathematical Strategy
Following the 2-adic structure of `decorationSeed` (`Minecraft/Decoration/SeedSpace.lean`), we discharge the three provable components of `scratch/blueprint.md` (`[s1]` mask low bits, `[s2]` exact 59-bit-to-64-bit `LUTCircuit` lifting, and `[s3]` the complete 2-gate even-even quadrant) **directly inline** inside `-- [START_PROOF]`, using bit-by-bit `k`-induction inspired by `u64_divisible_by_pow2_of_ctz` (proving `2^k ∣ x.toNat`, its converse, and `x.toNat % 2^k = y.toNat % 2^k` inductively on `k`, avoiding `BitVec.eq_of_getLsbD_eq` extensionality).

This eliminates 25% of `u64 × u64` (`even-even`, proved with a 2-gate circuit), strips the low 5 bits (`64 → 59` bits), strips all wrapper definitions (`DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, `ConcreteUFast`, `ℝ`), and resolves `mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)` across all four parity quadrants so that each remaining odd-chunk quadrant has a clean fixed constant gate budget.

### 5.2 Proposed Lemmas (and Shared Definition)
In `-- [START_DEFINITIONS]`:
- `High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop`: asserts existence of `rs : List Nat` (`0 < rs.prod ≤ 2^58`) and `cHigh : LUTCircuit (64 + digitWidth rs) 59` with `cHigh.program.cost affineLUTCost ≤ budget` surjectively recovering `world.extractLsb' 5 59` from `inputWires rs (decorationSeed world chunkX chunkZ) g`.

In `-- [START_SUBGOALS]` (three disjoint parity regimes, each strictly `1/4` of `u64 × u64`):
1. `odd_even_high59_unranker (chunkX chunkZ : u64) (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = false) : High59Unranker chunkX chunkZ 4094`
   - Bit 5 of `o` mixes `world[5] ⊕ mask[5] ⊕ a[1]` (only `a`, rounds 1–2 of Xoroshiro128++; `b` disappears completely at `chunkZ = 0`). Fixed budget `4094` (`mask[4] = true` takes 2 gates in the lifting layer).
2. `even_odd_high59_unranker (chunkX chunkZ : u64) (hx : chunkX.getLsbD 0 = false) (hz : chunkZ.getLsbD 0 = true) : High59Unranker chunkX chunkZ 4094`
   - Bit 5 of `o` mixes `world[5] ⊕ mask[5] ⊕ b[1]` (only `b`, rounds 3–4 of Xoroshiro128++; `a` disappears completely at `chunkX = 0`). Fixed budget `4094`.
3. `odd_odd_high59_unranker (chunkX chunkZ : u64) (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) : High59Unranker chunkX chunkZ 4096`
   - Bit 5 of `o` mixes `world[5] ⊕ mask[5] ⊕ a[1] ⊕ b[1]`. Because `mask[4] = false` here, lifting costs `0` gates, giving the **exact zero-slack budget `4096`** (logically equivalent to `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` on odd-odd chunks!).

### 5.3 Integration Plan
Inside `-- [START_PROOF]`:
1. Establish the three inductive 2-adic bit helpers (`hpow2_dvd`, `hlow_false`, `hmod_pow2_eq` -> `hbv_eq`), `hmask_spec`, the lifting helper `hlift`, and the 2-gate even-even constructor `heven_even`.
2. Fix `chunkX, chunkZ : u64`, extract `hmask`, `hbit4`, `hdivX`, `hdivZ` from `hmask_spec chunkX chunkZ`, and case-split on `(chunkX.getLsbD 0, chunkZ.getLsbD 0)`:
   - `(false, false)`: `hbit4` evaluates `mask.getLsbD 4 = false` (budget `4096`), discharged inline by `hlift` + `heven_even`.
   - `(true, false)`: `hbit4` evaluates `mask.getLsbD 4 = true` (budget `4094`), discharged by `hlift` + `odd_even_high59_unranker`.
   - `(false, true)`: `hbit4` evaluates `mask.getLsbD 4 = true` (budget `4094`), discharged by `hlift` + `even_odd_high59_unranker`.
   - `(true, true)`: `hbit4` evaluates `mask.getLsbD 4 = false` (budget `4096`), discharged by `hlift` + `odd_odd_high59_unranker`.

### 5.4 Divergence from Blueprint
- **Steps `[s1]` (`mask_low_bits_spec`), `[s2]` (`decoration_seed_of_high59_unranker`), and `[s3]` (`even_even_high59_unranker`)**: Instead of delegating these three solved `[LEMMA]` steps as separate child dispatches, we proved all three completely inline inside `-- [START_PROOF]` using `u64_divisible_by_pow2_of_ctz`-style induction on `k` (avoiding `BitVec.eq_of_getLsbD_eq` extensionality). This saves three dispatches and immediately certifies the entire even-even quadrant and lifting layer at the root.
- **Where the `[CRUX]` `[s4]` (`odd_chunk_high59_unranker`) went**: The `[CRUX]` now resides cleanly in the three disjoint parity-regime child lemmas `odd_even_high59_unranker`, `even_odd_high59_unranker`, and `odd_odd_high59_unranker` (as suggested in `scratch/blueprint.md` Section 3 step 4(a)), removing the conditional `if mask.getLsbD 4 then 2 else 0` overhead from every child statement and isolating the exact zero-slack `4096`-gate equivalence on `odd_odd_high59_unranker`.
- **Lean-verified odd-chunk bit-5 obstruction (`scratch/attempt_4.lean`)**: Confirmed in Lean (`decide`) that `(decorationSeed w chunkX chunkZ ^^^ mask).getLsbD 5 ≠ w.getLsbD 5` for `(1, 0)` at `w = 0`, `(0, 1)` at `w = 2`, and `(1, 1)` at `w = 1`, verifying directly that 2-adic bit-5 extraction terminates at `k = 0` on all three odd-chunk regimes.
