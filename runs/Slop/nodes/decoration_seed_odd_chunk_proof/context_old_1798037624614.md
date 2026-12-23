# Mathematical Context Briefing for Subgoal: `decoration_seed_odd_chunk_proof`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

Only a small part of the external log applies to a single-chunk, odd-coordinate `≤ 2^58` LUT-circuit bound (`4094`/`4096` gates). BOINC operations, repeating-seed GPU/FPGA sweeps, `from2nextlongs` engineering, and in-game noise/bedrock oracles are omitted.

## 1. Exact Semantics & Modeling Pitfalls

Include these so later proof attempts never mis-model the target function or conflate it with `from2nextlongs`. Checked against `Minecraft/Reference.lean`.

- **Exact `xSetSeed` (SplitMix64 / Stafford13) chain**: `L1 = worldSeed ^^^ 0x6a09e667f3bcc909` (`7640891576956012809`), `H1 = (L1 + 0x9e3779b97f4a7c15) mod 2^64` (`11400714819323198485`). Both halves pass through `(x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9` (`13787848793156543929`), then `(x ^^^ (x >>> 27)) * 0x94d049bb133111eb` (`10723151780598845931`), then `x ^^^ (x >>> 31)`. The single-word inverse uses modular inverses `invA = 10871156337175269513` and `invB = 3573116690164977347`.
- **`nextLongJ` ("mojank nextLong") pitfall**: `decorationSeed` does not use two raw 64-bit `xNextLong` outputs. Each multiplier `a`, `b` calls `next64` twice (4 calls total), extracts the top 32 bits of each, and combines them via signed 32-bit addition `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64` — not bitwise `|` — before applying `| 1`.
- **Target equation & current frontier**: `decorationSeed = (16 * chunkX * a + 16 * chunkZ * b) ^^^ worldSeed` with `a`, `b` odd. For arbitrary/odd chunks, the known baseline is `2^59` (`decoration_seed_2adic_proof`), and beating `2^59` down to `2^58` for all chunks is completely open.
- **Do not conflate with `from2nextlongs`**: The `2^40` / `2^37.11` bounds assume 2 full consecutive 64-bit outputs with an unconstrained 128-bit state. That problem is necessary background, and it is a different target: `decorationSeed` compresses 4 truncated outputs through `xSetSeed`, `| 1`, linear combination, and `^^^ worldSeed`.

## 2. Genuine Mathematical Footholds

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

## 3. Confirmed Dead Ends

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

## 4. Established Run Findings

The same notes live in `nodes/decoration_seed_odd_chunk_proof/findings.md`. The parent reductions are already proved in `proof_scaffold.lean`.

### 4.1 Unfolded target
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

The shared child definition is:
```lean
def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59
```
`rs` may be mixed-radix; `rs.prod` need not be a power of two. The lifting lemma holds for every `rs`, including `rs = []`.

### 4.2 Proved reductions
Let `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`. Source: `Minecraft/Decoration/SeedSpace.lean`, especially `decorationSeed_xor_mask_setWidth`.

1. **Low-bit mask structure.** `mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`, so `mask.getLsbD j = false` for all `j < 4`, and `mask.getLsbD 4 = chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0`. Wrap-around mod `2^64` does not disturb bits `0..4`, because `32 ∣ 2^64`. Also `x.getLsbD 0 = false → 2 ∣ x.toNat`.
2. **59-bit lifting.** By `decorationSeed_xor_mask_setWidth` (`k = 0`), `(o ^^^ mask).setWidth 5 = world.setWidth 5`. Wire bits `0..4` of `o` with a 0-gate selector, append a 59-output high circuit, and if `mask[4] = true` compose with `xorConstInto true 4` (cost 2). Any `High59Unranker` at budget `4094` when `mask[4] = true`, or `4096` when `mask[4] = false`, therefore lifts to `DecorationSeedTheorem _ _ 4096 (2^58)`.
3. **Even-even is closed.** When `2 ∣ chunkX.toNat` and `2 ∣ chunkZ.toNat`, the same theorem at `k = 1` fixes `world.setWidth 6`. With `rs = [2^58]` and witness `world.toNat / 64`, the circuit
   `(xorConstInto (mask.getLsbD 5) 0).comp (wiring wireEvenHigh)`
   has cost `2` and recovers `world.extractLsb' 5 59`. Bit 0 of the high output is `mask[5] ⊕ o[5]`; the remaining 58 bits are the guess bits. This was checked on 4,608 even-even `(chunkX, chunkZ, world)` cases, including wrap-around values `2^64 - 2`, `2^59`, `2^60`, and `2^63`. The same 2-gate circuit fails on odd chunks: both evenness hypotheses are required.

### 4.3 Odd-chunk obstacle
On odd chunks, `decorationSeed_xor_mask_setWidth` stops at `k = 0`, so only `world[0..4]` is 2-adically free. Direct Lean checks:
- `(1, 0)` at `w = 0`: `(decorationSeed w 1 0 ^^^ mask).getLsbD 5 ≠ w.getLsbD 5`
- `(0, 1)` at `w = 2`
- `(1, 1)` at `w = 1`

Bit 5 of `o` is `world[5] ⊕ mask[5] ⊕ a[1]` on odd-even, `world[5] ⊕ mask[5] ⊕ b[1]` on even-odd, and `world[5] ⊕ mask[5] ⊕ a[1] ⊕ b[1]` on odd-odd. For `(1, 0)`, on each coset `W_L = {w | w % 32 = L}` of size `2^59`, the high map is `y = x ⊕ A_L(x)` with `x = w[5..63]`, `y = o[5..63]`, and `A_L(x) = a(L + 32x)[1..59]`.

The live children split that remaining work:
- `mixed_parity_high59_unranker`: opposite parity, budget `4094`, because lifting spends 2 gates on bit 4. The child may still case-split internally: odd-even uses `a[1]`, even-odd uses `b[1]`.
- `odd_odd_high59_unranker`: both odd, budget `4096`, because `mask[4] = false`.

A sufficient reduction that spends 2 gates on bit 4 is sound. It would only lose generality if a mixed-parity unranker needed 4095 or 4096 gates and could share a `const true` with the bit-4 flip.

### 4.4 Whitebox analysis already done
For odd chunks, e.g. `(1, 0)` where `decorationSeed w 1 0 = (16 * a(w)) ^^^ w`:

1. **Pure 2-adic bit extraction** fails on all three odd-chunk parity classes.
2. **Linear / affine / triangle exclusions** on `(o, w)`:
   - Any deterministic affine triangle exclusion `Pr[ℓ_1(o, w) = 1 ∧ ℓ_2(o, w) = 1] = 0` satisfies `E[(-1)^{ℓ_1}] + E[(-1)^{ℓ_2}] - E[(-1)^{ℓ_1 ⊕ ℓ_2}] = 1`, forcing Walsh-Hadamard bias `≥ 1/3`. Any `k`-bit forbidden pattern forces bias `≥ 1/(2^k - 1)`.
   - Full `64 × 63` avalanche matrix `w ↦ a(w)` (`N = 4000`): all entries in `[0.4723, 0.5300]`.
   - Single-bit deviations of `a`, `b`, `D(w, 1, 0)` from 0.5 (`N = 200,000`): all `≤ 0.0034`; `parity(a) = 0.49949`, `parity(b) = 0.49945`.
   - 14-bit Walsh-Hadamard on `(w[5..11], a[1..7])` (`M = 200,000`): max bias `0.00963` vs random `0.00985`. Top bits `(w[57..63], a[53..59])` (`N = 100,000`): max bias `0.01278` vs random `0.01393`.
   - All `4096 / 4096` 12-bit tuples appeared in 50,000 samples for `(w[0..5], D[5..10])`, `(w[5..10], a[1..6])` at `L = 0`, and `(a[30..33], b[30..33], w[34..37])`.
   - Chi-squared tests of `(w % m, D(w, 1, 0) % m)` for `m ∈ {3, 5, 7, 9, 15, 17}` (`N = 100,000`) matched independence.
   - Symmetries `~w`, `-w`, `w ^^^ 32`, `w ^^^ 2^63`, `w + 32`, `w ^^^ kSilver`: max bit deviation `≤ 0.0152` on `K = 10,000`.
3. **Direct `From2NextLongs` inversion** fails: that map is bijective on `u64 × u64`, and the xoroshiro circuit needs all 128 bits of `(r1, r2)`. `decorationSeed` exposes 64 mixed bits and hides 68 bits of state.
4. **Forward evaluation / pair testing** fails for two independent reasons:
   - A full forward `decorationSeed` circuit costs about `29,932` gates in the `runs/Slop` accounting, already far above `4096`. See Section 4.6.
   - The cone of `a[1]` covers all 64 bits of both SplitMix halves.
   - For any fixed nonzero `Δ` divisible by 32, about 16 pairs `(w_0, w_0 ⊕ Δ)` collide as `D(w_0) = D(w_0 ⊕ Δ)` inside one `2^59` coset.
5. **Guessing 58 bits of `a[1..59]`** fails: on one 5-bit coset the image of `a(w)[1..59]` has size about `(1 - 1/e) · 2^59 ≈ 0.632 · 2^59 > 2^58`.
6. **Guessing 58 bits of `lo` or `hi`** fails: `mix64` mixes high bits into bit 0, `s[0..4]` determines no bits of `lo`, and `mix64⁻¹` itself needs two 64-bit constant multiplies.
7. **Tabulating `K` excluded seeds** to reach `2^58` needs `K = 2^58` stored seeds, impossible in 4096 gates.
8. **Kernel refutation by counting** is not viable: `max_o |D⁻¹(o)| ≈ 15 << 2^58`. Refuting the `(1, 0)` instance needs an unconditional `> 33n` GF(2) circuit lower bound, far beyond the known `3.1n` barrier.

### 4.5 Literature
- SplitMix64 (`mix64` with `0xbf58476d1ce4e5b9`, `0x94d049bb133111eb`) is bijective and invertible from its 64-bit output, with avalanche designed to kill linear and differential bias.
- Xoroshiro128++ (`rotl(lo + hi, 17) + lo`) is bijective on two 64-bit outputs; known algebraic attacks need full sequential outputs.
- No published 4096-gate attack reduces single-output odd-chunk `decorationSeed` inversion from `2^59` to `2^58`.

### 4.6 Institutional knowledge from `runs/Slop`
`runs/Slop` is the same `2^58` inversion problem at a `65536`-gate budget (`decoration_seed_whitebox_proof`). Its constructive half is real, and it does not fit in `4096` gates. Use the measurements and failed routes below; do not import that decoder as a child of this run.

**What Slop proved or planned.**
- Even-even is the same 2-adic fact at `k = 1`: recover 6 bits, guess 58, cost at most 2. On even-even, `mask` bits `0..4` are 0 and bit 5 is `chunkX[1] ^^ chunkZ[1]`. One even coordinate is not enough: if `chunkZ` is odd, bit 5 of `16 * chunkZ * b` depends on `b mod 4`.
- A forward `LUTCircuit 64 64` for `decorationSeed` was planned at `29,932 ≤ 31,000` gates. Sampled evaluations used `22,828–28,888` gates. Stage costs: ripple-carry `addCost 64 = 314`, `addCost 32 = 154`, `addCost 60 = 294`; radix-8 `mulConstCost 64 = 4,362` and `mulConstCost 60 = 3,887`; one `mix64` costs `8,916`; `xSetSeed` costs `18,210`; one `next64` costs `820`; one `nextLongJ` costs `1,794`. Shifts, rotations, truncations, concatenations, constants, and `| 1` are free wiring.
- Useful identities from that plan: `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (hi32 + signMask) ++ lo32`, and `16 * chunkX * a + 16 * chunkZ * b = (a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4`. Coordinate bits at position 60 and above vanish.
- The odd-chunk Slop decoder guesses 1 selector bit and 57 coset bits, evaluates the forward circuit twice, and recovers every seed if some RREF subspace `(u1, u2) : BitVec 57 × BitVec 57` has no 3-way collision in any 4-element coset. That decoder was proved for an abstract `f` at `63,154 ≤ 65,536` gates. Two forward circuits already cost about `60,000`, so the whole route is incompatible with `4096`.
- The remaining Slop crux is the third-moment bound `∑_o |fiber(o)|.choose 3 < 2^114`. Under a random-map model the sum is about `2^64 / 6 ≈ 2^61.42`, 52.6 bits below the bound. A 16-bit stand-in matched that random model. The bound is still unproved.

**What a 4096-gate unranker still inherits.**
- `|fiber(o)| ≤ 2^58` is necessary for any `2^58`-guess decoder, including `High59Unranker`. Measured fibers are tiny (`max |D⁻¹(o)| ≈ 15`), so this necessary condition looks true and is not a counting refutation.
- The Slop black-box barrier still applies: replacing `mix64` by an arbitrary bijection can make `|S(0)| ≈ (32/33) · 2^59 > 2^58`, and replacing `nextLongJ` by a balanced 2-to-1 map can make `|S(0)| = 2^59`. Even the necessary fiber bound cannot be proved from a black-box model of either component. A proof has to use the concrete `mix64` and Xoroshiro128++ algebra jointly with `^^^ w`.
- `u1 = u2 = 0` still gives four distinct bit-(5, 6) tags, but exhaustive reduced-width counts found 3-collisions in those cosets at `n = 10, 12, 14`. Do not assume the trivial subspace works.

**Failed Slop routes for the fiber / collision bound.** These were tried against the `2^114` third-moment target and also do not give a cheap 4096-gate inversion:
- Routes A, B, D, Walsh bounds, additive combinatorics, and 2-adic polynomials.
- Xoroshiro-style carry-tetrahedron polytopes and universal `SolvesLCS`: at reduced widths, no useful tetrahedron constraints survived, exhaustive 2-dimensional subspaces solved nothing on `dec_8(w, 1, 0)`, and greedy `SolvesLCS` stopped at the trivial `n - 5`.
- Low-bit projection and `Naive.lean` bucket partitions: beating `2^114` this way needs at least 33 perfectly balanced bits beyond bits `0..4`, more than the 31 `lo32`-only bits. A 2-bit bucket bound for `|S(o)| ≤ 2^58` reduced to an unconditional correlation bound; 64-bucket max `z = 2.37` on `N = 100,000`.
- Fubini variable-fixing, Sidon / 2-dimensional cube bounds, full ANF degree, exact Walsh spectrum, impossible differentials (`max_DDT = 54..60`), the related-seed slide `s + kGolden`, all 63 rotational-XOR biases (max `0.0176`), and averaging over `(chunkX, chunkZ)`.

**Lean notes carried over from Slop.**
- `Fintype (BitVec n)` is not available from `Minecraft.Decoration.Definition`. If a finset of all words is needed, use `bvUniv n = (Finset.univ : Finset (Fin (2^n))).image BitVec.ofFin`.
- Constant bit flips are `xorConstInto true`, not the older `notInto`.
- `Minecraft.Decoration.SeedSpace` already contains `decorationSeed_xor_mask_setWidth` and `decorationSeed_xor_mask_toNat_mod`. Import that module rather than re-proving the 2-adic linearization.
- Do not evaluate a multi-thousand-gate circuit with `decide`. Under a `module` header, `xSetSeed` and `nextLongJ` may need `import all Minecraft.Reference` or public equation lemmas.
- Keep `2^58` from being unfolded by `simp` (`-Nat.reducePow`) when computing `digitWidth [2^58]`.

## 5. Active Target Goal
- **Node ID**: `decoration_seed_odd_chunk_proof`
- **Target Lean Declaration**:
```lean
theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 6. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 7. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/decoration_seed_odd_chunk_proof/scratch/blueprint.md` is the current plan: parent reductions closed, two remaining children.
- `nodes/decoration_seed_odd_chunk_proof/findings.md` is the full research brief.
- `nodes/decoration_seed_odd_chunk_proof/proof_scaffold.lean` is the live Lean glue.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

The parent proof is already written in `proof_scaffold.lean`. After the mask, lifting, and even-even lemmas, it splits on the two low bits:

```lean
  intro chunkX chunkZ
  obtain ⟨hmask, hbit4, hdivX, hdivZ⟩ := hmask_spec chunkX chunkZ
  cases hx0 : chunkX.getLsbD 0 <;> cases hz0 : chunkZ.getLsbD 0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact heven_even chunkX chunkZ (hdivX hx0) (hdivZ hz0)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact odd_odd_high59_unranker chunkX chunkZ hx0 hz0
```

| Child | Status | Findings |
|---|---|---|
| `mixed_parity_high59_unranker` | formal_statement | parent `findings.md` until a child brief exists |
| `odd_odd_high59_unranker` | formal_statement | parent `findings.md` until a child brief exists |

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=approved --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=replan --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.
