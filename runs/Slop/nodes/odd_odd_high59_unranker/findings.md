# Established Findings: `odd_odd_high59_unranker`

## 1. Exact Mathematical Characterization of the Odd-Odd Regime
Target:
```lean
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```
Unfolding `High59Unranker` and `LUTCircuit.exists_gf2`, for any fixed odd `chunkX, chunkZ : u64` this is **logically equivalent** (zero slack loss) to the existence of a mixed-radix list `rs : List Nat` with `1 ≤ rs.prod ≤ 2^58` and a GF(2) circuit `c : {0,1}^{64 + digitWidth rs} → {0,1}^{59}` over `{const, xor, and}` of size `≤ 4096` such that for every `w : u64`, there exists `g : Fin rs.prod` with `c(D(w), digitBits rs g) = w[5..63]`, where
$$D(w) = (16 \cdot \text{chunkX} \cdot a(w) + 16 \cdot \text{chunkZ} \cdot b(w)) \oplus w.$$

Exact low-bit algebra for odd-odd chunks (`chunkX = 2X' + 1`, `chunkZ = 2Z' + 1`, `a = 2a' + 1`, `b = 2b' + 1`):
- `M(w) := 16 * chunkX * a(w) + 16 * chunkZ * b(w)` always satisfies `M(w)[0..4] = 00000`, because `16*(chunkX*a + chunkZ*b) ≡ 16*(1 + 1) = 32 ≡ 0 (mod 32)`. Thus `D(w)[0..4] = w[0..4]`.
- At bit 5: `M(w)[5] = 1 ⊕ chunkX[1] ⊕ chunkZ[1] ⊕ a(w)[1] ⊕ b(w)[1]`, so
  $$D(w)[5] = w[5] \oplus 1 \oplus \text{chunkX}[1] \oplus \text{chunkZ}[1] \oplus a(w)[1] \oplus b(w)[1].$$
- Unlike the mixed-parity regime (where `chunkZ = 0` drops `b`), every odd-odd chunk has both `16 * chunkX ≠ 0` and `16 * chunkZ ≠ 0`, so both `a(w)` (`r0, r1`) and `b(w)` (`r2, r3`) — all four `next64` steps — enter `M(w)` even at bit 5.

## 2. Exact Black-Box Barrier Theorem (Proved Structurally)
No argument treating either `mix64` (as an arbitrary bijection `u64 → u64`) or `nextLongJ` / `(a, b)` (as a balanced black-box map) can even prove the **existential fiber bound** $\max_o |D^{-1}(o)| \le 2^{58}$ (at $\infty$ gate budget), let alone construct a 4096-gate circuit:
1. **Black-box `mix64` barrier**: Fix any odd-odd `(chunkX, chunkZ)` and any 5-bit coset $W_L = \{L + 32x \mid x \in \{0,1\}^{59}\}$. Let $S_L = W_L \oplus K_{\text{silver}}$. Since $K_{\text{golden}} \bmod 32 = 21 \ne 0$, the sets $S_L$ and $S_L + K_{\text{golden}}$ are **disjoint** subsets of `u64` of size $2^{59}$. Hence an arbitrary bijection $f : u64 \to u64$ replacing `mix64` can assign `lo0 = f(s)` and `hi0 = f(s + K_golden)` independently on $W_L$. Since `(a, b)` ranges nearly uniformly over `(odd u64) × (odd u64)` as `(lo0, hi0)` varies over $2^{128}$ states, every residue `w mod 2^64` in $W_L$ has $\approx 2^{69}$ solutions `(lo0, hi0)` to $16 \cdot \text{chunkX} \cdot a + 16 \cdot \text{chunkZ} \cdot b = w$. Picking disjoint pairs `(lo0, hi0)` for each $w \in W_L$ yields a bijection $f$ with $D_f(w) = 0$ for all $2^{59}$ seeds $w \in W_L$, giving $|D_f^{-1}(0)| = 2^{59} > 2^{58}$.
2. **Black-box `nextLongJ` barrier**: Keeping exact `xSetSeed` (`lo0 = mix64(w ^ kSilver)` is already bijective on `u64`), a balanced black-box `(a, b)` depending on `lo0` can similarly force $D(w) = 0$ on all of $W_L$.

## 3. Systematic Evaluation of All Unrefuted Whitebox Footholds (All Ruled Out)
All numerical simulations below were cross-checked bit-for-bit against the 32-entry `hTab` table in `Minecraft/Decoration/Naive.lean` (32/32 exact match). Scripts live in `scratch/`.

### 3.1 `L30⁻¹` Multi-Bit Flip Invariants & Carry Firewalls (`scratch/explore.py`, `scratch/probe_deep.py`, `scratch/probe_blocks.py`)
- **Coset restriction**: `L30⁻¹(1 << k)` stays in the same 5-bit coset (`delta & 31 == 0`) iff `k ≤ 59` (since for `k ∈ {60..63}`, `L30⁻¹(1 << k) = e_k ⊕ e_{k-30} ⊕ e_{k-60}` flips bit `k - 60 < 5`, changing `o[0..4]`).
- **`k = 59` (`delta = 2^59 ⊕ 2^29`)**: Preserves `lo0[0]` (and `hi0[0]` when `sg0 ^ sg1 == delta`, occurring for 15,146/20,000 samples because `K_GOLDEN[24..30] = 1111111`), and deterministically flips `lo0[1]`. However, in `r0 = rotl(lo0 + hi0, 17) + lo0`, these low-bit invariants only create a statistical bias at `r0[0]` (`p_same = 0.595`), which is **discarded** by `nextLongJ`'s `>>> 32`. Zero biases (`|p - 0.5| ≤ 0.05`) survive in `r0[32..63]`, `r1[32..63]`, `r2[32..63]`, `r3[32..63]`, `a[1..63]`, `b[1..63]`, or `(a+b)[1..63]`.
- **`k = 58` (`delta = 2^58 ⊕ 2^28`)**: Deterministically flips `lo0[0]` and induces a genuine statistical bias at `r0[57] = a[57]` (`p_same = 0.448`, `n = 10,394`, >10σ when `sg0 ^ sg1 == delta`, and `0.4525` for `same_sign` with `opp_sign = 0` because no-carry at bit 58 forces equal signs). However, this bias is probabilistic (not deterministic) and is completely wiped out by `b` (`r2, r3`) in `a + b` and `D(w, 1, 1)` (max deviation on `D11[5..63]` across `L30⁻¹(m << 58)` for `m ∈ {1, 2, 3}` over `N = 10,000` is `0.0180`, noise floor `~0.017`).
- **`L30⁻¹(j << 52)` 256-seed blocks** (`j ∈ 0..255`, same 5-bit coset, 50 trials): Average distinct 8-bit outputs `D11[5..12]` is `163.38` (random birthday expectation `162.01`); all 8/8 values of `(a+b)[1..3]` occur in every trial. Carry-firewall block amortization reduces GPU throughput when `lo0/hi0` are targets, not single-circuit GF(2) unranking size.

### 3.2 `+ kGolden` Differential Image `< 2^35.6` & `rotl(lo + hi, 17) + lo` Inverse in `lo`
- **`+ kGolden` differential image**: Every `w ∈ W_L` (all $2^{59}$ seeds) automatically satisfies `s ⊕ (s + kGolden) ∈ Im_G`, so this imposes zero constraint on `w` directly. Exploiting it in `(lo0, hi0)` space requires recovering `w` from `lo0` via `mix64⁻¹`, which exceeds 4096 gates (`~5,998` gates even with radix-8 CSA; §3.4 below) and still leaves 70 unguessed bits of `(lo0, hi0)`.
- **Solving `rotl(lo + hi, 17) + lo = r0` in `lo` (`A = 131073`)**: Requires knowing `(r0, hi0)` (128 bits), whereas `decorationSeed` truncates `r0` via `>>> 32`, mixes it with `r1, r2, r3` via `nextLongJ` and `16*chunkX*a + 16*chunkZ*b`, and XORs with `w`.

### 3.3 Mixed-Radix `rs`, Boolean Tetrahedra, WHT, and Higher-Order Differentials (`scratch/probe_odd_odd.py`, `scratch/probe_cone_and_alg.py`)
- **Walsh Obstruction Theorem**: Any deterministic $k$-bit forbidden pattern `(f_1, …, f_k) ≠ (1, …, 1)` forces some nonempty XOR $\bigoplus_{i \in S} f_i$ to have Walsh bias $\ge 1/(2^k - 1)$ (`≥ 1/3` for radix-3, `≥ 1/7` for radix-7 Boolean tetrahedra).
- **Single-bit & pairwise biases** (`N = 100,000`): Max deviation from 0.5 is `0.00418` (`a`), `0.00361` (`b`), `0.00414` (`a+b`), `0.00406` (`a-b`), `0.00362` (`a^b`), `0.00528` (`D(1,1)`), `0.00424` (`D(1,-1)`), `0.00528` (`w ^ (a+b)`). Pure Xoroshiro128++ over random `(lo, hi)` (`M = 100,000`): max dev `0.00389` (`a^b`), `0.00379` (`a+b`).
- **14-bit Walsh-Hadamard Transforms** (`M = 100,000`, `L = 0`): Max `|bias|` is `0.01336` on `(w[5..11], D11[5..11])`, `0.01324` on `(a[1..7], b[1..7])`, and `0.01336` on `(w[5..11], (a+b)[1..7])`, matching the exact random-map expectation `0.01328`.
- **1-bit XOR and additive differentials** (`delta = 2^b`, `b = 5..63`, `M = 2000`): Max deviation on `D(w, 1, 1)[5..63]` is `0.0420` (XOR and additive), at noise floor `~0.045`.
- **Alternative bases (Mahler/Lucas, Rademacher, cubes/ANF)**: Mod 2, the Mahler/Lucas binomial basis is identically Boolean ANF; right shifts (`>>> 30/27/31`) and rotations destroy 2-adic continuity. Dimension-8 and dimension-12 cube sums on `D(w, 1, 1)` (standard bits `5..16`, top bits `52..63`, `L30⁻¹(52..59)`, and `L30⁻¹(48..59)` verified with 100 trials on bit 61 giving `41/100`) show zero constant/biased output bits.
- **Special odd-odd coordinates** (`(1, 1)`, `(1, -1)`, `(1, 3)`, `(2^59-1, 2^59+1)`, `(-1, -1)`): All show `Pr[(D^w)[5] = 1] ∈ [0.5000, 0.5026]` and `4059–4074 / 4096` distinct 12-bit prefixes in 20,000 samples (random exp `~4065`).

### 3.4 Exact GF(2) Gate Costs, Backward Dependency Cones, and Intermediate-Layer Cuts (`scratch/gate_estimates.py`, `scratch/probe_cone_and_alg.py`)
- **Exact CSA / Radix-8 Signed-Digit `{±1, ±3}` constant multiplication costs** (over `{const, xor, and}`, matching `addCost 64 = 314`):
  - `K_MIX1` (`0xbf58476d1ce4e5b9`, popcount 36, NAF 22): binary CSA `5,294`, NAF CSA `3,583`, radix-8 CSA `~3,159` gates.
  - `K_MIX2` (`0x94d049bb133111eb`, popcount 29, NAF 23): binary CSA `4,580`, NAF CSA `3,337`, radix-8 CSA `~2,994` gates.
  - `invA` (`0x96de1b173f119089`, popcount 31, NAF 21): binary CSA `4,089`, NAF CSA `2,903`, radix-8 CSA `~2,704` gates.
  - `invB` (`0x319642b2d24d8ec3`, popcount 29, NAF 26): binary CSA `4,558`, NAF CSA `3,786`, radix-8 CSA `~3,174` gates.
  - Even with radix-8 CSA: `mix64 ≈ 6,257` gates, `mix64⁻¹ ≈ 5,998` gates, `xSetSeed ≈ 12,861` gates, `4 × next64 + 2 × nextLongJ ≈ 3,588` gates, single forward `D(w, 1, 1) ≈ 16,827` gates (`> 4×` the 4096 budget; general odd-odd chunks add two 60-bit multiplications, `> 22,500` gates; two-evaluation coset decoding needs `> 45,000` gates plus the unproved 3-collision bound).
- **Backward dependency cone of `(a+b)[j]` on `(lo0, hi0)`** (`T = 100` random states): Every single bit `(a+b)[j]` (`j = 1..63`) depends on at least `86/128` bits of `(lo0, hi0)` (`(a+b)[1]` depends on `≥ 58/64` bits of `lo0` and `≥ 57/64` bits of `hi0`), ruling out computing even 1 bit of `M(w)` by partial-width `xSetSeed` within 4096 gates.
- **Intermediate-layer guess cuts**:
  - Cutting at `t1 = L30(s) * kMix1`: `invA` alone takes `~2,704` gates and leaves 59 degrees of freedom + full remaining pipeline.
  - Cutting at `(lo0, hi0)`: Although `4 × next64 + 2 × nextLongJ ≈ 3,588 ≤ 4096`, `(lo0, hi0)` is 128 bits (leaving 70 bits unguessed from 58 guess bits) and `mix64⁻¹` takes `~5,998 > 4096` gates.
  - Cutting at `M(w) = 16*cx*a + 16*cz*b`: `w = o ^ M(w)` costs only 59 gates, but on any 5-bit coset `W_L` the image `{M(w)[5..63] | w ∈ W_L}` has size `≈ (1 - 1/e) · 2^59 ≈ 0.6321 · 2^59 > 2^58`.

## 4. Refutation Obstruction (Why `--action=refute` Is Not Viable)
- No counting/pigeonhole counterexample exists: for every odd-odd `(chunkX, chunkZ)`, fibers are tiny (`max_o |D⁻¹(o)| ≈ 15 << 2^58`; bit 5 alone splits every coset 50/50).
- Deriving `False` from `High59Unranker 1 1 4096` requires proving an unconditional non-uniform Boolean circuit lower bound of `> 4096` gates (`> 33.6n` on `n ≥ 122` inputs, `m = 59` outputs) over `{const, xor, and}` for an explicit covering relation, an order of magnitude beyond the known `3.1n` unconditional circuit lower bound barrier.

## 5. What Remains Open
The only routes not yet rigorously ruled out are:
1. A genuinely non-black-box algebraic/combinatorial identity linking `mix64`, `next64`, `nextLongJ`, and `^^^ w` jointly that defines a balanced (`≤ 2^58`-size) unrankable subset $S(o) \supseteq D^{-1}(o)$ without computing `mix64`, `mix64⁻¹`, or low-degree/low-WHT approximations (e.g., an undiscovered algebraic cancelation specific to the exact Stafford13 + Xoroshiro128++ constants).
2. A completely new unconditional Boolean circuit lower-bound technique (or a change to the global theorem's gate budget `4096` in `problem.lean`, though `problem.lean` is immutable).


---

## 6. Strategy A + C Decomposition Analysis (Per-Coset Low-Weight Odd Shifts + 62-Gate Gated Demux)
1. **Strategy C — Odd-odd low-6 & `nextLongJ` algebraic normalization** (`scratch/verify_strategy_ac.py`, 4,653/4,653 exact checks across 9 odd-odd chunks × 517 worlds):
   - For all odd-odd `(chunkX, chunkZ)` and all `world : u64`:
     1. `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5` (exact 5-bit coset invariance; zero bit-4 mask flip),
     2. `a(world).getLsbD 1 = r1.getLsbD 33` and `b(world).getLsbD 1 = r3.getLsbD 33` (`nextLongJ` sign-extended addition and `||| 1` strip completely at bit 1),
     3. `world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ (r1.getLsbD 33 ^^ r3.getLsbD 33)`.
   - Converting a 1-bit circuit `cPar` predicting the chunk-independent Xoroshiro128++ bit parity `r1[33] ^^ r3[33]` to `world[5]` costs `1` gate (`mask5 = false`) or `3` gates (`mask5 = true`).
2. **Global shift vs. per-coset fixed-pivot low-weight shifts (`scratch/verify_per_coset.py`)**:
   - **Global shift `Δ` is empirically dead across all testable small widths (`m ∈ {6, 8, 10, 12}`)** on `(1, 1)`, `(1, 2^64-1)`, and `(3, 5)`: `global_good = 0/0` everywhere across all 32 cosets (matching $2^m e^{-16} \ll 1$), and fixed `Δ = 1` has survival probability only $e^{-16} \approx 1.13 \times 10^{-7}$ even at `m = 59`.
   - **Per-coset fixed-pivot odd shifts `Δ : Fin 32 → BitVec 59` (`(Δ L)[0] = 1`) work at every width `m ∈ {6, 8, 10, 12, ..., 59}`**: on every coset $L$, `max_L C_L^{cross} / 2^{m-1}` stays strictly below `1` (trending cleanly toward `0.50`), and `min_L good_odd / 2^{m-1}` trends cleanly to `e^{-1/2} ≈ 0.6065`.
   - **Weight cap calibration**: Weight `≤ 2` (`59` odd shifts/coset) FAILS across all $2^{126}$ odd-odd chunks ($\log_2(2^{131} P_{\mathrm{fail}}) = +51.6$). Weight `≤ 3` (`1,712` odd shifts/coset, `≤ 64` pairs) gives $\log_2(2^{131} P_{\mathrm{fail}}) = -2,172.8$; weight `≤ 4` (`32,568` odd shifts/coset, `~19,753` surviving/coset, `≤ 96` pairs) gives $\log_2(2^{131} P_{\mathrm{fail}}) = -43,695.0$.
3. **Exact 62-gate gated 5-to-32 demux (`oddOddGatedDemux 5`) & zero-duplication lifting**:
   - Using 31 two-gate split cells `(x, b) ↦ (x ^^ (x && b), x && b) = (x && !b, x && b)` (`31 AND + 31 XOR = 62` gates, zero `const` gates, zero LUTs), `oddOddGatedDemux 5` produces all 32 mutually exclusive gated minterms `m_L = s && decide (o[0..4] = L)` (exhaustively verified 64/64).
   - Building `cSel` once in `stage1 = (oLow5.append cSel).append guess58` avoids duplicating `cSel.cost`; composing with `stage2` (`62` gates) and `oddOddApplyPerCosetShifts Δ` (`(oddOddPerCosetPairs Δ).length ≤ 96` XOR gates) yields total exact overhead `62 + pairs.length + normCost ≤ 161` gates (saving up to `1,760` gates over unrestricted per-coset shifts and `7,147` gates over naive 6-input `lutLayer`), leaving `≥ 3,935` gates (`96.1%` of `4096`) for `cPar`.
4. **Well-posedness of `odd_odd_per_coset_parity_separator`**: Proved that under `hx`, `hz`, `∀ L, (Δ L)[0] = true`, and 2-collision-freeness `hcf`, `w ↦ (decorationSeed w chunkX chunkZ, oddOddPerCosetGuess Δ w)` is injective on `u64`, guaranteeing an unconstrained Boolean separator always exists.
5. **Four-child DAG decomposition (`scratch/blueprint.md` Rev 1)**: `odd_odd_bit5_rng_parity_spec` (provable now), `odd_odd_high59_of_per_coset_shift_circuit` (provable now), `odd_odd_per_coset_low_weight_shift` (open combinatorial crux), and `odd_odd_per_coset_parity_separator` (open 1-bit circuit `[CRUX]`). All 87 Lean/Mathlib/Cslib symbols verified via `lean_verifier_tool_bin` `#check` probe (`scratch/probe.lean`).


---

## 7. Formalization & Decomposition Record (`proof_scaffold.lean`)

### Mathematical Strategy
We formalize Strategy A + C on odd-odd chunks (`chunkX.getLsbD 0 = true`, `chunkZ.getLsbD 0 = true`) by proving BOTH provable reductions **completely inline and kernel-verified** inside `-- [START_PROOF]`, while delegating ONLY the two cleanly isolated open cruxes to `-- [START_SUBGOALS]`:
- **Inline Strategy C normalization (`hbit5_spec`, `[s1]`)**: Proves exact 5-bit coset invariance `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5` via `decorationSeed_xor_mask_setWidth` (`k := 0`), unfolds `decorationSeed`/`nextLongJ` symbolically along `oddOddRngSteps world` to extract `a[0] = b[0] = true`, `a[1] = r1[33]`, `b[1] = r3[33]`, and reduces `16 * chunkX * a + 16 * chunkZ * b` mod 64 to prove `world.getLsbD 5 = ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ oddOddRngBit1Parity world)`.
- **Inline Strategy A+C 62-gate gated-demux + sparse per-coset shift lifting (`hlift_per_coset`, `[s2]`)**: Constructs the 2-gate demux cell `(x, b) ↦ (x && !b, x && b)`, recursive layer `demuxCells k` (cost `2 * k`), recursive tree `gatedDemux d` (cost `2 * (2 ^ d - 1)`, `62` at `d = 5`), and sparse per-coset XOR layer `xorLayerOf (oddOddPerCosetPairs Δ)` (cost `(oddOddPerCosetPairs Δ).length ≤ 96`, proved using `Nodup` and one-hot minterm support + public `eval_xorList`). Assembles `stage1` (one copy of `cSel`), `stage2` (`62` gates), and `applyPerCosetShifts` (`≤ 96` gates) for exact total gate cost `cPar.cost + 62 + (oddOddPerCosetPairs Δ).length + oddOddBit5NormCost chunkX chunkZ ≤ 4096`, and proves bitwise surjectivity onto `world.extractLsb' 5 59` with `rs = [2 ^ 58]` and witness `oddOddPerCosetGuess Δ world`.

### Proposed Lemmas (`-- [START_SUBGOALS]`)
Only the 8 computable definitions needed by the subgoal signatures are hoisted to `-- [START_DEFINITIONS]` (`oddOddShift5`, `oddOddCosetIdx`, `oddOddPerCosetRep`, `oddOddPerCosetGuess`, `oddOddPerCosetPairs`, `oddOddRngSteps`, `oddOddRngBit1Parity`, `oddOddBit5NormCost`). Two genuinely separable, non-overlapping subgoals are delegated:
1. `odd_odd_per_coset_low_weight_shift`: Given odd `chunkX, chunkZ`, exhibits `Δ : Fin 32 → BitVec 59` with fixed pivot `∀ L, (Δ L).getLsbD 0 = true`, low-weight bound `(oddOddPerCosetPairs Δ).length ≤ 96`, and 2-collision-freeness `∀ world, decorationSeed world chunkX chunkZ ≠ decorationSeed (world ^^^ oddOddShift5 (Δ (oddOddCosetIdx world))) chunkX chunkZ`. (Pure circuit-free finite-function combinatorics; zero `LUTCircuit` or `4096` gate budgets.)
2. `odd_odd_per_coset_parity_separator`: Given odd `chunkX, chunkZ` and any `Δ` satisfying `hΔ0`, `hwt`, `hcf`, exhibits a **single-output** `cPar : LUTCircuit (64 + digitWidth [2 ^ 58]) 1` with `cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length + oddOddBit5NormCost chunkX chunkZ ≤ 4096` (remaining budget `∈ [3935, 4033]`) computing `oddOddRngBit1Parity world = r1[33] ^^ r3[33]` on `(decorationSeed world chunkX chunkZ, oddOddPerCosetGuess Δ world)`. (Well-posed/consistent by injectivity of `w ↦ (D(w), oddOddPerCosetGuess Δ w)` under `hx`, `hz`, `hΔ0`, `hcf`.)

### Integration Plan
Inside `-- [START_PROOF]`, after proving `hbit5_spec` (`[s1]`) and `hlift_per_coset` (`[s2]`) inline, we invoke `odd_odd_per_coset_low_weight_shift` to obtain `⟨Δ, hΔ0, hwt, hcf⟩`, pass it to `odd_odd_per_coset_parity_separator` to obtain `⟨cPar, hcost, heval⟩`, and apply `hlift_per_coset` with `mask5 := !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)` and `par := oddOddRngBit1Parity` to close `High59Unranker chunkX chunkZ 4096`.

### Divergence (Blueprint Fidelity & Crux Accounting)
Relative to `scratch/blueprint.md` (Rev 1), which listed 4 `[LEMMA]` steps (`[s1]`–`[s4]`):
- **Proved `[s1]` (`odd_odd_bit5_rng_parity_spec`) and `[s2]` (`odd_odd_high59_of_per_coset_shift_circuit`) directly inline** inside `-- [START_PROOF]` instead of delegating them as `:= sorry` children. This immediately kernel-verifies 100% of the provable Strategy A+C algebra and 62-gate gated-demux + sparse per-coset shift lifting machinery with zero `sorry`s, saves 2 unnecessary child dispatches, and keeps the 4 internal circuit-construction definitions (`demuxCell`, `demuxCells`, `gatedDemux`, `applyPerCosetShifts`) local via `Nat.rec` instead of hoisting them into the tree-wide shared header. (Note: any future prover of `[s3]`/`[s4]` needing `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5` can derive it in 10 lines from public `decorationSeed_xor_mask_setWidth` at `k := 0`, as done in `hlow5` of `proof_scaffold.lean`.)
- **Where the `[CRUX]` went**: Both open cruxes from `scratch/blueprint.md` are preserved verbatim in `-- [START_SUBGOALS]` — the open combinatorial 2-collision crux `[s3]` lives in child `odd_odd_per_coset_low_weight_shift`, and the open 1-bit GF(2) circuit `[CRUX]` `[s4]` lives in child `odd_odd_per_coset_parity_separator`.

### Semantic Self-Audit Summary
1. **Boundary/Degenerate inputs**: Checked canceling-mask odd-odd chunks `(1, 2^64-1)` and `(2^60+1, 1)`; `hΔ0` ensures `oddOddShift5 (Δ L) ≠ 0` on every coset; `≤ 96` cap (`wt ≤ 4`, 32,568 candidates/coset) avoids the falsified `wt ≤ 2` regime.
2. **Hypothesis completeness**: `hx`, `hz` explicit in `[s3]`; `hx`, `hz`, `hΔ0`, `hwt`, `hcf` all explicit in `[s4]` (guaranteeing injectivity/consistency and remaining gate budget `≥ 3935`).
3. **Anti-tautology & genuine progress**: 2 genuinely distinct non-overlapping subgoals (one circuit-free finite combinatorics, one 1-bit circuit promise separator); all algebraic normalization and 59-bit lifting discharged inline.
4. **Strict typing**: No `Nat` division/subtraction hazards; `toNat / 64` used only as 6-bit right shift.

---

## 8. Decomposition Review Notes (Commit Gate)
- **Approved architecture**: Inline Strategy C (`hbit5_spec`) + Strategy A+C 62-gate gated-demux and sparse per-coset XOR lifting (`hlift_per_coset`) cleanly bank all provable reductions and isolate two orthogonal, well-posed children (`odd_odd_per_coset_low_weight_shift` and `odd_odd_per_coset_parity_separator`).
- **Notes for downstream workers**:
  1. **Universal `Δ` caveat in `odd_odd_per_coset_parity_separator`**: Because `Δ` is universally quantified over all fixed-pivot low-weight 2-collision-free maps (`hΔ0`, `hwt`, `hcf`), any valid `cPar` that inspects only `w₀ := (o & 31) | (g << 6)` (which is `Δ`-independent) works uniformly, whereas if a sub-3935-gate separator could exist only for a specially structured shift `Δ*` (e.g., exploiting a differential property of `decorationSeed`), this child would be strictly stronger than `odd_odd_high59_unranker` (and would signal that `odd_odd_per_coset_low_weight_shift` must export that algebraic structure on `Δ*`). Note also that a `k`-bit projection check `K(D(w₀)) == K(o)` with `k ≤ 58` will generally collide with `K(D(w₁))` on generic `Δ` unless `K ∘ D` has a structural non-collision property.
  2. **Reusing inline `hbit5_spec`**: Downstream provers of `odd_odd_per_coset_parity_separator` can equate computing `oddOddRngBit1Parity world` with deciding `world.getLsbD 5` (i.e., `D(w₀) = o` vs `D(w₁) = o`) via the kernel-verified `hbit5_spec` proof visible in §3 Upstream Ancestor Sketches (paying at most 1 or 3 XOR/const gates).
  3. **Per-coset independence of `odd_odd_per_coset_low_weight_shift`**: The weight cap `(oddOddPerCosetPairs Δ).length ≤ 96` is immediately implied by exhibiting one per-coset odd shift `Δ L` of Hamming weight `≤ 4` (`32,568` candidates per coset) independently for each `L : Fin 32`.
