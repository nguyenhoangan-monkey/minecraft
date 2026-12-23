# Diagnostic Target Findings: `high59_unranker_1_0` (`High59Unranker 1 0 4094`)

> **CRITICAL DIRECTIVE**:
> **Do NOT re-derive Strategy A (per-coset low-weight XOR pairing with `rs = [2^58]` and fixed XOR partners `w ⊕ Δ_L`).**
> Either find a **fundamentally different reduction/circuit** for `High59Unranker 1 0 4094`, or establish the **sharpest lossless reduction / formal obstruction**.

---

## 1. Why `(chunkX, chunkZ) = (1, 0)` Is the Single Diagnostic Target
At `(chunkX, chunkZ) = (1, 0)`, the second multiplier `b(w)` disappears completely:
```
decorationSeed w 1 0 = (16 * a(w)) ^^^ w
```
where `a(w) = nextLongJ(xSetSeed w) ||| 1` uses only the first two `next64` calls (`r1, r2`), cutting the RNG pipeline in half compared to general mixed-parity or odd-odd chunks.

Exact low-bit facts at `(1, 0)`:
- `(decorationSeed w 1 0).setWidth 5 = w.setWidth 5 ^^^ 16#5` (exact 5-bit coset bijection).
- `(decorationSeed w 1 0).getLsbD 5 = w.getLsbD 5 ^^ a(w).getLsbD 1 = w.getLsbD 5 ^^ r2.getLsbD 33`.
- Because `16 * 2^60 ≡ 0 (mod 2^64)`, the top 4 bits of `a(w)` are dead:
  `decorationSeed w 1 0 = ((16 : u64) * (a(w).setWidth 60).setWidth 64) ^^^ w`.

---

## 2. Salvaged Kernel-Verified Lossless Normalization (`hnorm_anf`)
From frozen `runs/Slop/nodes/mixed_parity_high59_unranker/proof_scaffold.lean` (kernel-verified with 0 `sorry`), reuse these definitions directly instead of re-proving `signExtend` removal or `BitVec 60` truncation:

```lean
def mixedParityXoroOut (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def mixedParityXoroStep (st : u64 × u64) : u64 × u64 :=
  let h := st.2 ^^^ st.1
  (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

def mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 :=
  let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32
  (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64
```
At `(1, 0)`, `decorationSeed w 1 0` reduces losslessly to:
```lean
let s0 := xSetSeed w
let r1 := mixedParityXoroOut s0
let r2 := mixedParityXoroOut (mixedParityXoroStep s0)
let a  := mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1
((16 : u64) * (a.setWidth 60).setWidth 64) ^^^ w
```
Full 0-`sorry` proof of `hnorm_anf` is archived at `runs/Slop/nodes/mixed_parity_high59_unranker/proof_scaffold.lean` (lines 69–238).

---

## 3. Already Ruled-Out Routes (Do Not Repeat)
From frozen `runs/Slop/nodes/mixed_parity_high59_unranker/findings.md` (full scripts in `runs/Slop/nodes/mixed_parity_high59_unranker/scratch/`):
1. **Strategy A (per-coset low-weight XOR pairing)**: Retired. Forces `rs = [2^58]` and fixed XOR partner `w ⊕ Δ_L`, throwing away mixed-radix `rs`, non-XOR pairings, and algebraic inversion structure, while creating two simultaneous unprovable walls (global 2-collision absence + 3,936-gate 1-bit separator).
2. **Direct evaluation of `mix64` / `xSetSeed` / `mix64⁻¹`**: Even with Windowed-CSE or Four-Russians, `mix64 ≈ 3,600–5,440` gates, `xSetSeed ≈ 7,200–10,880` gates (`> 4094`), `mix64⁻¹ ≈ 5,512` gates, and every bit of `a(w)` depends on all 64 bits of both `lo` and `hi`.
3. **Black-box counting**: No black-box argument on `a(w)` can prove `High59Unranker 1 0 4094` (a uniform random map fails with probability `≥ 1 - 2^{-2^59 + 110,000}`).
4. **Tested statistical / algebraic probes (all negative at `(1, 0)`)**:
   - `L30⁻¹` multi-bit flips (`k = 58, 59`): `nextLongJ`'s `>>> 32` kills low-bit invariants; max bias on `a[1..63]` is `2.64%`.
   - `+ kGolden` differential image: imposes zero constraint on `w` directly; max covariance with `a[1..63]` is `0.00353`.
   - Mod-3 identity on `r1 = rotl(lo + hi, 17) + lo`: erased by `>>> 32`.
   - 2-bit patterns `(w[i], a[j])`, `(w[i], D[j])`, single-bit flips, shifted GF(2) quadratic inner products, 16-bit Mahler/ANF slices: all uniform / dense random.
5. **Refutation barrier**: Fibers at `(1, 0)` are Poisson(1) (`max_o |D⁻¹(o)| ≈ 20 ≪ 2^58`); disproving `High59Unranker 1 0 4094` requires an unconditional `> 33.5n` GF(2) circuit lower bound.

---

## 4. Open Territory to Explore
- **Non-Strategy-A reductions** for `High59Unranker 1 0 4094` (e.g., mixed-radix `rs`, non-XOR pairings, multi-output / algebraic inversion structure, or lossless normal forms specific to `D(w) = (16 * a(w)) ^^^ w`).
- **Sharpest lossless reduction or formal obstruction**: If no sub-4094-gate circuit exists via known techniques, identify and formalize the sharpest lossless equivalence (without Strategy A's one-way lock-in) or exact formal obstruction.

---

## 5. Diagnostic Run `Slop4096_diag_1_0` (Started 2026-12-23)

### Startup and Skills Log
- Invoked `leap-smoke-test`: all three LEAP binaries resolved at `/Users/nguyenhoangan/.local/bin/{state_manager_bin,lean_verifier_tool_bin,lean_search_tool_bin}`. The single prescribed subagent dispatch failed at the host boundary (`Subagent type "lemma-informal-prover" is not allowed for this agent`; allowed types are `coder`, `explore`, `plan`), so `subagent: NONE` and smoke `verdict: FAIL`. Per the smoke skill, there was no retry and no substitute probe.
- Invoked/applied `orchestrator-lemma` for workspace inspection, graph lifecycle, claims, and submissions (graph inspected via `describe_workspace`, `get_node_report`, and `inspect`: 1 node, `high59_unranker_1_0`, phase `informal`, initially unclaimed). Subsequent role dispatches use allowed `coder` subagents instructed to invoke the corresponding phase `Skill`.
- Read salvaged context and archived results: `Minecraft/Reference.lean`, `Minecraft/Decoration/Definition.lean`, `Minecraft/Decoration/SeedSpace.lean`, `Minecraft/Computability/Unranker.lean`, `problem.lean`, existing `findings.md`, and the archived `mixed_parity_high59_unranker` findings and scaffold (`hnorm_anf` proof).

---

## 6. Kernel-Verified Lossless Reduction for `(1, 0)` (Session 2026-12-24)

Archived in `scratch/Reduction10.lean` (compiles via `lake env lean` with **0 `sorry`** and **only standard axioms** `propext, Classical.choice, Quot.sound` on every theorem — note `bv_decide` in Lean `v4.37.0-rc2` adds `_native.bv_decide.ax` LRAT native axioms, so all pure `BitVec` proofs here use `bv_omega` / `getLsbD` + finite `decide` instead):

- `multA10` / `mixedParityNormMultipliers`: exact 2-step `nextLongJ` normal form (`xoroOut10`, `xoroStep10`, `nextLongJNorm10`), proved from `nextLongJ` via `hnorm_anf_spec` (archived kernel-verified proof).
- `decorationSeed_1_0_norm`: `decorationSeed w 1 0 = (16 : u64) * a(w) ^^^ w`.
- `mul16_extractLsb_5_59`: `((16 : u64) * a).extractLsb' 5 59 = a.extractLsb' 1 59`.
- `high59_eq_xor_multA10` / `high59_eq_obs_xor_multAHi59`:
  `w.extractLsb' 5 59 = (decorationSeed w 1 0).extractLsb' 5 59 ^^^ multAHi59 w`
  where `multAHi59 w = a(w).extractLsb' 1 59` (bits `1..59` of `a`). Bit `0` of `a` (forced `1` by `||| 1`) never enters the target: it lands in bit `4` of `16*a` and is already known from `o`.
- `high59Unranker_of_multAHi59`: any `rs`, `cA` (`0 < rs.prod ≤ 2^58`) with
  `cA.program.cost affineLUTCost + 59 ≤ budget` unranking `multAHi59 world` lifts to `High59Unranker 1 0 budget` (59-gate `xorStage` XORing `o[5..63]`; verified `cost` and `eval`).
- `multAHi59_of_high59Unranker` (converse): `High59Unranker 1 0 budget` implies unranking `multAHi59` with cost `≤ budget + 59`.

### Toolchain notes for future provers
- `^`/`^^`/`^^^` precedence: `=` binds tighter than `^^` (`Bool.xor`), so parenthesize RHS `= (a ^^ b)` in lemmas.
- `state_manager_bin` is at `/Users/nguyenhoangan/.local/bin/state_manager_bin` (not on default Bash PATH). Node `high59_unranker_1_0` remains claimed from the earlier run (`processing: true`).

### Reflection pairing (`u' = (C_L - u) mod 2^59`, `C_L` odd) analysis — same two walls as Strategy A
- Involution is fixed-point-free and flips `u[0]`; each pair has unique even representative `r = 2g` (`g ∈ [0, 2^58)`, so `rs = [2^58]` uses the full guess budget).
- Candidate circuit `F(o, g)` computing `r` or `(C_L - r) mod 2^59` and muxing on a selector `b_sel = h(o, r)` costs only `~1,520` gates overhead (5-bit `C_L` demux `~990` gates + 59-bit subtractor `~348` gates + mux `177` gates), leaving `~2,574` gates for `h`.
- Necessary condition for `h` to exist: no reflection pair `{r, C_L - r}` collides under `u ↦ (D >> 5)`. On a coset (`N = 2^59` points mapping to `2^59` outputs), expected colliding pairs per fixed odd `C_L` is `1/2` (survival prob `≈ e^{-1/2} ≈ 0.607` for random maps), so **set-theoretically** many good `C_L` exist per coset — but proving collision-freeness for explicit constants requires ruling out collisions across `2^58` pairs (no feasible kernel/analytic proof for SplitMix64).
- Even granting collision-free `C_L`, the residual selector `h(o, r)` must compute `u[0]` on the promise set; the trivial circuit (evaluate `D` at both candidates `L + 32*r` and `L + 32*(C_L - r)` and compare) costs `~25,000` gates. A `≤ 2,574`-gate separator is the same cryptographic circuit-complexity barrier as Strategy A's `cSel`.

---

## 7. Raw PRNG Slice Decomposition of the Reduced Target (Session 2026-12-24, Turn 2)

Added to `scratch/Reduction10.lean` (compiles warning-free via `lake env lean` in ~3.6s, **0 `sorry`**, **only `propext, Classical.choice, Quot.sound`** on all six main theorems):
- `firstR1 w = mixedParityXoroOut (xSetSeed w)` and `secondR2 w = mixedParityXoroOut (mixedParityXoroStep (xSetSeed w))` (the two `next64` outputs `r1, r2` whose top 32 bits form `hi32, lo32`).
- `hiAdj10 w = (firstR1 w).extractLsb' 32 32 - (if ((secondR2 w).extractLsb' 32 32).getLsbD 31 then 1#32 else 0#32)`.
- `multAHi59_low31` (kernel-verified): `(multAHi59 w).extractLsb' 0 31 = (secondR2 w).extractLsb' 33 31`.
  **The first 31 bits of the target (`a[1..31]`) depend only on the second RNG output `r2[33..63]` — `r1` does not enter them at all.**
- `multAHi59_high28` (kernel-verified): `(multAHi59 w).extractLsb' 31 28 = (hiAdj10 w).extractLsb' 0 28`.
  **The remaining 28 bits (`a[32..59]`) are bits `0..27` of `r1[32..63] - r2[63]` (top 32 bits of `r1` minus the single sign/carry bit `r2[63]`).**

So `High59Unranker 1 0 4094` (via the 59-gate `multAHi59` equivalence) is equivalent to unranking jointly `r2[33..63]` (31 bits) and `(r1[32..63] - r2[63])[0..27]` (28 bits) with `rs.prod ≤ 2^58` guesses.

### Low-degree GF(2) selector bias probe (negative)
- Tested 20,000 random degree-≤2 GF(2) forms (two linear masks + two random quadratic monomials in bits of `D`) against target bit `u[0] = w[5]` on coset `L = 0`, `N = 2^21` worlds per form (`scratch/probe_quad.c`).
- Max |z| = 4.6238 (multiple-testing unadjusted p ≈ 0.077). Independent validation of that exact best form on fresh `N = 2^26` worlds gave `z = 1.5437` (pure noise floor).
- Conclusion: no exploitable quadratic GF(2) separator signal for `w[5]` in `D` — consistent with PRNG random behavior.

---

## 8. Fiber Injectivity & Half-Space Cover Boundary (Session 2026-12-24, Turn 3)

Kernel-verified in `scratch/Reduction10.lean` (0 `sorry`, 0 warnings, standard axioms only):
- `eq_of_D_eq_of_high59_eq`: `high59` (`world.extractLsb' 5 59`) is **injective on every fiber of `D(·, 1, 0)`** — if `D(w₁) = D(w₂)` and `high59(w₁) = high59(w₂)` then `w₁ = w₂` (uses `low5_1_0`: low 5 bits of `D` fix low 5 bits of `w`).
- `attainableImage_card_le`: for every `rs`, `cHigh`, and `o`, the image `attainableImage rs cHigh o` (a `Finset (BitVec 59)`) has cardinality `≤ rs.prod ≤ 2^58` — i.e., **at most half of the `2^59` possible target values**.
- `high59Unranker_fiber_subset` / `mem_attainableImage_iff`: `High59Unranker` is **exactly** the existence of `rs` (`0 < rs.prod ≤ 2^58`) and `cHigh` (`cost ≤ budget`) such that `high59(w) ∈ attainableImage rs cHigh (D w)` for all `w`. Together with fiber injectivity, `|S_o| = |D⁻¹(o)|` (fiber cardinality) and each `S_o` must be a subset of the size-`≤ 2^58` attainable set.
- Note: `Minecraft/Decoration/Statements.lean` contains `decoration_seed_odd_chunk_proof := by sorry`; importing/using any such unproved declaration would taint the proof with `sorryAx` and fail a zero-sorry audit. No existing library theorem proves `High59Unranker 1 0 4094`.

---

## 9. Kernel-Verified Fiber Parity Obstruction via Explicit Full-64-Bit Collisions (Turn 4)

New formal obstruction theorems for `High59Unranker 1 0 4094`, archived in `scratch/FiberParityObstruction.lean` (compiles with exit code 0 in ~24s wall, **0 `sorry`**, **0 warnings**, and **only `propext, Classical.choice, Quot.sound`** on every theorem):

### Explicit collision witnesses
- Used parallel distinguished-point random walks on `D(·, 1, 0)` (`scratch/find_collisions.c`, data in `scratch/collisions.txt`; note `D(w) ≡ w (mod 16)` so DP bits must avoid bits `0..3`, e.g. use bits `20..41`) to find **59 explicit pairs of `u64` worlds `(w₁, w₂)` with full 64-bit collisions `D(w₁) = D(w₂)`** whose `high59` differences `d_k = (u₁ ⊕ u₂)` have **rank 59 over `GF(2)`** (span all of `GF(2)^59`).
- Each pair's collision and difference identity is proved in Lean by pure kernel `decide` (e.g. `col_ok_0`, `diff_ok_0`).
  **Toolchain warning**: `by decide` is axiom-pure (`propext, Classical.choice, Quot.sound` only), whereas `bv_decide` in `v4.37.0-rc2` adds `_native.bv_decide.ax` LRAT native axioms (use `bv_omega` or `getLsbD`/`decide` for pure `BitVec` proofs instead).

### Proved obstruction theorems
- `exists_colliding_pair_diff_parity`: **for every nonzero parity mask `m : BitVec 59`, there exist explicit `w₁, w₂` with `D(w₁,1,0) = D(w₂,1,0)`, `w₁ ≠ w₂`, and `gf2InnerProduct m (high59 w₁) ≠ gf2InnerProduct m (high59 w₂)`** (proved via a 59-index GF(2) unit-vector combination certificate `unitComb_spec`).
- `no_function_of_D_computes_parity`: for every nonzero `m`, **no function `f : u64 → Bool` of `D` alone satisfies `f(D(w)) = gf2InnerProduct m (high59 w)` on all worlds**.
- `no_lutCircuit64_computes_parity`: consequently **no `LUTCircuit 64 1` of ANY gate size** (reading only observation wires, zero guess dependence) computes any nonzero parity of `world.extractLsb' 5 59` from `D`.
  - Practical consequence for circuit construction: no nonzero parity of `high59` can be constant across all guess candidates or across a single-output sub-circuit reading only `o`; every nonzero linear functional of the target must genuinely mix `g` or nonlinearly mix `o`.
- `no_unit_guess_unranker`: `rs.prod ≤ 1` (a deterministic single-candidate decoder with at most one guess value) cannot unrank `high59` at **any** gate budget (explicit fiber has at least 2 distinct targets).

---

## 10. Unconditional Parity-Variation Theorems for Any Unranker (Turn 5)

Appended to `scratch/FiberParityObstruction.lean` (whole file compiles exit 0 in ~24s, **0 `sorry`**, **0 warnings**, only `propext, Classical.choice, Quot.sound` on every theorem):
- `high59Unranker_output_parity_must_vary`: if `High59Unranker 1 0 budget` holds via `(rs, cHigh)` (budget irrelevant for this property!), then for **every nonzero parity mask `m : BitVec 59`**:
  1. there exist an observation `o` and guesses `g₁, g₂` with `gf2InnerProduct m (out o g₁) ≠ gf2InnerProduct m (out o g₂)`;
  2. **no** function `b : u64 → Bool` satisfies `gf2InnerProduct m (out o g) = b(o)` for all `o, g`.
- `unranker_function_parity_must_vary`: pure functional version for **any** function `F : u64 → Fin N → BitVec 59` covering `high59` on fibers — for every nonzero `m`, `g ↦ gf2InnerProduct m (F o g)` must be non-constant at some `o`.

### Direct consequence for circuit architectures (rules out all affine-in-guess designs at `rs.prod ≤ 2^58`)
Any `cHigh` whose output is an affine function of the guess bits, `F(o, g) = L(g) ⊕ b(o)` with `L` GF(2)-linear from `≤ 58` guess dimensions into `BitVec 59` (so `Im L` has codimension `≥ 1`, giving a nonzero mask `m` in `ker Lᵀ`), has `gf2InnerProduct m (F o g) = const ⊕ gf2InnerProduct m (b(o))` — a function of `o` alone, **contradicting `high59Unranker_output_parity_must_vary`**. Thus no linear-in-`g` or affine-hyperplane-per-observation circuit (e.g. raw pass-through `g`, XOR-mask `g`, linear demux combinations of guess wires) can prove `High59Unranker 1 0 4094` regardless of cost. Output dependence on `g` must be nonlinear (or non-affine in parity).
