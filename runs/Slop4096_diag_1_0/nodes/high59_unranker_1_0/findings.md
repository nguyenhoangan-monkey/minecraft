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
