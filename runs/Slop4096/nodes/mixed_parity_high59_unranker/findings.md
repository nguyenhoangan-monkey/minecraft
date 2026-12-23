# Established Findings: `mixed_parity_high59_unranker`

## 1. Exact Target & Model Bounds
Target declaration:
```lean
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094
```
where `High59Unranker chunkX chunkZ 4094` asks for a mixed-radix list `rs : List Nat` (`0 < rs.prod ≤ 2^58`) and a `LUTCircuit (64 + digitWidth rs) 59` `cHigh` of `affineLUTCost ≤ 4094` such that for every `world : u64` there exists `g : Fin rs.prod` with
`bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world.extractLsb' 5 59`.

Verified structural constraints of the model (`Minecraft/Computability/Unranker.lean`, `Minecraft/Reference.lean`):
1. **No LUT loophole**: `LUTCircuit.exists_gf2` proves every `LUTCircuit` with `affineLUTCost ≤ 4094` compiles to a standard `Gf2Circuit` (`const`, `xor`, `and` gates only) of size `≤ 4094`.
2. **Tight bound on guess wire count**: Because `0 < rs.prod ≤ 2^58`, any `r = 1` entry contributes `0` to `digitWidth rs` (`Nat.clog 2 1 = 0`), and for every `r ≥ 2`, `Nat.clog 2 r / log₂ r ≤ 3 / log₂ 5 ≈ 1.29203` (achieved at `r = 5`). Thus `digitWidth rs ≤ 74` always (e.g. `5^24 * 4 < 2^58` gives `74` wires), so `cHigh` has at most `64 + 74 = 138` input wires.
3. **No degenerate mixed-parity chunk coordinates**: `(chunkX[0] ^^ chunkZ[0]) = true` guarantees that `v₂(16 * chunkX) = 4` (odd-even) or `v₂(16 * chunkZ) = 4` (even-odd). Hence the multiplier sum `16 * chunkX * a + 16 * chunkZ * b` never degenerates mod `2^64` (even when the even coordinate is `0` or `2^60`, where `16 * 2^60 ≡ 0 mod 2^64`). Verified empirically on `(1, 0)`, `(0, 1)`, `(1, 2^60)`, `(2^60 + 1, 0)`, `(2^63 + 1, 2)`, `(-1, 0)`, `(1, -2)`: in every case, `mask[4] = 1` and `(D ^^^ mask)[5]` differs from `w[5]` on `16–18 / 32` seeds.
4. **Sign-extension in `nextLongJ` is bijective**: `(hi32, lo32) ↦ ((hi32.signExtend 64 <<< 32) + lo32.signExtend 64)` maps `(hi32, lo32) ↦ ((hi32 - lo32[31]) << 32) | lo32`, which is a bijection `u32 × u32 → u64` (inverse `lo32 = a[0..31]`, `hi32 = a[32..63] + a[31]`). It introduces zero bias or entropy loss.

## 3. Concrete Routes Evaluated & Ruled Out

### 3.1 Forward, Partial-Bit, Approximate, and Meet-in-the-Middle Evaluation of `mix64` / `xSetSeed`
Even for the simplest mixed-parity case `(chunkX, chunkZ) = (1, 0)` (where `b` drops out completely, `o = (16 * a(w)) ^^^ w`), evaluating `decorationSeed` (or even a single bit of `a(w)`) exceeds the `4094`-gate budget by a wide margin:
- **64-bit constant multiplication costs** (`scratch/cone_and_cost.py`, counting exact `{const, xor, and}` gates at 5 gates/full adder):
  - `kMix1 = 0xbf58476d1ce4e5b9` (popcount 36, NAF weight 23): Wallace-tree lower bound `≥ 3,480` gates (`w=64`), `≥ 2,975` (`w=59`); Windowed-CSE `= 2,573` (`w=64`), `2,199` (`w=59`), `625` (`w=32`).
  - `kMix2 = 0x94d049bb133111eb` (popcount 29, NAF weight 23): Wallace-tree `≥ 3,230` (`w=64`), `≥ 2,715` (`w=59`); Windowed-CSE `= 2,867` (`w=64`), `2,399` (`w=59`), `638` (`w=32`).
  - `invA = 0x96de1b173f119089` (NAF weight 21): Wallace-tree `≥ 2,800`; Windowed-CSE `= 2,513` (`w=64`).
  - `invB = 0x319642b2d24d8ec3` (NAF weight 26): Wallace-tree `≥ 3,675`; Windowed-CSE `= 2,999` (`w=64`).
  - Four-Russians nibble slicing (`4`-bit or `6`-bit blocks) also remains `≥ 2,966` gates per 64-bit constant multiply. Even under an optimistic 8-adder-graph floor (`~1,800` gates/multiply), one `mix64` costs `~3,600+` gates (Windowed-CSE `5,440` gates) and `xSetSeed` (two `mix64` calls, `lo` and `hi`) costs **`~7,200+` gates** (Windowed-CSE **`10,880` gates**) before `next64` / `nextLongJ` (`~1,700` gates) or coset selection.
- **Exact cone-of-influence of a single output bit**:
  - For `mix64(x)[j]`, the smallest cone is `j = 0`: `x2[0..31]` (`w=32`, `~638`g) + `x1[0..58]` (`w=59`, `~2,199`g) `= ~2,837`g.
  - For `a(w)[1] = r2[33]` or any `a(w)[j]` (`j ≥ 1`, coming from `r1[32..63]` or `r2[32..63]`): `r1 = rotl(lo + hi, 17) + lo` rotates `(lo + hi)[47..63]` into bits `0..16` and carries up to bit `32`, so **every** bit of `a(w)` depends on all 64 bits of both `lo` and `hi` (`> 10,880` gates Windowed-CSE).
- **Approximate single-bit / truncated-carry evaluation with error-set unranking**:
  - Even dropping low carries in `x2 = z2 * kMix2` to approximate a single top bit `x2[63]` still sums `z2[63 - p]` over all 23 NAF positions `p` of `kMix2`, requiring all 64 bits of `x1` for both `lo` and `hi` (`2 * 2,573 = 5,146 > 4094` gates before `kMix2` even begins).
- **Meet-in-the-middle (guessing `lo` or `x1`)**:
  - Reconstructing `w` from `lo` via `mix64⁻¹` (`* invB` + `* invA`) costs `2,999 + 2,513 = 5,512 > 4094` gates alone (plus `lo` is 64 bits and `w[0..4]` fixes zero bits of `lo`).
  - Splitting at `x1` requires `x1 → w` (`* invA ≈ 2,513`g) plus `x1 → lo` (`* kMix2 ≈ 2,867`g) `= 5,380 > 4094` gates before touching `hi`.
- **Single-eval 2-coset adaptation**:
  - Besides requiring `≥ 12,600` gates (> `4094`) even for one forward evaluation on `(1, 0)`, a fixed mask `Δ = 32` (`g = w[6..63]`) expects `2^63 / 2^59 = 16` colliding pairs `D(w) = D(w ^^^ 32)`, so no function `P(o, w[6..63])` can recover `w[5]` without choosing a per-coset collision-free mask `Δ_L` (which also requires an unproved 2-collision bound `∑ C(|fiber|, 2) < 2^59 - 1`).

### 3.2 Whitebox footholds tested and ruled out
1. **`L30⁻¹` multi-bit flip invariants & carry firewalls** (`scratch/explore_decoration.py`, `scratch/explore_l30.py`, `N = 10,000` / `5,000`):
   - For `k ∈ {60, 61, 62, 63}`, `Δ = L30⁻¹(1 << k)` flips bits in `0..3`, changing the low-5-bit coset `w % 32` (already separated by `o[0..4]`, useless within a coset).
   - For `k = 59` (`Δ = 0x0800000020000000`, `low5 = 0`): `lo[0]` is 100% invariant (`dlo[0] = 0`), and `hi[0]` is invariant in `3,825/5,000 = 76.5%` carry-free cases of `s + kGolden`. For `k = 58` (`Δ = 0x0400000010000000`, `low5 = 0`), `lo[0]` flips deterministically (`dlo[0] = 1`, 100%).
   - **Obstruction**: `nextLongJ` discards `r1[0..31]` via `>>> 32`, killing the `7.82%` differential bias observed on `r1[0]` at `k = 59`. Across `a[1..63]` and `D[5..63]` on `(1, 0)`, maximum differential bias is only `2.64%` (`a[51]` / `D[55]`) for `k = 59` and `2.24%` (`a[57]` / `D[61]`) for `k = 58`; on `(0, 1)` (`b[1..63]`), `k = 59` drops to noise floor (`max dev = 0.01080` at `b[47]`, `N = 10,000`). Even conditioned on carry-free `s + kGolden`, **zero** bits of `dr1` or `da[1..63]` are always-0 or always-1.
   - **Carry-firewall blocks `x(j) = x0 ^^^ L30⁻¹(j << 52)`**: Freezing `x1[0..51]` only amortizes multi-seed brute-force search across a block; a stateless single-guess circuit `cHigh(o, g)` cannot carry state across guesses, and a `58`-bit guess `g` cannot encode both `59`-bit `w[5..63]` and `52`-bit precomputed `x1[0..51]`.
2. **Small differential image of `+ kGolden` (`|{s ^^^ (s + kGolden)}| < 2^35.6`)**:
   - `d(s) = s ^^^ (s + kGolden)` is a deterministic function of `s`, so every one of the `2^59` seeds `w[5..63]` has a valid `d(s)`. It eliminates zero candidates from a coset `W_L` and does not linearize `mix64(s + kGolden)` relative to `mix64(s)`. Direct covariance scan (`scratch/quadratic_and_b.py`, `N = 50,000`) between carry bits of `s + kGolden` and `a[1..63]` yields `max |cov| = 0.00353` (noise floor `~0.004`).
3. **Inverse of `rotl(lo + hi, 17) + lo` in `lo` & mod-3 structure (`3 ∣ 2^17 + 1`)** (`scratch/systematic_search.py`, `N = 50,000`):
   - Verified algebraically and empirically: since `2^64 ≡ 1 (mod 3)` and `2^17 ≡ -1 (mod 3)`, `r1 + hi ≡ c₁ - c₂ (mod 3)`, giving `Pr[(r1 + hi) % 3 = 0] = 0.6666` (`1`: `0.1674`, `2`: `0.1660`).
   - **Obstruction**: `nextLongJ` drops `r1[0..31]` (`>>> 32`), completely erasing the mod-3 correlation: `(a + hi) % 3` is flat uniform (`0.3325, 0.3355, 0.3321`), and `(D % 3, w % 3)` lies in `[0.1097, 0.1133]` (uniform `1/9 = 0.1111`). Moreover, inverting `lo → w` still costs `mix64⁻¹ ≈ 5,512 > 4094` gates.
4. **Non-power-of-two mixed-radix / Boolean tetrahedra / forbidden bit patterns** (`scratch/systematic_search.py`):
   - Exhaustive scan of all `59 × 63 = 3,717` pairs `(w[i], a[j])` and all `59 × 59 = 3,481` pairs `(w[i], D[j])` on `(1, 0)` (`N = 20,000`, expected `5000 ± 61`): zero forbidden or biased 2-bit patterns (`max dev = 0.01255` and `0.01045`, min count `4,749`).
   - Exhaustive scan of all `59 × 63` single-bit flips `w ↦ w ^^^ (1 << k)` (`N = 4,000`): max bias `0.03175` (exact random maximum noise floor `~0.032`).
   - Shifted GF(2) quadratic inner products `(w[5..63] >> sh) · D[5..63]` for `sh ∈ [-8, +8]` (`N = 50,000`): all within `[0.49772, 0.50306]` (`max dev = 0.00306`, noise floor).
5. **Mahler / Lucas (ANF mod 2) basis** (`scratch/anf_and_probes.py`):
   - Exact Möbius transform (GF(2) ANF = Mahler/Lucas mod-2 basis) of `a(w)[1]` and `D(w, 1, 0)[55]` on three 16-bit slices (`w[5..20]`, `w[48..63]`, `L30⁻¹(u << 44)`): degree `15–16 / 16` and term counts `32,629–32,976 / 65,536` (`50.0%` random density, zero sparsity).
6. **`o[0..5]`-only unrankers**:
   - Any unranker reading only `o[0..5]` fails information-theoretically unless `|W_{L,0}| = |W_{L,1}| = 2^58` *exactly* for all 32 cosets `L` (whereas random `a[1]` has discrepancy `≈ ±2^{29.5}`).
7. **Black-box / Random-function counting barrier**:
   - For any fixed `Gf2Circuit` `C` on `≤ 138` inputs of size `≤ 4094` with `rs.prod ≤ 2^58`, on a single coset `L`, `∑_x |{y ⊕ x : x ∈ S_C(y)}| = ∑_y |S_C(y)| ≤ 2^59 · 2^58`. By AM-GM, a uniform random `A_L : {0,1}^59 → {0,1}^59` satisfies `Pr[C works for A_L] ≤ 2^{-2^59}`. Since there are at most `(3 · 4232^2)^{4094} < 2^{110,000}` circuits of size `≤ 4094`, **no black-box argument** can prove `High59Unranker 1 0 4094` (any proof MUST exploit concrete whitebox structure of `mix64` + `Xoroshiro128++` + `^^^ w`).

## 4. Refutation Barrier (`--action=refute` Also Closed Under Known Methods)
- **No counting / fiber-size counterexample**: Truncating `D(w, 1, 0)` on coset `L = 0` (`2^16` seeds → `2^16` outputs, `scratch/systematic_search.py`) matches Poisson(1) closely (`0: 0.3665, 1: 0.3699, 2: 0.1832, 3: 0.0614, max = 7`, `32,538` colliding pairs vs expected `32,768`). On the full `2^59` coset, `max_o |D⁻¹(o)| ≈ 20 ≪ 2^58`.
- **Unconditional circuit lower bound barrier**: Proving `¬ High59Unranker 1 0 4094` in Lean implies proving that for *every* 2-collision-free mask `Δ_L` (expected `≈ 2^59 / e` such masks), the explicit single-output promise function `P_Δ(o, w / ⟨Δ_L⟩) = bit_Δ(w)` (which lies in `P`, computable in `~12,600` GF(2) gates) has `{const, xor, and}`-circuit complexity `> 4094` on `122` inputs (`> 33.5n` gates over `{const, xor, and}`, implying `> 16.8n` over `B₂`). This is more than `5×` beyond the best known unconditional Boolean circuit lower bound in complexity theory (`3.1n` over `B₂`, Li & Yang 2022).

## 5. What Remains Open for Future Planners
Every route above is closed. The same obstruction holds at budget `4096`. Any future attempt must pursue genuinely new territory outside §3–§4:
- **(Proof direction 1 — Circuit synthesis breakthrough)**: A novel sub-`4094`-gate GF(2) circuit computing a ≥30-bit digest of `decorationSeed` (jointly compressing both `mix64(s)` and `mix64(s + kGolden)` plus `nextLongJ` by a factor of `> 3×` below Windowed-CSE/Four-Russians) paired with a 3-collision coset bound.
- **(Proof direction 2 — Undiscovered exact whitebox algebraic invariant)**: A previously unknown exact algebraic/relational invariant jointly coupling `xSetSeed` (`kSilver, kGolden, kMix1, kMix2`), `nextLongJ`, and `(16 * chunkX * a + 16 * chunkZ * b) ^^^ w` that cuts `2^59` to `2^58` without evaluating `mix64` (and avoids all tested linear, quadratic, 2-bit tetrahedral, mod-3, Mahler/ANF, and `L30⁻¹` differential families).
- **(Refutation direction)**: Either a major new unconditional non-uniform circuit lower bound technique reaching `> 33.5n` over `{const, xor, and}`, or an unforeseen pathological mixed-parity `(chunkX, chunkZ)` with an extreme fiber `|D⁻¹(o)| > 2^58`.


---

## 6. Strategy A + C Decomposition Analysis (Blueprint Revision 1)
To bank all provable algebraic and circuit-lifting reductions into the proof DAG while isolating the open combinatorial and 1-bit circuit cruxes, we analyzed and verified the following 4-lemma Strategy A + C decomposition (full proofs and tables in `scratch/blueprint.md`; scripts in `scratch/verify_strategy_ac.py`, `scratch/verify_low_weight_shifts.py`, `scratch/verify_c2_and_falsification.py`; 54/54 Lean `#check` APIs verified in `scratch/probe.lean`):

1. **Strategy C Algebraic Normalization (`mixed_parity_algebraic_normal_form`, provable now)**:
   - Unfolds `StateM` and normalizes `nextLongJ`'s signed shift-add to `mixedParityNextLongJNorm hi32 lo32 = ((hi32 - lo32[31]) <<< 32) ||| lo32` (verified on all 64 edge cases; exposes `a[1] = r2[33]`, `b[1] = r4[33]`).
   - Truncates `(chunkX, chunkZ)` and `(a, b)` modulo `2^60` (since `16 * 2^60 ≡ 0 mod 2^64`), shrinking chunk space from `u64 × u64` to `BitVec 60 × BitVec 60`.
   - Proves the exact mixed-parity low-5-bit coset bijection `(mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5` (collisions never cross between the 32 cosets).
   - Companion mixed-parity symmetries verified: unified bit-5 formula `D[5] = w[5] ^^^ mask[5] ^^^ (if cx[0] then a[1] else b[1])`, and simultaneous negation `D(w, -cx, -cz) = D(w, cx, cz) ^^^ 0xFFFFFFFFFFFFFFE0`.
2. **Shift-Family Falsification & Optimization (Why Per-Coset Fixed-Pivot `wt ≤ 4` Wins)**:
   - **Global shift `Δ ≠ 0` is dead at small widths and unprovable from `C_2`**: `global_good = 0` at every `m ∈ {6, 8, 10, 12}` on `(1,0), (0,1), (1,2), (3,2)` (`e^-16` threshold requires `m ≥ 24`), and `∑ C_2(L) ≈ 16 · 2^59 > 2^59 - 1`.
   - **General non-shift pairing `τ_L` is unimplementable**: needs `Ω(2^58 / 58)` gates to reconstruct `if s then τ_L(u) else u`.
   - **Per-coset odd `wt ≤ 2` (`hiWeight ≤ 1`) is FALSE across all mixed-parity chunks**: `59` candidates/coset gives union-bound failure `2^119 · 32 · (1 - e^{-1/2})^59 ≈ 2.6 × 10^13 >> 1`, and already fails at `m = 6` (`0/6` on `(1,0)` and `(1,2)`).
   - **Per-coset odd `wt ≤ 4` (`hiWeight ≤ 3`, fixed pivot bit 0 = `w[5]`) is the sweet spot**: `32,568` candidates per coset (`≈ 19,753` expected valid shifts/coset), union-bound failure prob `< 10^{-13155}` across all `2^119` mixed-parity chunk maps, `max_C2_S4(L) < |S_{≤ 4}(m)|` holds at every `m ∈ {6, 8, 10, 12}` across all tested chunks (`127.6σ` pigeonhole margin at `m = 59`).
3. **158-Gate Sparse Per-Coset Lifting Reduction (`mixed_parity_high59_of_low_weight_shift_selector`, provable now)**:
   - Replaces naive 58×125 = 7,250-gate LUTs (and 990-gate/614-gate unrestricted per-coset lifting) with a **62-gate** 5-level gated minterm tree (`gatedMintermTree 5`, 31 AND + 31 XOR, exhaustively verified on all 64 inputs) + a **≤ 96-gate** sparse `xorList` layer (`∑_L hiWeight(Δ L) ≤ 32 × 3 = 96`), totaling at most **158 gates** (`3.86%` of `4094`) and preserving **3,936 gates** (`96.14%`) for `cSel`.
4. **Isolated Open Cruxes**:
   - `mixed_parity_exists_low_weight_odd_shift`: pure finite combinatorial shift existence on `BitVec 60 × BitVec 60` (zero circuits; implied by `C_{2, ≤ 4}(L) < 32,568`).
   - `mixed_parity_low_weight_coset_selector`: deterministic single-output (`1`-bit) GF(2) promise separator `cSel : LUTCircuit 122 1` at budget `3,936` gates (set-theoretically consistent by `hcf + hodd + hcoset`, constructively solvable at `~30,000` gates via `D(w_0) ≠ o`).
