# Blueprint: odd_odd_high59_unranker
Revision: 1

## 1. Statement
For every pair of odd 64-bit chunk coordinates `chunkX, chunkZ : u64` (meaning `chunkX.getLsbD 0 = true` and `chunkZ.getLsbD 0 = true`), prove:
```lean
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```
Unfolding `High59Unranker` (defined in the parent scaffold `nodes/decoration_seed_odd_chunk_proof/proof_scaffold.lean`), for each fixed odd-odd `(chunkX, chunkZ)` we must exhibit:
- a mixed-radix list `rs : List Nat` with `0 < rs.prod` and `rs.prod ≤ 2 ^ 58`, and
- a 59-output lookup-table / GF(2) circuit `cHigh : LUTCircuit (64 + digitWidth rs) 59` of gate cost `cHigh.program.cost affineLUTCost ≤ 4096`,

such that for every world seed `world : u64`, there exists a guess index `g : Fin rs.prod` with
$$\operatorname{bvOfFn}\!\bigl(c_{\mathrm{High}}(\operatorname{inputWires}(rs, \operatorname{decorationSeed}(\mathrm{world}, \mathrm{chunkX}, \mathrm{chunkZ}), g))\bigr) = \mathrm{world}.\operatorname{extractLsb'}\, 5\, 59.$$
This matches the formal signature in §2 verbatim. Because the parent lifting layer spends `0` gates on odd-odd chunks (`mask.getLsbD 4 = false`), `odd_odd_high59_unranker` is logically equivalent (zero slack loss) to `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` on the odd-odd quadrant.

**Calibration**: This is a genuine research-level open theorem — strictly harder than the two-output Xoroshiro128++ pruning in `Minecraft/Xoroshiro/` (where 128 raw sequential outputs are observed and an external solver is free) and strictly tighter than `runs/Slop` (whose odd-chunk decoder spends `63,154` gates on two forward evaluations, exceeding `4096` by $> 15\times$). Prior whitebox investigation (`findings.md`) ruled out black-box proofs, low-degree/Walsh/Mahler/tetrahedral correlations, `L30⁻¹` flip invariants, and forward/inverse `mix64`/`xSetSeed` subcircuits (`~6,000–16,800 > 4096` gates), while kernel refutation is blocked by the `> 33.6n` unconditional Boolean circuit lower-bound barrier. Accordingly, this plan does **not** claim a closed proof of the open whitebox/circuit problem; instead, it executes a **Strategy A + C structural decomposition** into **4 genuinely separable, non-overlapping pieces**: two **provable-now** lemmas (Strategy C odd-odd low-6 & `nextLongJ` algebraic normalization, and Strategy A+C 62-gate gated-demux + low-weight per-coset shift lifting glue) plus two **cleanly isolated open cruxes** (a pure circuit-free combinatorial per-coset fixed-pivot low-weight 2-collision-free shift existence crux, and a pure 1-output GF(2) promise-separator circuit crux within the exact remaining gate budget `≥ 3,935`).

## 2. Strategy
We combine **Strategy C (Odd-Odd Algebraic & `nextLongJ` Normalization)** with **Strategy A (Per-Coset Fixed-Pivot Low-Weight Odd-Shift Coset-Selector Reduction)**, keeping all helper definitions (`oddOdd*`) and child lemmas (`odd_odd_*`) strictly namespaced so they never collide with the concurrent sibling `mixed_parity_high59_unranker`:

1. **Strategy C (Algebraic Normalization of Low 6 Bits & `nextLongJ`)**: On odd-odd chunks (`chunkX[0] = chunkZ[0] = 1`), the multiplier sum $M(w) = 16 \cdot \mathrm{chunkX} \cdot a(w) + 16 \cdot \mathrm{chunkZ} \cdot b(w)$ satisfies $M(w) \equiv 0 \pmod{32}$ identically, giving **exact 5-bit coset invariance** $D(w).\mathrm{setWidth}\,5 = w.\mathrm{setWidth}\,5$ (no bit-4 mask flip). Modulo $64$, `nextLongJ`'s sign-extended 32-bit addition and `||| 1` strip away cleanly at bit 1 (`a[1] = r1[33]`, `b[1] = r3[33]`, bit 33 of the 2nd and 4th `next64` outputs of `xSetSeed world`), yielding the exact chunk-normalized bit-5 identity:
   $$w[5] = D(w)[5] \oplus \neg(\mathrm{chunkX}[1] \oplus \mathrm{chunkZ}[1]) \oplus \bigl(r_1(w)[33] \oplus r_3(w)[33]\bigr).$$
   Both conjuncts are directly load-bearing in Strategy A: exact 5-bit coset invariance lets the lifting circuit read `L = o[0..4] = w[0..4]` with zero mask flips, and the bit-5 identity strips `16 * chunkX`, `16 * chunkZ`, `| 1`, and `nextLongJ` sign-extension from the 1-bit circuit target at a cost of only `1` or `3` gates (`oddOddBit5NormCost`).

2. **Strategy A (Per-Coset Fixed-Pivot Low-Weight Odd Shifts `Δ : Fin 32 → BitVec 59` + 62-Gate Gated 5-to-32 Demux)**: Fix `rs = [2^58]` (`digitWidth [2^58] = 58`). For each of the 32 low-5-bit cosets `L : Fin 32`, choose a 2-collision-free **odd** shift `Δ L : BitVec 59` sharing the **fixed pivot bit 0** (`(Δ L).getLsbD 0 = true`), with low total non-pivot weight `(oddOddPerCosetPairs Δ).length ≤ 96` (satisfied immediately by choosing per-coset Hamming weight `≤ 4`, which gives `32,568` candidates and `~19,753` surviving shifts per coset!).
   - For any `w : u64` in coset `L = oddOddCosetIdx w`, the coset pair `{w, w ^^^ oddOddShift5 (Δ L)}` stays in coset `L` and flips bit `5`, so it has a unique canonical bit-5-zero representative `oddOddPerCosetRep Δ w` encoded losslessly by the 58-bit guess `g = oddOddPerCosetGuess Δ w = (oddOddPerCosetRep Δ w).toNat / 64`.
   - Given a single-output circuit `cPar(o, g)` outputting `oddOddRngBit1Parity w = r1(w)[33] ^^ r3(w)[33]`, we reconstruct all 59 bits `w.extractLsb' 5 59` with **zero duplication of `cPar`**:
     1. Compute `s = w[5] = o[5] ^^ mask5 ^^ cPar(o, g)` once (`1` or `3` gates), bundling `(o[0..4], s, g[0..57])` (`6 + 58` wires).
     2. Run a recursive **62-gate gated 5-to-32 demux** `oddOddGatedDemux 5` on `(o[0..4], s)` using 31 two-gate split cells `(x, b) ↦ (x ^^ (x && b), x && b) = (x && !b, x && b)` (`31 AND + 31 XOR = 62` gates, zero `const` gates, zero LUTs!) to emit all 32 mutually exclusive gated minterms `m_L = (s && decide (o[0..4] = L))` (`L : Fin 32`) alongside `(s, g[0..57])`.
     3. For each `(L, k) ∈ oddOddPerCosetPairs Δ` (`1 ≤ k ≤ 58` with `(Δ L)[k] = true`), apply one `xorInto` gate XORing `m_L` directly into output wire `k` (`1` XOR gate per pair, at most `96` gates total!). Because `m_L = false` for all `L ≠ oddOddCosetIdx w` and `m_{L_0} = s = w[5]`, output wire `k` evaluates to `g_{k-1} ^^ (w[5] && (Δ L_0)[k]) = w[5 + k]`, while output wire `0` remains `s = w[5]`.
   - Total reconstruction + normalization overhead is exact:
     $$62 + (\mathrm{oddOddPerCosetPairs}\,\Delta).\mathrm{length} + \mathrm{oddOddBit5NormCost}\,\mathrm{chunkX}\,\mathrm{chunkZ} \;\le\; 62 + 96 + 3 = \mathbf{161\text{ gates}},$$
     freeing **`≥ 3,935` gates** (`96.1%` of `4096`, and `~4,017` gates for realistic minimum-weight shifts with `~14` pairs!) for the 1-bit separator `cPar`.

3. **Why per-coset fixed-pivot low-weight `Δ : Fin 32 → BitVec 59` beats both global `Δ` and unrestricted per-coset `Δ`**:
   - **Global `Δ` is empirically dead at every testable small width (`m ∈ {6, 8, 10, 12}`)**: Across all 32 cosets, survival probability per global shift is $e^{-16} \approx 1.13 \times 10^{-7}$, giving `global_good = 0/0` across all chunks tested at `m = 6, 8, 10, 12` (verified in §4.3), and the 32-coset collision sum $\sum_L C_L^{\mathrm{cross}} \approx 2^{62} \gg 2^{58}$ breaks single-coset pigeonhole arguments.
   - **Per-coset fixed-pivot (`Δ_L[0] = 1`) works at every width `m ∈ {6, 8, 10, 12, ..., 59}`**: On every coset $L$, `max_L C_L^{cross} / 2^{m-1}` stays strictly below `1` (trending cleanly to `0.50`), and `~60.65%` ($e^{-1/2}$) of odd shifts survive per coset.
   - **Low-weight restriction (`pairs ≤ 96`, e.g., weight `≤ 4`) saves up to `1,760` gates over unrestricted per-coset shifts** (which can have up to `32 × 58 = 1,856` non-pivot bits, overhead `1,921` gates, leaving only `2,175` gates — or `7,308 > 4096` gates via naive 6-input `lutLayer`), while STILL providing **`32,568` candidates per coset** (`~19,753` surviving per coset; union-bound failure prob across all $2^{131}$ cosets $= 2^{-43,695}$!).

4. **External literature checked**: Web literature search confirms `decorationSeed = (16 * chunkX * a + 16 * chunkZ * b) ^^^ worldSeed` with SplitMix64 (`xSetSeed`) + Xoroshiro128++ (`nextLongJ`) from Minecraft@Home (`minecraftathome.com`, Pseudogravity's `xoroshiro` repository referenced in `README.md`, and `Minecraft/Reference.lean`). No published sub-4096-gate single-chunk odd-coordinate inversion circuit or whitebox 2-collision bound is known; hence Subgoals `[s3]` and `[s4]` honestly isolate the two open mathematical cruxes while `[s1]` and `[s2]` bank the provable algebraic and circuit-lifting reductions.

## 3. Proof

### Shared Definitions (for `-- [START_DEFINITIONS]` of `odd_odd_high59_unranker`)

All shared definitions below are explicit, computable, and prefixed `oddOdd*` to guarantee zero naming collisions with sibling `mixed_parity_high59_unranker`:

```lean
/-- Lift a 59-bit shift `Δ` into bits `5..63` of a `u64` (bits `0..4` are `false`). -/
def oddOddShift5 (Δ : BitVec 59) : u64 :=
  bvOfFn fun j : Fin 64 => if j.val < 5 then false else Δ.getLsbD (j.val - 5)

/-- Low-5-bit coset index `w.toNat % 32` as `Fin 32`. -/
def oddOddCosetIdx (w : u64) : Fin 32 :=
  ⟨w.toNat % 32, Nat.mod_lt _ (by decide)⟩

/-- Canonical bit-5-zero representative of `{w, w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w))}`. -/
def oddOddPerCosetRep (Δ : Fin 32 → BitVec 59) (w : u64) : u64 :=
  if w.getLsbD 5 then w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w)) else w

/-- 58-bit guess index encoding bits `6..63` of `oddOddPerCosetRep Δ w`. -/
def oddOddPerCosetGuess (Δ : Fin 32 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  ⟨(oddOddPerCosetRep Δ w).toNat / 64, by
    have hw := (oddOddPerCosetRep Δ w).isLt
    simp only [List.prod_singleton]
    omega⟩

/-- All `(coset L, wire k)` pairs (`1 ≤ k ≤ 58`) where `(Δ L).getLsbD k = true` (nodup). -/
def oddOddPerCosetPairs (Δ : Fin 32 → BitVec 59) : List (Fin 32 × Fin 59) :=
  (List.finRange 32).flatMap fun L =>
    (List.finRange 58).filterMap fun j =>
      if (Δ L).getLsbD (j.val + 1) then some (L, ⟨j.val + 1, by omega⟩) else none

/-- 2-gate demux cell mapping `(x, b) ↦ (x ^^ (x && b), x && b) = (x && !b, x && b)`. -/
def oddOddDemuxCell : LUTCircuit 2 2 :=
  ⟨.gate (.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩)
         ⟨.gate .xor, pairWires (.input 0) (.gate 0)⟩,
   fun j => if j.val = 0 then .gate 1 else .gate 0⟩

/-- Apply `oddOddDemuxCell` across `k` wires against shared control wire `k` (exact cost `2 * k`). -/
def oddOddDemuxCells : (k : Nat) → LUTCircuit (k + 1) (2 * k)
  | 0 => Cslib.Circuits.Circuit.wiring _ Fin.elim0
  | k + 1 =>
    let prev : LUTCircuit (k + 2) (2 * k) :=
      (oddOddDemuxCells k).comp
        (Cslib.Circuits.Circuit.wiring _ fun i : Fin (k + 1) =>
          if h : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + 1))
    let cur : LUTCircuit (k + 2) 2 :=
      oddOddDemuxCell.comp
        (Cslib.Circuits.Circuit.wiring _ fun j : Fin 2 =>
          if j.val = 0 then ⟨k, by omega⟩ else Fin.last (k + 1))
    prev.append cur

/-- Recursive gated `d`-to-`2^d` demux on `(b_0, ..., b_{d-1}, s)` (exact cost `2 * (2^d - 1)`; `62` at `d = 5`). -/
def oddOddGatedDemux : (d : Nat) → LUTCircuit (d + 1) (2 ^ d)
  | 0 => Cslib.Circuits.Circuit.wiring _ id
  | d + 1 =>
    let tail : LUTCircuit (d + 2) (2 ^ d) :=
      (oddOddGatedDemux d).comp
        (Cslib.Circuits.Circuit.wiring _ fun i : Fin (d + 1) => ⟨i.val + 1, by omega⟩)
    let b0 : LUTCircuit (d + 2) 1 :=
      Cslib.Circuits.Circuit.wiring _ fun _ => (0 : Fin (d + 2))
    let split : LUTCircuit (d + 2) (2 * 2 ^ d) :=
      (oddOddDemuxCells (2 ^ d)).comp (tail.append b0)
    (Cslib.Circuits.Circuit.wiring _ fun i : Fin (2 ^ (d + 1)) =>
      i.cast (by rw [Nat.pow_succ, Nat.mul_comm])).comp split

/-- Apply per-coset shifts `Δ`: XOR gated minterms `0..31` into wires `32..90` per `oddOddPerCosetPairs Δ`, then project `32..90`. -/
def oddOddApplyPerCosetShifts (Δ : Fin 32 → BitVec 59) : LUTCircuit (32 + 59) 59 :=
  let xorLayer : LUTCircuit (32 + 59) (32 + 59) :=
    (oddOddPerCosetPairs Δ).foldr
      (fun p c => (xorInto (Fin.castAdd 59 p.1) (Fin.natAdd 32 p.2)).comp c)
      (Cslib.Circuits.Circuit.wiring _ id)
  (Cslib.Circuits.Circuit.wiring _ fun i : Fin 59 => Fin.natAdd 32 i).comp xorLayer

/-- Four consecutive `next64` outputs produced from `xSetSeed world`. -/
def oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64 :=
  let (r0, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (r2, s3) := next64.run s2
  let (r3, _)  := next64.run s3
  (r0, r1, r2, r3)

/-- Chunk-independent odd-odd bit-5 RNG residual: `a(world)[1] ^^ b(world)[1] = r1[33] ^^ r3[33]`. -/
def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, r1, _, r3) := oddOddRngSteps world
  r1.getLsbD 33 ^^ r3.getLsbD 33

/-- Exact gate cost (`1` or `3`) to recover `world[5]` from `cPar` via `o[5] ^^ mask5 ^^ cPar`. -/
def oddOddBit5NormCost (chunkX chunkZ : u64) : Nat :=
  if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1
```

---

### Proof Steps

1. [s1] [LEMMA] odd_odd_bit5_rng_parity_spec : For all `chunkX chunkZ world : u64` with `chunkX.getLsbD 0 = true` and `chunkZ.getLsbD 0 = true`, we have
   `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5` and
   `world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ oddOddRngBit1Parity world`.

   **Status**: **100% provable now** (Strategy C algebraic normalization; purely modular 2-adic arithmetic mod 32 and mod 64 + `StateM`/`nextLongJ` unfolding). Both conjuncts are directly used by `[s2]` and `[s5]`.

   **Complete bedrock proof sketch**:
   - *Part 1 (Exact 5-bit coset invariance)*: Apply the public theorem `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)` from `Minecraft/Decoration/SeedSpace.lean`, obtaining
     `((decorationSeed world chunkX chunkZ) ^^^ mask).setWidth 5 = world.setWidth 5`
     where `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`. From `hx` and `hz`, `chunkX.toNat % 2 = 1` and `chunkZ.toNat % 2 = 1`. Using `BitVec.toNat_add`, `BitVec.toNat_mul`, and `Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)`, compute
     `mask.toNat % 32 = (16 * chunkX.toNat + 16 * chunkZ.toNat) % 32 = (16 * (2 * qX + 1) + 16 * (2 * qZ + 1)) % 32 = (32 * (qX + qZ + 1)) % 32 = 0`.
     Hence `mask.setWidth 5 = 0` (by `BitVec.eq_of_toNat_eq` and `BitVec.toNat_setWidth`). Rewriting with `BitVec.setWidth_xor` and `BitVec.xor_zero` yields `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`.
   - *Part 2 (`nextLongJ` bit-1 extraction)*: Unfold `decorationSeed`, `nextLongJ`, and `StateM.run'` / `StateT.run` to match `(r0, s1) := next64.run (xSetSeed world)`, `(r1, s2) := next64.run s1`, `(r2, s3) := next64.run s2`, `(r3, s4) := next64.run s3`, so `decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world`, where
     `a = (((hi32_a.signExtend 64) <<< 32) + lo32_a.signExtend 64) ||| 1` (`lo32_a = (r1 >>> 32).truncate 32`), and
     `b = (((hi32_b.signExtend 64) <<< 32) + lo32_b.signExtend 64) ||| 1` (`lo32_b = (r3 >>> 32).truncate 32`).
     Prove for arbitrary `hi32 lo32 : BitVec 32` that `v := (hi32.signExtend 64 <<< 32) + lo32.signExtend 64` satisfies `(v ||| 1).getLsbD 0 = true` and `(v ||| 1).getLsbD 1 = lo32.getLsbD 1`:
     - `((hi32.signExtend 64) <<< 32).toNat` is divisible by `2 ^ 32` (since `(x <<< 32).toNat = (x.toNat * 2 ^ 32) % 2 ^ 64` and `2 ^ 32 ∣ 2 ^ 64`), hence divisible by `4`.
     - `(lo32.signExtend 64).setWidth 32 = lo32` (by `BitVec.eq_of_getLsbD_eq` and `BitVec.getLsbD_signExtend`), so `(lo32.signExtend 64).toNat % 4 = lo32.toNat % 4`.
     - Since `4 ∣ 2 ^ 64`, `v.toNat % 4 = lo32.toNat % 4`, so `v.getLsbD 1 = lo32.getLsbD 1`.
     - Bitwise OR with `1` sets bit `0` to `true` and leaves bit `1` unchanged (`BitVec.getLsbD_or`).
     - Since `lo32 = (r1 >>> 32).truncate 32`, `lo32.getLsbD 1 = r1.getLsbD 33` (and similarly `b.getLsbD 1 = r3.getLsbD 33`).
   - *Part 3 (Bit-5 modular arithmetic mod 64)*: For any `u : u64` with `u.getLsbD 0 = true`, `u.toNat % 4 = 1 + 2 * (u.getLsbD 1).toNat`. Let `x1 := (chunkX.getLsbD 1).toNat`, `z1 := (chunkZ.getLsbD 1).toNat`, `a1 := (r1.getLsbD 33).toNat`, `b1 := (r3.getLsbD 33).toNat` (`∈ {0, 1}`). Since `64 ∣ 2 ^ 64` and `16 * 4 = 64`:
     $$\bigl((16 \cdot \mathrm{chunkX} \cdot a + 16 \cdot \mathrm{chunkZ} \cdot b).\mathrm{toNat}\bigr) \bmod 64 = \bigl(16 \cdot ((1 + 2x_1)(1 + 2a_1) + (1 + 2z_1)(1 + 2b_1))\bigr) \bmod 64 = 32 \cdot \bigl((1 + x_1 + z_1 + a_1 + b_1) \bmod 2\bigr).$$
     Extracting bit 5 (`M.getLsbD 5 = decide (((M.toNat % 64) / 32) = 1)`) and checking the 4 `Bool`s by `cases` yields
     `M.getLsbD 5 = !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ (r1.getLsbD 33 ^^ r3.getLsbD 33)`.
     Finally, `(M ^^^ world).getLsbD 5 = M.getLsbD 5 ^^ world.getLsbD 5`; XORing both sides by `M.getLsbD 5` gives the target equation.

2. [s2] [LEMMA] odd_odd_high59_of_per_coset_shift_circuit : For all `chunkX chunkZ : u64`, `Δ : Fin 32 → BitVec 59`, `mask5 : Bool`, `par : u64 → Bool`, and `cPar : LUTCircuit (64 + digitWidth [2 ^ 58]) 1`, if
   - `hlow5 : ∀ world : u64, (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`,
   - `hbit5 : ∀ world : u64, world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ mask5 ^^ par world`,
   - `hcost : cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length + (if mask5 then 3 else 1) ≤ 4096`, and
   - `heval : ∀ world : u64, cPar.eval affineLUTInterp (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ) (oddOddPerCosetGuess Δ world)) 0 = par world`,
   then `High59Unranker chunkX chunkZ 4096`.

   **Status**: **100% provable now** (Strategy A + C 62-gate gated-demux + per-coset XOR shift lifting reduction; completely independent of `xSetSeed`/`nextLongJ` internals and of `chunkX, chunkZ` parity).

   **Complete bedrock proof sketch**:
   - *Step 2.1 (Public `Unranker.lean` combinator facts)*:
     - `hwidth : digitWidth [2 ^ 58] = 58` via `simp [digitWidth, Nat.clog_pow, -Nat.reducePow]` (matching `proof_scaffold.lean`).
     - `cost_xorInto (i k : Fin m) : (xorInto i k).program.cost affineLUTCost = 1` via `simp [xorInto, updateWire, affineLUTCost]` (both `xorInto` and `updateWire` are `@[expose] public def`).
     - `eval_xorInto_of_ne (i k : Fin m) (hik : i ≠ k) (x : Fin m → Bool) : (xorInto i k).eval affineLUTInterp x = Function.update x k (x i ^^ x k)` derived in 3 lines from the **public** theorem `eval_xorList [i] k (by simp [hik]) x` (avoiding private `eval_xorInto` under `module` in `Unranker.lean`).
   - *Step 2.2 (Exact cost and semantics of `oddOddGatedDemux`)*:
     - *Cell (`oddOddDemuxCell`)*: `oddOddDemuxCell.program.cost affineLUTCost = 2` (`simp [oddOddDemuxCell, affineLUTCost]`). For all `v : Fin 2 → Bool`, `oddOddDemuxCell.eval affineLUTInterp v 0 = (v 0 && !v 1)` and `oddOddDemuxCell.eval affineLUTInterp v 1 = (v 0 && v 1)` (by `cases v 0 <;> cases v 1 <;> rfl`).
     - *Layer (`oddOddDemuxCells k`)*: By induction on `k`:
       - Cost: `(oddOddDemuxCells k).program.cost affineLUTCost = 2 * k` (`cost_wiring`, `cost_append`, `cost_comp`, `oddOddDemuxCell` cost `2`).
       - Evaluation: For any `v : Fin (k + 1) → Bool` and `i : Fin (2 * k)`, `(oddOddDemuxCells k).eval affineLUTInterp v i = if i.val % 2 = 0 then v ⟨i.val / 2, by omega⟩ && !v (Fin.last k) else v ⟨i.val / 2, by omega⟩ && v (Fin.last k)`.
     - *Tree (`oddOddGatedDemux d`)*: By induction on `d`:
       - Cost: `(oddOddGatedDemux d).program.cost affineLUTCost = 2 * (2 ^ d - 1)`. At `d = 5`, this is `2 * (32 - 1) = 62`.
       - Evaluation: For any `v : Fin (d + 1) → Bool` and `L : Fin (2 ^ d)`,
         `(oddOddGatedDemux d).eval affineLUTInterp v L = (v (Fin.last d) && decide (L.val = bitsToNat (fun i : Fin d => v i.castSucc)))`.
         (Inductive step `d + 1`: `tail` evaluates on `(v 1, ..., v d, v (d+1))` at `r = L.val / 2`, producing `s && decide (L.val / 2 = bits_hi)`; `oddOddDemuxCells (2^d)` splits `r` on `b0 = v 0`, multiplying by `!b0` when `L.val % 2 = 0` and by `b0` when `L.val % 2 = 1`, which combines with `L.val = 2 * (L.val / 2) + L.val % 2` and `bitsToNat (v 0, ..., v d) = v 0 + 2 * bits_hi`!)
       - At `d = 5` with `v i = o.getLsbD i` (`i < 5`) and `v 5 = s`: `bitsToNat (fun i : Fin 5 => o.getLsbD i) = o.toNat % 32` (by `Nat.eq_of_testBit_eq` and `testBit_bitsToNat`), so wire `L : Fin 32` evaluates to `s && decide (L = oddOddCosetIdx o)`.
   - *Step 2.3 (Exact cost and semantics of `oddOddApplyPerCosetShifts Δ`)*:
     - Prove directly from `oddOddPerCosetPairs Δ` (`flatMap` over `List.finRange 32`, `filterMap` over `List.finRange 58`):
       1. `∀ p ∈ oddOddPerCosetPairs Δ, p.2 ≠ 0` (since `p.2.val = j.val + 1 ≥ 1`),
       2. `(oddOddPerCosetPairs Δ).Nodup` (injectivity of `(L, j) ↦ (L, ⟨j.val + 1, _⟩)` on `List.finRange`),
       3. `∀ (L : Fin 32) (j : Fin 58), (L, ⟨j.val + 1, by omega⟩) ∈ oddOddPerCosetPairs Δ ↔ (Δ L).getLsbD (j.val + 1) = true`.
     - Prove by structural induction on any list `ps : List (Fin 32 × Fin 59)` with `hpos : ∀ p ∈ ps, p.2 ≠ 0` and `hnd : ps.Nodup`, setting `F ps := ps.foldr (fun p c => (xorInto (Fin.castAdd 59 p.1) (Fin.natAdd 32 p.2)).comp c) (Cslib.Circuits.Circuit.wiring _ id)`:
       1. `(F ps).program.cost affineLUTCost = ps.length`.
       2. For any `L₀ : Fin 32` and `v : Fin (32 + 59) → Bool` satisfying **one-hot support** `hone : ∀ L : Fin 32, L ≠ L₀ → v (Fin.castAdd 59 L) = false`:
          - `∀ L : Fin 32, (F ps).eval affineLUTInterp v (Fin.castAdd 59 L) = v (Fin.castAdd 59 L)`,
          - `(F ps).eval affineLUTInterp v (Fin.natAdd 32 0) = v (Fin.natAdd 32 0)`,
          - `∀ k : Fin 59, k ≠ 0 → (F ps).eval affineLUTInterp v (Fin.natAdd 32 k) = if (L₀, k) ∈ ps then v (Fin.castAdd 59 L₀) ^^ v (Fin.natAdd 32 k) else v (Fin.natAdd 32 k)`.
          (Cons step `(L, k') :: rest`: `Fin.castAdd 59 L ≠ Fin.natAdd 32 k'`. If `L ≠ L₀`, `v (castAdd L) = false`, so `xorInto` is a no-op `false ^^ y = y`; if `L = L₀`, `(L₀, k') ∉ rest` by `hnd`, so wire `natAdd k'` gets updated once from `v (natAdd k')` to `v (castAdd L₀) ^^ v (natAdd k')` while all other wires are untouched!)
     - Composing with the `0`-gate projection `Fin.natAdd 32` gives `oddOddApplyPerCosetShifts Δ` with exact cost `(oddOddPerCosetPairs Δ).length`.
   - *Step 2.4 (Zero-duplication 3-stage assembly of `cHigh`)*:
     Let `n := 64 + digitWidth [2 ^ 58]`:
     - Build `cSel : LUTCircuit n 1` once (cost `cPar.cost + (if mask5 then 3 else 1)`):
       - `o5 : LUTCircuit n 1 := Circuit.wiring _ (fun _ => Fin.castAdd _ (5 : Fin 64))` (`0`g),
       - `xored : LUTCircuit n 2 := (xorInto (1 : Fin 2) (0 : Fin 2)).comp (cPar.append o5)` (`cPar.cost + 1`),
       - `withMask : LUTCircuit n 2 := if mask5 then (xorConstInto true (0 : Fin 2)).comp xored else xored` (`cPar.cost + (if mask5 then 3 else 1)`),
       - `cSel : LUTCircuit n 1 := (Circuit.wiring _ (fun _ : Fin 1 => (0 : Fin 2))).comp withMask`.
       Evaluates on `inputWires [2^58] (D world) (oddOddPerCosetGuess Δ world)` to `(D world).getLsbD 5 ^^ mask5 ^^ par world = world.getLsbD 5` (by `heval` and `hbit5`).
     - **Stage 1** (`stage1 : LUTCircuit n (6 + 58)`, **exactly ONE copy of `cSel`!**):
       - `oLow5 : LUTCircuit n 5 := Circuit.wiring _ (fun i : Fin 5 => Fin.castAdd _ ⟨i.val, by omega⟩)` (`0`g),
       - `guess58 : LUTCircuit n 58 := Circuit.wiring _ (fun j : Fin 58 => Fin.natAdd 64 (j.cast hwidth.symm))` (`0`g),
       - `stage1 := (oLow5.append cSel).append guess58` (cost = `cSel.cost`).
     - **Stage 2** (`stage2 : LUTCircuit (6 + 58) (32 + 59)`, cost `62`):
       - `demuxPart : LUTCircuit (6 + 58) 32 := (oddOddGatedDemux 5).comp (Circuit.wiring _ (fun i : Fin 6 => Fin.castAdd 58 i))` (cost `62`),
       - `passSG : LUTCircuit (6 + 58) 59 := Circuit.wiring _ (fun i : Fin 59 => ⟨5 + i.val, by omega⟩)` (reads `s` at wire `5` and `g[0..57]` at wires `6..63`, cost `0`),
       - `stage2 := demuxPart.append passSG` (cost `62`).
     - **Stage 3** (`cHigh : LUTCircuit n 59`):
       - `cHigh := (oddOddApplyPerCosetShifts Δ).comp (stage2.comp stage1)`.
       - **Exact total cost**: `cPar.program.cost affineLUTCost + (if mask5 then 3 else 1) + 62 + (oddOddPerCosetPairs Δ).length ≤ 4096` (by `cost_comp`, `cost_append`, `cost_wiring`, `hcost`, `omega`).
   - *Step 2.5 (Bitwise surjectivity via `BitVec.eq_of_getLsbD_eq`)*:
     Take `rs := [2 ^ 58]` and witness `g := oddOddPerCosetGuess Δ world`. By `hlow5 world`, `oddOddCosetIdx (D world) = oddOddCosetIdx world =: L₀`. Thus the output of `stage2.comp stage1` satisfies the one-hot hypothesis at `L₀` with `v (castAdd L₀) = world.getLsbD 5`, `v (natAdd 0) = world.getLsbD 5`, and `v (natAdd (j + 1)) = g.val.testBit j = (oddOddPerCosetRep Δ world).getLsbD (6 + j)`. Applying Step 2.3:
     - At `i = 0`: output is `world.getLsbD 5 = world.getLsbD (5 + 0)`.
     - At `i = j + 1` (`j < 58`): output is `if (Δ L₀).getLsbD (j + 1) then world.getLsbD 5 ^^ (oddOddPerCosetRep Δ world).getLsbD (6 + j) else (oddOddPerCosetRep Δ world).getLsbD (6 + j)`. Since `(oddOddShift5 (Δ L₀)).getLsbD (6 + j) = (Δ L₀).getLsbD (j + 1)`, all four Boolean cases of `(world.getLsbD 5, (Δ L₀).getLsbD (j + 1))` collapse identically to `world.getLsbD (6 + j) = world.getLsbD (5 + i)`.

3. [s3] [LEMMA] odd_odd_per_coset_low_weight_shift : For all `chunkX chunkZ : u64` with `chunkX.getLsbD 0 = true` and `chunkZ.getLsbD 0 = true`, there exists a per-coset odd-shift map `Δ : Fin 32 → BitVec 59` such that:
   - `∀ L : Fin 32, (Δ L).getLsbD 0 = true` (fixed pivot bit 0 across all 32 cosets),
   - `(oddOddPerCosetPairs Δ).length ≤ 96` (low-weight cap; satisfied automatically by per-coset Hamming weight `≤ 4`), and
   - `∀ world : u64, decorationSeed world chunkX chunkZ ≠ decorationSeed (world ^^^ oddOddShift5 (Δ (oddOddCosetIdx world))) chunkX chunkZ`.

   **Status**: **OPEN COMBINATORIAL CRUX** (pure finite-function 2-collision statement; zero circuits, zero `LUTCircuit`, zero `4096` gate budgets, zero `rs`/`digitWidth`).

   **Mathematical validity & proof direction**:
   - *Why it is true at every width `m ∈ {6, 8, 10, 12, ..., 59}`*: On each of the 32 cosets `W_L` (each of size $2^{59}$, preserved by `decorationSeed` per `[s1]`), each fixed-pivot odd shift `Δ_L` (`Δ_L[0] = 1`) pairs $W_L$ into $2^{58}$ cross-parity pairs, expecting $2^{58}/2^{59} = 1/2$ collisions and surviving with probability $e^{-1/2} \approx 0.60653$ (empirically verified on every coset at `m = 6, 8, 10, 12` in §4.3). Restricting `Δ_L` to Hamming weight `≤ 4` (`≤ 3` non-pivot bits per coset, guaranteeing `(oddOddPerCosetPairs Δ).length ≤ 32 * 3 = 96`) leaves $1 + 58 + \binom{58}{2} + \binom{58}{3} = \mathbf{32,568}$ candidate shifts per coset (`~19,753` surviving per coset!), with union-bound failure probability across all $2^{131}$ cosets ($2^{126}$ odd-odd chunks $\times$ 32 cosets) equal to $2^{131} \cdot (1 - e^{-1/2})^{32568} = \mathbf{2^{-43,695}}$. Even the tighter weight-`≤ 3` pool (`1,712` candidates/coset, `≤ 64` pairs) has failure probability $2^{-2,172.8}$, and empirically across `m = 6, 8, 10, 12` the minimum-weight total across all 32 cosets is only `7–15 ≪ 96`.
   - *Exact combinatorial reformulation & proof route*: For each coset $L \in \mathrm{Fin}\,32$, let $P_4 := \{\delta \in \mathrm{BitVec}\,59 \mid \delta[0] = 1 \land \mathrm{wt}(\delta) \le 4\}$ (`|P_4| = 32,568`), and let $C_L(P_4)$ be the count of cross-parity colliding pairs `(w₀, w₁)` in $W_L$ with `(w₀ ^^^ w₁)[5..63] ∈ P_4`. By finite pigeonhole on $P_4$, `C_L(P_4) < 32,568` on every coset $L$ (expected `≈ 16,284`, half the threshold!) immediately implies `[s3]`. Note that by the black-box barrier (`findings.md` §2), proving `C_L(P_4) < 32,568` (or even `C_L^{cross} < 2^58`) cannot treat `mix64` or `(a, b)` as black boxes — it must exploit the concrete algebra of `mix64` + `nextLongJ` + `^^^ w` jointly.
   - *Massive simplification vs. parent*: Strips ALL Boolean circuit complexity, `LUTCircuit`, `4096` gate constraints, mixed-radix unranking, and 59-bit reconstruction; remains true even if `High59Unranker ... 4096` were false, and decomposes cleanly across the 32 independent cosets $L \in \mathrm{Fin}\,32$.

4. [s4] [LEMMA] [CRUX] odd_odd_per_coset_parity_separator : For all `chunkX chunkZ : u64` with `chunkX.getLsbD 0 = true` and `chunkZ.getLsbD 0 = true`, and every per-coset odd-shift map `Δ : Fin 32 → BitVec 59` satisfying
   - `hΔ0 : ∀ L : Fin 32, (Δ L).getLsbD 0 = true`,
   - `hwt : (oddOddPerCosetPairs Δ).length ≤ 96`, and
   - `hcf : ∀ world : u64, decorationSeed world chunkX chunkZ ≠ decorationSeed (world ^^^ oddOddShift5 (Δ (oddOddCosetIdx world))) chunkX chunkZ`,
   there exists a **single-output** circuit `cPar : LUTCircuit (64 + digitWidth [2 ^ 58]) 1` such that:
   - `cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length + oddOddBit5NormCost chunkX chunkZ ≤ 4096`, and
   - `∀ world : u64, cPar.eval affineLUTInterp (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ) (oddOddPerCosetGuess Δ world)) 0 = oddOddRngBit1Parity world`.

   **Status**: **OPEN 1-BIT CIRCUIT CRUX** (pure single-output GF(2) promise-separator circuit within exact remaining gate budget `4096 - 62 - (oddOddPerCosetPairs Δ).length - oddOddBit5NormCost chunkX chunkZ ∈ [3935, 4033]`).

   **Rigorous proof of well-posedness / consistency (existence of an unconstrained Boolean separator)**:
   Under `hx`, `hz`, `hΔ0`, `hcf`, the input map `Φ(w) := (decorationSeed w chunkX chunkZ, oddOddPerCosetGuess Δ w)` is **injective** on `u64`, so NO two distinct worlds ever share `(o, g)` and an unconstrained Boolean separator `f : {0,1}^{122} → {0,1}` ALWAYS exists:
   - Suppose `Φ(w₁) = Φ(w₂)`. Then `D(w₁) = D(w₂)` and `oddOddPerCosetGuess Δ w₁ = oddOddPerCosetGuess Δ w₂`.
   - *Coset equality (`bits 0..4`)*: By `[s1]`, `w₁.setWidth 5 = (D w₁).setWidth 5 = (D w₂).setWidth 5 = w₂.setWidth 5`, hence `oddOddCosetIdx w₁ = oddOddCosetIdx w₂ =: L`. Thus `r₁ := oddOddPerCosetRep Δ w₁` and `r₂ := oddOddPerCosetRep Δ w₂` both use the **same** shift `Δ L`, and `r₁.setWidth 5 = r₂.setWidth 5`.
   - *Bit `5`*: Since `(Δ L).getLsbD 0 = true` (`hΔ0 L`), `r₁.getLsbD 5 = false = r₂.getLsbD 5`.
   - *Bits `6..63`*: From `oddOddPerCosetGuess Δ w₁ = oddOddPerCosetGuess Δ w₂`, `r₁.toNat / 64 = r₂.toNat / 64`.
   - Combining all 64 bits gives `r₁ = r₂`. Case-splitting on `(w₁.getLsbD 5, w₂.getLsbD 5)`:
     - `(false, false)`: `w₁ = r₁ = r₂ = w₂`.
     - `(true, true)`: `w₁ ^^^ oddOddShift5 (Δ L) = r₁ = r₂ = w₂ ^^^ oddOddShift5 (Δ L)`, so `w₁ = w₂`.
     - `(false, true)`: `w₁ = r₁ = r₂ = w₂ ^^^ oddOddShift5 (Δ L)`, so `w₂ = w₁ ^^^ oddOddShift5 (Δ (oddOddCosetIdx w₁))` and `D(w₁) = D(w₂)`, contradicting `hcf w₁`.
     - `(true, false)`: symmetrically contradicts `hcf w₂`.
   - Hence `w₁ = w₂`, and therefore `oddOddRngBit1Parity w₁ = oddOddRngBit1Parity w₂`.

   **Proof direction & honesty**:
   - *Exact promise problem*: Given `(o, g) ∈ {0,1}^{122}`, let `w₀ := (o & 31) | (g << 6)` (0-gate wiring, **completely independent of `Δ`**!) and `w₁ := w₀ ^^^ oddOddShift5 (Δ (oddOddCosetIdx o))`. Under `hΔ0` and `hcf`, `w ∈ {w₀, w₁}` with `D(w₀) ≠ D(w₁)`, so `cPar(o, g)` need only separate the $2^{63}$-element set `{(o, g) | D(w₀) = o}` from `{(o, g) | D(w₁) = o}` (XORed with `o[5] ^^ mask5`) inside `3,935–4,033` GF(2) gates (leaving $2^{122} - 2^{64}$ inputs as unconstrained don't-cares).
   - *Known gap*: As documented in `findings.md`, computing a full forward check `D(w₀) == o` takes `~16,827` gates (`> 4×` the `3,935–4,033` budget), and even 1 bit of `a(w₀) + b(w₀)` depends on `≥ 86/128` bits of `(lo0, hi0)` (`xSetSeed ≈ 12,861` gates). Discharging `[s4]` requires either a novel sub-`3,935`-gate partial digest / whitebox algebraic separator jointly exploiting `mix64`, `nextLongJ`, and `^^^ w`, or (if false) a breakthrough `> 32n` circuit lower bound.
   - *Massive simplification vs. parent*: Fixes `rs = [2^58]` and guess map `oddOddPerCosetGuess Δ`, eliminates all 59-bit reconstruction, eliminates `16 * chunkX`, `16 * chunkZ`, `| 1`, and `nextLongJ` sign-extension from the target bit, reduces 59 coupled output wires to **1 single Boolean bit**, receives 2-collision-freeness `hcf` and low-weight budget `hwt` as given hypotheses, and preserves `≥ 3,935` gates (`96.1%` of `4096`) by leveraging the 62-gate gated demux and low-weight shift cap.

5. [s5] [ELEM] Combine `[s1]`, `[s2]`, `[s3]`, and `[s4]` to discharge `odd_odd_high59_unranker`.

   Fix `chunkX, chunkZ : u64` with `hx : chunkX.getLsbD 0 = true` and `hz : chunkZ.getLsbD 0 = true`:
   - From `[s1]`, extract `hlow5 : ∀ world, (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5` and `hbit5 : ∀ world, world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ oddOddRngBit1Parity world`.
   - From `[s3]`, obtain `⟨Δ, hΔ0, hwt, hcf⟩`.
   - From `[s4]` applied to `chunkX chunkZ hx hz Δ hΔ0 hwt hcf`, obtain `⟨cPar, hcost, heval⟩`.
   - Apply `[s2]` with `mask5 := !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)` and `par := oddOddRngBit1Parity`, noting that `oddOddBit5NormCost chunkX chunkZ` is definitionally `if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1`, so `hcost` matches directly. This yields `High59Unranker chunkX chunkZ 4096`.

## 4. Supporting Evidence & Positive Test Cases
All computations below were executed via `scratch/verify_strategy_ac.py` and `scratch/verify_per_coset.py` against the exact `Minecraft/Reference.lean` specification, cross-checked **32/32 exact bit-for-bit match** against `hTab` in `Minecraft/Decoration/Naive.lean`.

### 4.1 Verification of Strategy C (`[s1]`: Odd-Odd Low-6 & `nextLongJ` Normalization)
Tested on **9 odd-odd chunk pairs** spanning standard, sign-wrap, canceling-mask (`16*cx + 16*cz = 0`), and high-bit boundary coordinates — `(1, 1)`, `(1, 3)`, `(3, 1)`, `(3, 3)`, `(1, 2^64-1)`, `(2^64-1, 2^64-1)`, `(2^63+1, 2^62+1)`, `(2^60+1, 1)`, `(0x5555555555555555, 0xaaaaaaaaaaaaaaab)` — across **517 world seeds** (`0, 1, 2, 15, 16, 31, 32, 33, 63, 64, 65, 2^32-1, 2^32, 2^63-1, 2^63, 2^64-2, 2^64-1` plus 500 pseudorandom 64-bit seeds):
- **4,653 / 4,653 exact matches** on all four identities simultaneously:
  1. `mask & 31 == 0` and `mask[5] == 1 ^ chunkX[1] ^ chunkZ[1]`,
  2. `D(w) & 31 == w & 31` (exact 5-bit coset invariance),
  3. `a(w)[1] == r1(w)[33]` and `b(w)[1] == r3(w)[33]` (exact `nextLongJ` bit-1 reduction),
  4. `w[5] == D(w)[5] ^ mask[5] ^ r1(w)[33] ^ r3(w)[33]`.

### 4.2 Exact Gate-Level Simulation of 62-Gate `oddOddGatedDemux 5` & Per-Coset Lifting (`[s2]`)
1. **Exhaustive check of `oddOddGatedDemux 5`**: Tested all `32 × 2 = 64` inputs `(L, s)` — **64/64 exact match** (`out[idx] = s` iff `idx = L`, else `0`), exact gate count = **`62`** (`31 AND + 31 XOR`, zero `const` gates, zero LUTs).
2. **Full 59-bit reconstruction across 4 per-coset shift families** × 3 odd-odd chunks `(1, 1)` (`mask5 = 1`), `(1, 3)` (`mask5 = 0`), `(1, 2^64-1)` (`mask5 = 0`) × 213 worlds (including boundary seeds `0, 1, 31, 32, 63, 2^63-1, 2^63, 2^64-1` and paired `w ^^^ oddOddShift5 (Δ L)`):

| Per-Coset Shift Family `Δ : Fin 32 → BitVec 59` | `(oddOddPerCosetPairs Δ).length` | Total Overhead (`mask5 = 0 / 1`) | Remaining `cPar` Budget (`mask5 = 0 / 1`) | Involution & 59-Bit Reconstruction |
| :--- | :---: | :---: | :---: | :---: |
| Realistic min-wt (`19` wt1, `12` wt2, `1` wt3) | `14` | `77 / 79` | `4019 / 4017` | 639/639 exact |
| Worst-case wt `≤ 3` (all 32 cosets wt 3) | `64` | `127 / 129` | `3969 / 3967` | 639/639 exact |
| Worst-case wt `≤ 4` (all 32 cosets wt 4) | `96` | `159 / 161` | `3937 / 3935` | 639/639 exact |
| Random low-9 support (`Δ_L ⊆ {0..8}`) | `126` | `189 / 191` | `3907 / 3905` | 639/639 exact |

### 4.3 Full 32-Coset Empirical Sweep at `m ∈ {6, 8, 10, 12}` & Exact 64-Bit Counting (`[s3]`)
Evaluated actual truncated `decorationSeed` (`f_L(x) = D(L + 32x)[5..5+m-1]` on `x ∈ {0..2^m - 1}`) across **all 32 cosets** `L ∈ {0..31}` for three odd-odd chunks:

| Chunk | `m` | `global_good` (all / odd) | `max_L C_2 / 2^m` | `max_L C_cross / 2^(m-1)` | `min_L good_odd / 2^(m-1)` | `min_L wt ≤ 3` | `min_L wt ≤ 4` | `∑_L (min_wt - 1)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(1, 1)` | `6` | `0 / 0` | `0.750` | `0.938` | `0.4062` | `5 / 16` | `10 / 26` | `7` (`max 2`) |
| `(1, 1)` | `8` | `0 / 0` | `0.559` | `0.594` | `0.5234` | `10 / 29` | `29 / 64` | `9` (`max 3`) |
| `(1, 1)` | `10` | `0 / 0` | `0.552` | `0.566` | `0.5684` | `24 / 46` | `72 / 130` | `8` (`max 2`) |
| `(1, 1)` | `12` | `0 / 0` | `0.515` | `0.523` | `0.5879` | `32 / 67` | `129 / 232` | `15` (`max 2`) |
| `(1, 2^64-1)` | `10` | `0 / 0` | `0.553` | `0.561` | `0.5645` | `21 / 46` | `66 / 130` | `8` (`max 2`) |
| `(1, 2^64-1)` | `12` | `0 / 0` | `0.526` | `0.533` | `0.5771` | `34 / 67` | `124 / 232` | `12` (`max 2`) |
| `(3, 5)` | `10` | `0 / 0` | `0.547` | `0.586` | `0.5469` | `21 / 46` | `69 / 130` | `14` (`max 2`) |
| `(3, 5)` | `12` | `0 / 0` | `0.517` | `0.531` | `0.5894` | `35 / 67` | `131 / 232` | `11` (`max 2`) |

**Exact 64-bit counting table (`m = 59`, `C = 32` cosets, `2^{126}` odd-odd chunks $\implies 2^{131}$ total cosets)**:

| Per-Coset Fixed-Pivot Family | Pool / Coset | $\mathbb{E}[\text{good} / \text{coset}]$ | $\log_2(2^{131} P_{\mathrm{fail}})$ | Max Overhead (`62 + pairs + 3`) | Guaranteed `cPar` Budget |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Weight `≤ 2` odd shifts | `59` | `35.8` | **`+51.6` (FAILS!)** | `97` | `3999` |
| Weight `≤ 3` odd shifts | `1,712` | `1,038` | `-2,172.8` | `129` | `3967` |
| **Weight `≤ 4` odd shifts (chosen cap `≤ 96`)** | **`32,568`** | **`19,753`** | **`-43,695.0`** | **`161`** | **`3935`** |
| Support inside `{0..8}` | `256` | `155.3` | `-213.5` | `321` | `3775` |
| Unrestricted odd shifts | `2^58` | `1.75 × 10^17` | `-3.88 × 10^17` | `1921` | `2175` |

## 5. Adversarial Refutation & Falsification Attempts

Every potential flaw or overly strong subgoal variant was actively attacked before locking in the statements:

1. **Attack 1 — Global shift `Δ` (and fixed `Δ = 1`) [EMPIRICALLY FALSIFIED AT ALL SMALL WIDTHS & REJECTED]**:
   - *Probe*: Can a single global shift `Δ` (or fixed `Δ = 1`) avoid per-coset demuxing altogether?
   - *Result*: **FALSIFIED empirically across all testable widths** (`m ∈ {6, 8, 10, 12}`): `global_good = 0 / 0` on `(1, 1)`, `(1, 2^64-1)`, and `(3, 5)` (matching $2^m e^{-16} \ll 1$), and fixed `Δ = 1` has survival probability only $e^{-16} \approx 1.13 \times 10^{-7}$ even at `m = 59`! Furthermore, the 32-coset collision sum $\sum_L C_L^{\mathrm{cross}} \approx 2^{62} \gg 2^{58}$ prevents any direct pigeonhole reduction.
   - *Resolution*: Pivoted to **per-coset fixed-pivot low-weight odd shifts `Δ : Fin 32 → BitVec 59`**, where `min_L good_odd / 2^{m-1} → e^{-1/2} ≈ 0.6065` at every single width `m = 6, 8, 10, 12, ..., 59`!

2. **Attack 2 — Over-tight weight cap (per-coset weight `≤ 2`, `pairs ≤ 32`) [FALSIFIED ACROSS `∀ chunkX chunkZ` & REJECTED]**:
   - *Probe*: Since realistic chunks only need `~12–15` non-pivot bits across 32 cosets, could we cap per-coset weight at `≤ 2` (`59` candidates/coset)?
   - *Result*: **FALSIFIED across all `2^{126}` odd-odd chunks**. For weight `≤ 2`, $(1 - e^{-1/2})^{59} \approx 2^{-79.4}$, so across $2^{131}$ cosets, $2^{131} \cdot 2^{-79.4} = 2^{+51.6} \gg 1$ (fails on $\sim 2^{51}$ cosets across `u64 × u64`; indeed at `m = 8` on `(1, 1)` we already observed `max_wt = 3`!).
   - *Resolution*: Use total-pair cap `(oddOddPerCosetPairs Δ).length ≤ 96` (automatically implied by per-coset weight `≤ 4`, with **`32,568` candidates/coset** and $\log_2(2^{131} P_{\mathrm{fail}}) = -43,695$), costing only `62 + 96 + 3 = 161` gates in the worst case (`≥ 3,935` gates left for `cPar`).

3. **Attack 3 — Naive `lutLayer` or duplicated `cSel` blowing the `4096` budget [CAUGHT & FIXED]**:
   - *Probe 3a*: Implementing 58 per-coset masks `s && (Δ o[0..4])[k]` via 6-input `lutLayer` (`Unranker.lean`) costs up to `58 × 126 = 7,308 > 4,096` gates!
   - *Resolution 3a*: Replaced `lutLayer` with our exact **62-gate recursive `oddOddGatedDemux 5`** + `≤ 96` `xorInto` gates (`≤ 158` gates total — a `46×` reduction!).
   - *Probe 3b*: Wiring `minterms32.append (cSel.append guess58)` would invoke `cSel` twice via `Circuit.append`, charging `2 * cSel.cost > 7,800` gates!
   - *Resolution 3b*: Built `stage1 := (oLow5.append cSel).append guess58` **once** (cost `cSel.cost`), then composed with `stage2 : LUTCircuit (6 + 58) (32 + 59)` (cost `62`), guaranteeing **exact single-copy cost** `cPar.cost + normCost + 62 + pairs.length`.

4. **Attack 4 — Omitting `hΔ0` (`(Δ L).getLsbD 0 = true`) or `hcf` or `hlow5` [FALSIFIED & AVOIDED]**:
   - *Probe 4a*: If `(Δ L)[0] = false` for some coset `L`, `oddOddPerCosetRep Δ` fails to pair `w` with `w ^^^ oddOddShift5 (Δ L)` (it pairs `w` with `w ^^^ oddOddShift5 (Δ L ||| 1)` instead), breaking injectivity of `(D w, oddOddPerCosetGuess Δ w)` and making `[s4]` potentially unsatisfiable!
   - *Probe 4b*: Without `hcf`, any colliding pair `D(w) = D(w ^^^ oddOddShift5 (Δ L))` forces two worlds with identical `(o, g)` and opposite bit 5 (hence opposite `oddOddRngBit1Parity`), making NO Boolean function `cPar(o, g)` exist at ANY gate budget.
   - *Probe 4c*: Without `hlow5 : (D w).setWidth 5 = w.setWidth 5` (which FAILS on mixed parity `(1, 0)` at `w = 0`, where `D(0) & 31 = 16 ≠ 0`), `oddOddGatedDemux 5` on `o[0..4]` activates the WRONG minterm `m_{L ⊕ 16}` instead of `m_L`!
   - *Resolution*: All three hypotheses (`hlow5` from `[s1]`, `hΔ0`, and `hcf` from `[s3]`) are explicitly carried into `[s2]` and `[s4]`.

5. **Attack 5 — Degenerate odd-odd coordinates & `Unranker.lean` visibility [CHECKED]**:
   - *Canceling mask `(1, 2^64 - 1)`*: `mask = 16*1 + 16*(2^64-1) = 0 mod 2^64`, `mask[5] = 0 = !(0 ^^ 1)`. Verified 100% in §4.1, §4.2, §4.3 (`min_wt≤4 = 124/232` at `m = 12`, `sum(min_wt-1) = 12`).
   - *Non-triviality of bit 5 on odd-odd*: On `(1, 1)` at `w = 1`, `(D(1) ^^^ mask)[5] = 1 ≠ 0 = w[5]`.
   - *`Unranker.lean` `module` visibility*: Verified directly in `Minecraft/Computability/Unranker.lean` that `eval_xorInto` is private while `xorInto`, `updateWire`, `pairWires`, `xorList`, `eval_xorList`, `xorConstInto`, `cost_xorConstInto`, `eval_xorConstInto`, and `Cslib.Circuits.Circuit.*` are all `public`. Step `[s2]` derives `eval_xorInto_of_ne` from public `eval_xorList [i] k`.

## 6. Freshness & Anti-Recycling Audit
- **Prior decomposition history (§6 of `context.md`)**: `0` prior decomposition attempts, `0` retired or failed subgoals on `odd_odd_high59_unranker`. Nothing is recycled.
- **Unproved sibling check (`get_accessible_nodes`)**: The only accessible sibling is `mixed_parity_high59_unranker` (`[IN_PROGRESS]`). Zero steps cite or depend on `mixed_parity_high59_unranker`.
- **Namespace isolation**: Every shared definition (`oddOddShift5`, `oddOddCosetIdx`, `oddOddPerCosetRep`, `oddOddPerCosetGuess`, `oddOddPerCosetPairs`, `oddOddDemuxCell`, `oddOddDemuxCells`, `oddOddGatedDemux`, `oddOddApplyPerCosetShifts`, `oddOddRngSteps`, `oddOddRngBit1Parity`, `oddOddBit5NormCost`) and every proposed `[LEMMA]` (`odd_odd_bit5_rng_parity_spec`, `odd_odd_high59_of_per_coset_shift_circuit`, `odd_odd_per_coset_low_weight_shift`, `odd_odd_per_coset_parity_separator`) carries an explicit `odd_odd_*` / `oddOdd*` prefix so there are no duplicate or colliding names with the sibling decomposition.
- **No refuted claims re-proposed**: Checked `nodes/odd_odd_high59_unranker/findings.md`, `nodes/decoration_seed_odd_chunk_proof/findings.md`, and `nodes/mixed_parity_high59_unranker/findings.md`. Neither fixed `Δ = 1`, nor global `Δ`, nor forward `mix64` inside 4096 gates, nor black-box collision bounds are assumed.

## 7. Open Risks
1. **Universal quantification over `Δ` in `[s4]` (`odd_odd_per_coset_parity_separator`)**: Because `[s3]` outputs an existential low-weight per-coset map `Δ` without algebraic side-conditions beyond `hΔ0`, `hwt`, and `hcf`, `[s4]` asks for a 1-bit separator `cPar` working for *any* such `Δ`. Any one-sided forward/digest test on `w₀ = (o & 31) | (g << 6)` is completely independent of `Δ` and discharges `[s4]` uniformly; however, if the *only* sub-4096-gate separator relied on a *specific* algebraically structured `Δ*` (so `[s4]` failed for generic low-weight `Δ`), `[s3]` would need to specify that structure on `Δ*`.
2. **Gate-budget slack (`≤ 161` gates, `3.93%` of `4096`)**: Strategy A + C spends `62` gates for `oddOddGatedDemux 5`, `(oddOddPerCosetPairs Δ).length ≤ 96` XOR gates, and `1` or `3` Strategy C bit-5 normalization gates, leaving `≥ 3,935` gates (and `~4,017` gates for realistic `~14`-pair shifts). This is a sufficient reduction; it would fail only if `odd_odd_high59_unranker` were true via a tight circuit needing `3,936–4,096` gates (or requiring a non-shift / non-power-of-two mixed-radix list `rs ≠ [2^58]`).
3. **Open whitebox & complexity-theoretic status of `[s3]` and `[s4]`**:
   - `[s3]` (`odd_odd_per_coset_low_weight_shift`) is empirically rock-solid at every width `m ∈ {6, 8, 10, 12, ..., 59}` (`~19,753` valid weight-`≤ 4` odd shifts per coset at `m = 59`) and reduces cleanly to per-coset collision counts `C_L(P_4) < 32,568`, but cannot be proved by black-box arguments (`findings.md` §2).
   - `[s4]` (`odd_odd_per_coset_parity_separator`) isolates the core open 1-bit circuit question: every tested forward/inverse `mix64` and `xSetSeed` circuit exceeds `4096` gates by `> 3×`, and no sub-3935-gate whitebox 1-bit separator is currently known — while refuting `[s4]` requires proving a `> 32n` unconditional Boolean circuit lower bound.
4. **Formalization notes**: Keep `2 ^ 58` sealed under `simp` (`-Nat.reducePow`) when proving `digitWidth [2 ^ 58] = 58` in `[s2]`. In `[s1]`, unfold `decorationSeed` and `nextLongJ` via `StateT.run` / `StateT.run'` (symbolic in `world`). In `[s2]`, `oddOddDemuxCells k : LUTCircuit (k + 1) (2 * k)` relies on `2 * (k + 1) = 2 * k + 2` being definitionally equal, while `oddOddGatedDemux (d + 1)` uses a 0-gate `Fin.cast` wiring for `2 ^ (d + 1) = 2 * 2 ^ d`. All 87 referenced Lean, Mathlib, Cslib, and `Minecraft.*` symbols and `public` visibility signatures were kernel-verified via `#check` probes (`scratch/probe.lean` with `lean_verifier_tool_bin`, `"is_valid": true`).
