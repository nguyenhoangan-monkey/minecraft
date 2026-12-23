# Prover Notes: `odd_odd_high59_unranker`

## 1. Target and Overall Strategy
Target:
```lean
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

We realize the Strategy A + C decomposition of `scratch/blueprint.md` (Rev 1) with an improvement: we prove **both provable components** (`[s1]` Strategy C odd-odd low-6 / `nextLongJ` algebraic normalization and `[s2]` Strategy A+C 62-gate gated-demux + sparse per-coset shift lifting circuit) **completely inline** inside `-- [START_PROOF]` with zero `sorry`s, and delegate ONLY the two genuinely distinct, non-overlapping open cruxes into `-- [START_SUBGOALS]`:
1. `odd_odd_per_coset_low_weight_shift` (`[s3]`): pure circuit-free combinatorial existence of a per-coset fixed-pivot low-weight (`≤ 96` non-pivot pairs) 2-collision-free odd-shift map `Δ : Fin 32 → BitVec 59`.
2. `odd_odd_per_coset_parity_separator` (`[s4]`, `[CRUX]`): existence of a single-output GF(2)/LUT promise-separator circuit `cPar : LUTCircuit (64 + digitWidth [2^58]) 1` computing `oddOddRngBit1Parity world = r1[33] ^^ r3[33]` on `(decorationSeed world chunkX chunkZ, oddOddPerCosetGuess Δ world)` within the exact remaining gate budget `4096 - 62 - (oddOddPerCosetPairs Δ).length - oddOddBit5NormCost chunkX chunkZ ≥ 3935`.

## 2. Shared Vocabulary (`-- [START_DEFINITIONS]`)
We hoist strictly the 8 computable definitions required by the signatures of the two subgoals (keeping all internal circuit-lifting definitions local to `-- [START_PROOF]` if Lean accepts `let rec` cleanly, or in `-- [START_DEFINITIONS]` only if needed for clean induction):
- `oddOddShift5 (Δ : BitVec 59) : u64` — places `Δ` in bits `5..63`, zeros bits `0..4`.
- `oddOddCosetIdx (w : u64) : Fin 32` — `⟨w.toNat % 32, _⟩`.
- `oddOddPerCosetRep (Δ : Fin 32 → BitVec 59) (w : u64) : u64` — `if w.getLsbD 5 then w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w)) else w`.
- `oddOddPerCosetGuess (Δ : Fin 32 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod` — `⟨(oddOddPerCosetRep Δ w).toNat / 64, _⟩`.
- `oddOddPerCosetPairs (Δ : Fin 32 → BitVec 59) : List (Fin 32 × Fin 59)` — nodup list of `(L, k)` (`1 ≤ k ≤ 58`) with `(Δ L).getLsbD k = true`.
- `oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64` — four sequential `next64.run` outputs from `xSetSeed world`.
- `oddOddRngBit1Parity (world : u64) : Bool` — `r1.getLsbD 33 ^^ r3.getLsbD 33`.
- `oddOddBit5NormCost (chunkX chunkZ : u64) : Nat` — `if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1`.

## 3. Closed Proof of `[s1]` (Strategy C: Exact 5-Bit Coset Invariance & Bit-5 RNG Parity)
Claim: Given `hx : chunkX.getLsbD 0 = true` and `hz : chunkZ.getLsbD 0 = true`, for every `world : u64`:
1. `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`.
2. `world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ oddOddRngBit1Parity world`.

Proof:
- **Part 1 (5-bit coset invariance)**:
  Let `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`. From `hx` and `hz`, `chunkX.toNat % 2 = 1` and `chunkZ.toNat % 2 = 1`.
  Since `32 ∣ 2^64`, using `BitVec.toNat_add`, `BitVec.toNat_mul`, and `Nat.mod_mod_of_dvd`:
  `mask.toNat % 32 = (16 * chunkX.toNat + 16 * chunkZ.toNat) % 32 = 0`.
  Hence `mask.setWidth 5 = 0` (`BitVec.eq_of_toNat_eq`, `BitVec.toNat_setWidth`).
  By `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`,
  `((decorationSeed world chunkX chunkZ) ^^^ mask).setWidth 5 = world.setWidth 5`.
  By `BitVec.setWidth_xor`, `mask.setWidth 5 = 0`, and `BitVec.xor_zero`, `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`.

- **Part 2 (`nextLongJ` bit-1 extraction)**:
  Unfolding `decorationSeed`, `nextLongJ`, and `StateM` (`StateT.run'` on `Id`) matches `oddOddRngSteps world = (r0, r1, r2, r3)` definitionally:
  `decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world`, where
  `a = ((((r0 >>> 32).truncate 32).signExtend 64 <<< 32) + ((r1 >>> 32).truncate 32).signExtend 64) ||| 1`,
  `b = ((((r2 >>> 32).truncate 32).signExtend 64 <<< 32) + ((r3 >>> 32).truncate 32).signExtend 64) ||| 1`.
  For arbitrary `hi32 lo32 : BitVec 32`, let `v := (hi32.signExtend 64 <<< 32) + lo32.signExtend 64`:
  - `(hi32.signExtend 64 <<< 32).setWidth 2 = 0` because for `j < 2`, `getLsbD_shiftLeft` yields `false` since `j < 32`.
  - `(lo32.signExtend 64).setWidth 2 = lo32.setWidth 2` because for `j < 2 < 32`, `getLsbD_signExtend` yields `lo32.getLsbD j`.
  - By `BitVec.setWidth_add _ _ (by omega : 2 ≤ 64)`, `v.setWidth 2 = 0 + lo32.setWidth 2 = lo32.setWidth 2`.
  - Taking `.getLsbD 1` gives `v.getLsbD 1 = lo32.getLsbD 1`.
  - Taking `||| 1` gives `(v ||| 1).getLsbD 0 = true` and `(v ||| 1).getLsbD 1 = v.getLsbD 1 = lo32.getLsbD 1`.
  - For `lo32 = (r >>> 32).truncate 32`, `lo32.getLsbD 1 = (r >>> 32).getLsbD 1 = r.getLsbD 33`.
  Hence `a.getLsbD 0 = true`, `a.getLsbD 1 = r1.getLsbD 33`, `b.getLsbD 0 = true`, `b.getLsbD 1 = r3.getLsbD 33`.

- **Part 3 (Modular arithmetic mod 64 for bit 5)**:
  For any `u : u64` with `u.getLsbD 0 = true`, `u.toNat % 4 = 1 + 2 * (u.getLsbD 1).toNat`.
  For `M := 16 * chunkX * a + 16 * chunkZ * b`:
  Since `64 ∣ 2^64`, expanding `BitVec.toNat_add` and `BitVec.toNat_mul` and reducing mod `64` gives
  `M.toNat % 64 = (16 * (chunkX.toNat % 4) * (a.toNat % 4) + 16 * (chunkZ.toNat % 4) * (b.toNat % 4)) % 64`.
  Moreover `M.getLsbD 5 = decide ((M.toNat % 64) / 32 = 1)` (since `(M.toNat / 32) % 2 = (M.toNat % 64) / 32`).
  Substituting `u.toNat % 4 = 1 + 2 * (u.getLsbD 1).toNat` for `chunkX, chunkZ, a, b` and splitting on all 16 combinations of the 4 Booleans `(chunkX[1], chunkZ[1], a[1], b[1])` yields:
  `M.getLsbD 5 = !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ (a.getLsbD 1 ^^ b.getLsbD 1)`.
  Finally, `(decorationSeed world chunkX chunkZ).getLsbD 5 = (M ^^^ world).getLsbD 5 = M.getLsbD 5 ^^ world.getLsbD 5`.
  XORing both sides with `M.getLsbD 5` and substituting `a[1] = r1[33]`, `b[1] = r3[33]` gives Part 2.

## 4. Closed Proof of `[s2]` (Strategy A + C: 62-Gate Gated Demux + Sparse Per-Coset Shift Lifting)
Given `Δ : Fin 32 → BitVec 59`, `mask5 : Bool`, `par : u64 → Bool`, `cPar : LUTCircuit (64 + digitWidth [2^58]) 1`, with:
- `hlow5 : ∀ world, (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`
- `hbit5 : ∀ world, world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ mask5 ^^ par world`
- `hcost : cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length + (if mask5 then 3 else 1) ≤ 4096`
- `heval : ∀ world, cPar.eval affineLUTInterp (inputWires [2^58] (decorationSeed world chunkX chunkZ) (oddOddPerCosetGuess Δ world)) 0 = par world`

We prove `High59Unranker chunkX chunkZ 4096`:
1. **Combinator lemmas**:
   - `hwidth : digitWidth [2 ^ 58] = 58` (`simp [digitWidth, Nat.clog_pow, -Nat.reducePow]`).
   - `cost_xorInto (i k : Fin m) : (xorInto i k).program.cost affineLUTCost = 1`.
   - `eval_xorInto_of_ne (i k : Fin m) (hik : i ≠ k) (x : Fin m → Bool) : (xorInto i k).eval affineLUTInterp x = Function.update x k (x k ^^ x i)` via public `eval_xorList [i] k`.
2. **Gated Demux `oddOddGatedDemux d : LUTCircuit (d + 1) (2 ^ d)`**:
   - `oddOddDemuxCell : LUTCircuit 2 2` has cost `2` and evaluates `(x, b) ↦ (x && !b, x && b)`.
   - `oddOddDemuxCells k : LUTCircuit (k + 1) (2 * k)` has cost `2 * k` and evaluates wire `i` to `v ⟨i/2, _⟩ && !(v (Fin.last k))` if `i % 2 = 0` else `v ⟨i/2, _⟩ && v (Fin.last k)`.
   - `oddOddGatedDemux d : LUTCircuit (d + 1) (2 ^ d)` has cost `2 * (2 ^ d - 1)` (`62` at `d = 5`) and evaluates wire `L` to `v (Fin.last d) && decide (L.val = bitsToNat (fun i : Fin d => v i.castSucc))`.
   - Inductive step uses `bitsToNat x = 2 * bitsToNat xTail + (v 0).toNat` (proved via `Nat.eq_of_testBit_eq` and `testBit_bitsToNat`).
   - At `d = 5` with `v i = o.getLsbD i` (`i < 5`) and `v 5 = s`: `bitsToNat (fun i : Fin 5 => o.getLsbD i) = o.toNat % 32` (via `Nat.eq_of_testBit_eq`, `testBit_bitsToNat`, `Nat.testBit_mod_two_pow`), so output `L` is `s && decide (L = oddOddCosetIdx o)`.
3. **Sparse Per-Coset Shift Layer `oddOddApplyPerCosetShifts Δ : LUTCircuit (32 + 59) 59`**:
   - Properties of `oddOddPerCosetPairs Δ`:
     - `∀ p ∈ oddOddPerCosetPairs Δ, p.2 ≠ 0`
     - `(oddOddPerCosetPairs Δ).Nodup`
     - `∀ (L : Fin 32) (j : Fin 58), (L, ⟨j.val + 1, _⟩) ∈ oddOddPerCosetPairs Δ ↔ (Δ L).getLsbD (j.val + 1) = true`.
   - Induction on `ps : List (Fin 32 × Fin 59)` with `∀ p ∈ ps, p.2 ≠ 0` and `ps.Nodup`:
     `F ps := ps.foldr (fun p c => (xorInto (Fin.castAdd 59 p.1) (Fin.natAdd 32 p.2)).comp c) (Circuit.wiring _ id)`
     has cost `ps.length`, and for any `v : Fin (32 + 59) → Bool` with one-hot support `∀ L ≠ L₀, v (castAdd 59 L) = false`:
     - `(F ps).eval v (castAdd 59 L) = v (castAdd 59 L)`
     - `(F ps).eval v (natAdd 32 0) = v (natAdd 32 0)`
     - for `k ≠ 0`, `(F ps).eval v (natAdd 32 k) = if (L₀, k) ∈ ps then v (castAdd 59 L₀) ^^ v (natAdd 32 k) else v (natAdd 32 k)`.
   - Composing with projection `Fin.natAdd 32` gives `oddOddApplyPerCosetShifts Δ` of cost `(oddOddPerCosetPairs Δ).length`.
4. **Zero-duplication 3-stage assembly**:
   - `cSel : LUTCircuit n 1`: `o5 := wiring (castAdd 5)`, `xored := (xorInto 1 0).comp (cPar.append o5)`, `withMask := if mask5 then (xorConstInto true 0).comp xored else xored`, `cSel := (wiring 0).comp withMask`. Cost = `cPar.cost + (if mask5 then 3 else 1)`. Evaluates on `inputWires [2^58] (D world) (oddOddPerCosetGuess Δ world)` to `world.getLsbD 5`.
   - `stage1 : LUTCircuit n (6 + 58) := (oLow5.append cSel).append guess58` (exact cost = `cSel.cost`; note `(5 + 1) + 58 = 6 + 58` definitionally).
   - `stage2 : LUTCircuit (6 + 58) (32 + 59) := demuxPart.append passSG` (exact cost = `62`).
   - `cHigh : LUTCircuit n 59 := (oddOddApplyPerCosetShifts Δ).comp (stage2.comp stage1)`.
   - Total cost = `cPar.cost + (if mask5 then 3 else 1) + 62 + (oddOddPerCosetPairs Δ).length ≤ 4096`.
5. **Surjectivity**:
   For each `world : u64`, witness `g := oddOddPerCosetGuess Δ world`.
   From `hlow5 world`, `oddOddCosetIdx (D world) = oddOddCosetIdx world =: L₀`.
   The output `v` of `stage2.comp stage1` satisfies `v (castAdd 59 L) = world.getLsbD 5 && decide (L = L₀)` (hence one-hot at `L₀`, with value `world.getLsbD 5` at `L₀`), `v (natAdd 32 0) = world.getLsbD 5`, and `v (natAdd 32 ⟨j + 1, _⟩) = (oddOddPerCosetRep Δ world).getLsbD (6 + j)`.
   Hence `cHigh` outputs:
   - at `i = 0`: `world.getLsbD 5 = world.getLsbD (5 + 0)`;
   - at `i = j + 1`: `if (Δ L₀).getLsbD (j + 1) then world.getLsbD 5 ^^ (oddOddPerCosetRep Δ world).getLsbD (6 + j) else (oddOddPerCosetRep Δ world).getLsbD (6 + j) = world.getLsbD (6 + j) = world.getLsbD (5 + i)`.
   By `BitVec.eq_of_getLsbD_eq`, `bvOfFn (cHigh.eval ...) = world.extractLsb' 5 59`.

## 5. Integration (`[s5]`)
Obtain `hspec` from `[s1]`, `⟨Δ, hΔ0, hwt, hcf⟩` from subgoal `odd_odd_per_coset_low_weight_shift`, and `⟨cPar, hcost, heval⟩` from subgoal `odd_odd_per_coset_parity_separator`. Apply `[s2]` with `mask5 := !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)` and `par := oddOddRngBit1Parity`. Done!
