# Informal Proof & Verification Plan: `mixed_parity_high59_unranker`

## 1. Mathematical Idea & Overall Architecture

Target: for `chunkX, chunkZ : u64` satisfying `hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true`, prove `High59Unranker chunkX chunkZ 4094`.

Core strategy (**Strategy C + Strategy A** per `scratch/blueprint.md` Rev 1):
1. **Representation change (Strategy C, `[s1]`, proved inline)**: Eliminate `StateM`, eliminate `signExtend 64` in `nextLongJ` via an exact unsigned bit-packing identity, truncate `(chunkX, chunkZ)` and the multipliers `(a, b)` to 60 bits (since `16 * 2^60 = 2^64 ≡ 0 mod 2^64`), and establish the exact mixed-parity 5-bit coset bijection `(mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`.
2. **Fixed-pivot sparse per-coset lifting reduction (Strategy A, `[s2]`, proved inline)**: For any map `D : u64 → u64` satisfying the mixed-parity 5-bit coset bijection, any per-coset shift family `Δ : BitVec 5 → BitVec 59` with `(Δ L)[0] = true` and `hiWeight(Δ L) ≤ 3`, and any single-output selector circuit `cSel : LUTCircuit (64 + digitWidth [2^58]) 1` of cost `≤ 3936` recovering `w[5]` from `(D w, mixedParityPairGuess Δ w)`, construct an explicit 4-stage `LUTCircuit` `cHigh : LUTCircuit (64 + digitWidth [2^58]) 59` of cost `≤ 3936 + 62 + 96 = 4094` recovering all 59 high bits `w.extractLsb' 5 59`.
3. **Two isolated open cruxes (subgoals `[s3]` and `[s4]`)**:
   - `[s3]` `mixed_parity_exists_low_weight_odd_shift`: pure finite combinatorial existence of a per-coset odd shift family `Δ : BitVec 5 → BitVec 59` with `hiWeight ≤ 3` avoiding 2-collisions `D(w) = D(w ^^^ ((Δ L) <<< 5))` on `mixedParityNormSeed w cX cZ`.
   - `[s4]` `mixed_parity_low_weight_coset_selector` (`[CRUX]`): deterministic single-output `1`-bit GF(2) promise separator `cSel` of cost `≤ 3936` recovering `w[5]` from `(mixedParityNormSeed w cX cZ, mixedParityPairGuess Δ w)` for any collision-free low-weight odd shift family `Δ`.

Proving `[s1]` and `[s2]` directly inline inside `-- [START_PROOF]` permanently banks both provable reductions as kernel-verified Lean code right now while exposing `[s3]` and `[s4]` cleanly in `-- [START_SUBGOALS]`.

---

## 2. Closed Informal Proof of `[s1]` (Strategy C Algebraic Normal Form)

Let `cX := chunkX.setWidth 60` and `cZ := chunkZ.setWidth 60`.

### Part (c): Parity preservation
Since `0 < 60`, `(v.setWidth 60).getLsbD 0 = v.getLsbD 0` for any `v : u64`. Thus `(cX.getLsbD 0 ^^ cZ.getLsbD 0) = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true`.

### Part (a): `∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ`
1. **Unfolding `StateM`**: `xSetSeed w` is a pair `(lo0, hi0)`. Unfolding `decorationSeed`, `nextLongJ`, `next64`, and `StateM.run'`, each `next64` step on a pair `st = (lo, hi)` returns output `mixedParityXoroOut st = rotl (lo + hi) 17 + lo` and advances the state to `mixedParityXoroStep st = (rotl lo 49 ^^^ h ^^^ (h <<< 21), rotl h 28)` where `h = hi ^^^ lo`. Four consecutive calls yield `r1, r2, r3, r4`.
2. **Upper-32 extraction**: For any `x : u64`, `((x >>> 32).truncate 32) = x.extractLsb' 32 32`. Proof: by bit extensionality (`i < 32`), `((x >>> 32).truncate 32).getLsbD i = (x >>> 32).getLsbD i = x.getLsbD (32 + i) = (x.extractLsb' 32 32).getLsbD i`.
3. **Pack-or-add identity**: For any `u v : BitVec 32`, `(u.setWidth 64 <<< 32) ||| v.setWidth 64 = (u.setWidth 64 <<< 32) + v.setWidth 64`.
   Proof: By `BitVec.eq_of_getLsbD_eq`, fix `i < 64`.
   - On the LHS: `((u.setWidth 64 <<< 32) ||| v.setWidth 64).getLsbD i = (u.setWidth 64 <<< 32).getLsbD i || (v.setWidth 64).getLsbD i`. For `i < 32`, the left disjunct is `false` and the right is `v.getLsbD i`; for `32 ≤ i < 64`, the right disjunct is `false` and the left is `u.getLsbD (i - 32)`.
   - On the RHS: since `u.toNat < 2^32` and `v.toNat < 2^32`, `(u.setWidth 64 <<< 32).toNat = 2^32 * u.toNat` and `(v.setWidth 64).toNat = v.toNat`, with `2^32 * u.toNat + v.toNat < 2^64`. Hence the RHS `.toNat` is `2^32 * u.toNat + v.toNat`. By `Nat.testBit_two_pow_mul_add`, `(2^32 * u.toNat + v.toNat).testBit i` equals `v.toNat.testBit i = v.getLsbD i` for `i < 32`, and `u.toNat.testBit (i - 32) = u.getLsbD (i - 32)` for `i ≥ 32`.
4. **Sign-extension normalization**: For all `hi32 lo32 : BitVec 32`:
   `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = mixedParityNextLongJNorm hi32 lo32`.
   Proof:
   - First, `hi32.signExtend 64 <<< 32 = hi32.setWidth 64 <<< 32`, because by bit extensionality (`i < 64`), for `i < 32` both are `false`, and for `32 ≤ i < 64` we have `i - 32 < 32`, where `signExtend 64` and `setWidth 64` agree with `hi32`.
   - Split on `hsign : lo32.getLsbD 31`:
     - **Case `false`**: `lo32.msb = lo32.getLsbD 31 = false`, so `lo32.signExtend 64 = lo32.setWidth 64` by bit extensionality. On the RHS, `hiAdj = hi32 - 0#32 = hi32`. Apply the pack-or-add identity.
     - **Case `true`**: `lo32.msb = lo32.getLsbD 31 = true`, so by bit extensionality `lo32.signExtend 64 = ((BitVec.allOnes 32).setWidth 64 <<< 32) ||| lo32.setWidth 64`, which equals `((BitVec.allOnes 32).setWidth 64 <<< 32) + lo32.setWidth 64` by pack-or-add.
       Next verify `(hi32.setWidth 64 <<< 32) + ((BitVec.allOnes 32).setWidth 64 <<< 32) = ((hi32 - 1#32).setWidth 64 <<< 32)` via `.toNat`:
       - `(BitVec.allOnes 32).toNat = 2^32 - 1`,
       - `(hi32 - 1#32).toNat = (hi32.toNat + (2^32 - 1)) % 2^32`,
       - Both sides have `.toNat = ((hi32.toNat + (2^32 - 1)) % 2^32) * 2^32 = (hi32.toNat * 2^32 + (2^32 - 1) * 2^32) % 2^64`.
       Reassociating addition and applying pack-or-add to `(hi32 - 1#32, lo32)` yields `mixedParityNextLongJNorm hi32 lo32`.
5. **60-bit truncation of `16 * x * y`**: For all `x y : u64`,
   `(16 : u64) * x * y = (16 : u64) * (x.setWidth 60).setWidth 64 * (y.setWidth 60).setWidth 64`.
   Proof via `.toNat`: `((x.setWidth 60).setWidth 64).toNat = x.toNat % 2^60` (since `2^60 < 2^64`). Write `x.toNat = x.toNat % 2^60 + 2^60 * (x.toNat / 2^60)` and similarly for `y.toNat`. Since `16 * 2^60 = 2^64`, expanding `16 * x.toNat * y.toNat` equals `16 * (x.toNat % 2^60) * (y.toNat % 2^60) + 2^64 * Q` for a natural number `Q`, so both sides are congruent modulo `2^64`.
   Applying Steps 1–5 to `decorationSeed w chunkX chunkZ` proves Part (a).

### Part (b): Mixed-parity low-5-bit coset bijection
By Part (a), `mixedParityNormSeed w cX cZ = decorationSeed w chunkX chunkZ`.
Apply `decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)` to get `(decorationSeed w chunkX chunkZ ^^^ mask).setWidth 5 = w.setWidth 5`, where `mask := 16 * chunkX + 16 * chunkZ`.
Computing `mask.toNat % 32`: since `32 ∣ 2^64`, `mask.toNat % 32 = (16 * chunkX.toNat + 16 * chunkZ.toNat) % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`. From `hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true`, `chunkX.toNat % 2 + chunkZ.toNat % 2 = 1`, so `mask.toNat % 32 = 16`, i.e., `mask.setWidth 5 = 16#5`.
By `BitVec.setWidth_xor`, `(decorationSeed w chunkX chunkZ).setWidth 5 ^^^ 16#5 = w.setWidth 5`. XORing both sides on the right with `16#5` gives `(decorationSeed w chunkX chunkZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`.

---

## 3. Closed Informal Proof of `[s2]` (158-Gate Sparse Per-Coset Lifting)

Given `D : u64 → u64`, `Δ : BitVec 5 → BitVec 59`, `cSel : LUTCircuit (64 + digitWidth [2^58]) 1` with `hcoset`, `hodd`, `hwt`, `hcost ≤ 3936`, `hsep`:
Take `rs := [2 ^ 58]`. Note `0 < [2^58].prod`, `[2^58].prod ≤ 2^58`, and `hwidth : digitWidth [2^58] = 58` (via `Nat.clog_pow`). Let `N := 64 + digitWidth [2^58]`.

Construct 4 stages:
1. **`cStage1 : LUTCircuit N 64`** (cost = `cSel.cost ≤ 3936`):
   Append 0-gate wiring of `o[0..4]` (5 wires), `cSel` (1 wire), and 0-gate wiring of `g[0..57]` (58 wires).
   On `inputWires [2^58] o g`, wires `0..4` hold `o.getLsbD i`, wire `5` holds `s := cSel.eval affineLUTInterp (inputWires [2^58] o g) 0`, and wires `6..63` hold `g.val.testBit (i - 6)`.
2. **`cTree : LUTCircuit 64 91`** (cost = `62`):
   - `splitWire : LUTCircuit 2 2` (2 gates: gate 0 = `and(in0, in1)`, gate 1 = `xor(in0, gate 0)`; output 0 = gate 1 = `x 0 && !x 1`, output 1 = gate 0 = `x 0 && x 1`).
   - `splitPairs : (k : Nat) → LUTCircuit (1 + k) (2 * k)` by structural recursion on `k`:
     - `k = 0`: `wiring _ Fin.elim0` (cost 0).
     - `k + 1`: append `splitPairs k` on wires `0..k` with `splitWire` on `(k+1, 0)` (cost `2*k + 2`).
     Evaluates `2*j ↦ x (j+1) && !(x 0)` and `2*j+1 ↦ x (j+1) && x 0`.
   - `deinterleave (k : Nat) : LUTCircuit (2 * k) (2 * k)` (cost 0): maps `r < k ↦ 2*r` and `k ≤ r ↦ 2*(r - k) + 1`.
   - `splitLayer k := (deinterleave k).comp (splitPairs k)` (cost `2 * k`): outputs `r < k ↦ x (r+1) && !(x 0)` and `k ≤ r ↦ x (r - k + 1) && x 0`.
   - `gatedMintermTree : (d : Nat) → LUTCircuit (d + 1) (2 ^ d)` by recursion on `d`:
     - `d = 0`: `wiring _ id` (cost `0 = 2*(2^0 - 1)`).
     - `d + 1`: append `b[d]` (`wiring` selecting `d`) with `(gatedMintermTree d)` applied to `(b[0..d-1], s)`, compose with `splitLayer (2^d)`, and cast width `2 * 2^d` to `2^(d+1)` via 0-gate wiring.
     By induction on `d`:
     - Cost = `2 * (2^d - 1)` (`62` at `d = 5`).
     - Eval: `(gatedMintermTree d).eval affineLUTInterp x r = (x (Fin.last d) && decide (∀ i : Fin d, x ⟨i.val, _⟩ = r.val.testBit i.val))`.
       (Inductive step: for `r < 2^d`, `r.val.testBit d = false` by `Nat.testBit_lt_two_pow`; for `2^d ≤ r < 2^(d+1)`, writing `r = 2^d * 1 + (r - 2^d)`, `Nat.testBit_two_pow_mul_add` gives `r.testBit i = (r - 2^d).testBit i` for `i < d` and `r.testBit d = true`.)
   - At `d = 5`, with `r0 : Fin 32 := ⟨(o.setWidth 5).toNat, (o.setWidth 5).isLt⟩`, `(∀ i : Fin 5, o.getLsbD i.val = r.val.testBit i.val) ↔ r = r0` (by `BitVec.eq_of_getLsbD_eq` and `BitVec.eq_of_toNat_eq`). Thus wire `59 + r.val` of `cTree` holds `if r = r0 then s else false`.
   - `cTree := cPass.append cMin` passes wires `5..63` (`s, g[0..57]`) to `0..58` and appends `(gatedMintermTree 5)` on wires `0..5` to `59..90`. Cost = `62`.
3. **`cSparseXor : LUTCircuit 91 91`** (cost `≤ 96`):
   For each `j : Fin 58`, define `activeMintermWires j : List (Fin 91)` as `((List.finRange 32).filter fun r => (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j.val + 1)).map fun r => ⟨59 + r.val, by omega⟩`.
   Fold over `List.finRange 58` composing `xorList (activeMintermWires j) ⟨j.val + 1, by omega⟩` onto `wiring _ id`.
   - **Cost**: `(xorInto i k).cost = 1`, so `(xorList ts k).cost = ts.length`, so `cSparseXor.cost = ((List.finRange 58).map fun j => (activeMintermWires j).length).sum`. By finite list double-counting (induction on `l1`), this equals `((List.finRange 32).map fun r => mixedParityShiftHiWeight (Δ (BitVec.ofNat 5 r.val ^^^ 16#5))).sum ≤ 32 * 3 = 96` (using `hwt`).
   - **Eval**: Every wire in `activeMintermWires j` has index `≥ 59`, whereas destinations `⟨j.val + 1, _⟩` lie in `1..58` (disjoint from `0`, from `59..90`, and pairwise distinct by `List.nodup_finRange 58`). By induction on any `Nodup` list `js : List (Fin 58)` using `eval_xorList` and `parity.congr`, wire `0` stays `s`, wires `59..90` stay unchanged, and for `j ∈ js`, wire `j.val + 1` becomes `st ⟨j.val + 1, _⟩ ^^ parity st (activeMintermWires j)`.
   - By `parity.map` and a 5-line induction on `Nodup` lists for indicator functions `fun r => if r = r0 then s else false`, `parity st (activeMintermWires j) = if r0 ∈ filtered then s else false = (s && (Δ (BitVec.ofNat 5 r0.val ^^^ 16#5)).getLsbD (j.val + 1))`.
   - When `o = D world`, `BitVec.ofNat 5 r0.val = o.setWidth 5 = world.setWidth 5 ^^^ 16#5` (`hcoset world`), so XORing with `16#5` recovers `L := world.setWidth 5`.
4. **`cProj : LUTCircuit 91 59`** (cost = `0`): projects wires `0..58`.

Assembly `cHigh := cProj.comp (cSparseXor.comp (cTree.comp cStage1))` has total cost `cSel.cost + 62 + cSparseXor.cost ≤ 3936 + 62 + 96 = 4094`.
For any `world : u64`, pick `g := mixedParityPairGuess Δ world`. By `hsep world`, `s = world.getLsbD 5`.
- Bit `0` of output is `s = world.getLsbD 5 = (world.extractLsb' 5 59).getLsbD 0`.
- Bit `j + 1` (`j < 58`) is `g.val.testBit j ^^ (world.getLsbD 5 && (Δ L).getLsbD (j + 1))`. Since `g.val.testBit j = u.getLsbD (1 + j)` where `u = if world.getLsbD 5 then x ^^^ Δ L else x` and `x = world.extractLsb' 5 59`, splitting on `world.getLsbD 5` gives `x.getLsbD (j + 1)` in both cases.

---

## 4. Integration `[s5]` & 4-Point Semantic Audit of Subgoals `[s3]`, `[s4]`

Given `chunkX chunkZ : u64` and `hparity`:
1. Set `cX := chunkX.setWidth 60`, `cZ := chunkZ.setWidth 60`.
2. Obtain `⟨hnorm, hcoset, hparity60⟩` by inline `[s1]`.
3. Obtain `⟨Δ, hodd, hwt, hcf⟩ := mixed_parity_exists_low_weight_odd_shift cX cZ hparity60` (`[s3]`).
4. Obtain `⟨cSel, hcost, hsep⟩ := mixed_parity_low_weight_coset_selector cX cZ hparity60 Δ hodd hwt hcf` (`[s4]`).
5. Apply inline `[s2]` to `D := fun w => mixedParityNormSeed w cX cZ`, `Δ`, `cSel`, obtaining `⟨rs, cHigh, hpos, hle, hcostHigh, hsurj⟩`.
6. Rewrite `hsurj world` using `hnorm world` to conclude `High59Unranker chunkX chunkZ 4094`.

**4-Point Audit**:
- **Boundary & Counterexample**: `hparity` rules out same-parity chunks where `o[0..4] = w[0..4] ≠ w[0..4] ^^^ 16#5`; `hodd` ensures `w` and `w ^^^ ((Δ L) <<< 5)` always differ at bit 5 (never equal) and ensures `u[0] = false` so `mixedParityPairGuess` is 2-to-1 with disjoint pairs; `hcf` ensures the promise function in `[s4]` is set-theoretically consistent; `hwt` bounds shift weight `≤ 4` (`hiWeight ≤ 3`).
- **Hypothesis Completeness**: All 4 hypotheses (`hparity`, `hodd`, `hwt`, `hcf`) are explicit in Lean signatures.
- **Anti-Tautology & Progress**: `[s3]` has zero circuits (pure combinatorics on `BitVec 60 × BitVec 60`); `[s4]` fixes `rs = [2^58]`, reduces 59 outputs to 1 output, removes the inner `∃ g`, and removes `StateM`/`signExtend`/top-4 chunk bits; both `[s1]` and `[s2]` are proved inline.
- **Strict Typing**: No `Nat` subtraction or division in any definition or subgoal signature.
