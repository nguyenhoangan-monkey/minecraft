# Prover Notes: `decoration_seed_odd_chunk_proof`

## 1. Target Statement & Unfolding
Target:
```lean
theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))
```
Unfolding `DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, and `ConcreteUFast`:
For every `chunkX, chunkZ : u64`, we must exhibit:
- `N : Nat` with `0 < N` and `(N : ℝ) ≤ (2 : ℝ) ^ (58 : ℕ)` (equivalently `1 ≤ N ≤ 2^58`),
- `rs : List Nat` with `rs.prod = N`,
- `spec : AffineLUTSpec u64 rs 64` (i.e. `c : LUTCircuit (64 + digitWidth rs) 64`) with `c.program.cost affineLUTCost ≤ 4096`,
- completeness: for every `world : u64`, there exists `g : Fin rs.prod` such that
  `bvOfFn (c.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world`.

## 2. Core Mathematical Idea & Representation Change
Let `mask := chunkMask chunkX chunkZ = (16 : u64) * chunkX + (16 : u64) * chunkZ`.
The representation change splits the 64-bit reconstruction problem into:
1. **Low 5 bits (`world[0..4]`) via 2-adic linearization**:
   By `decorationSeed_xor_mask_setWidth` (`k = 0`), for all `world, chunkX, chunkZ : u64`,
   `(decorationSeed world chunkX chunkZ ^^^ mask).setWidth 5 = world.setWidth 5`.
   Moreover, `mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`, which forces:
   - `mask.getLsbD j = false` for all `j < 4`, so `world[0..3] = o[0..3]` directly (0 gates);
   - `mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)`, so `world[4] = o[4]` (0 gates) when `chunkX` and `chunkZ` have the same parity, and `world[4] = true ^^ o[4]` (2 gates via `xorConstInto true 4`) when they have opposite parity.
2. **High 59 bits (`world.extractLsb' 5 59`)**:
   Define `High59Unranker chunkX chunkZ budget` to assert the existence of `rs : List Nat` and `cHigh : LUTCircuit (64 + digitWidth rs) 59` with `0 < rs.prod ≤ 2^58`, `cHigh.program.cost affineLUTCost ≤ budget`, and surjectivity onto `world.extractLsb' 5 59`.
   Concatenating the 0-gate 5-wire selector `low5` with `cHigh` via `low5.append cHigh`, and composing with `xorConstInto true (4 : Fin 64)` iff `mask.getLsbD 4 = true`, lifts any `High59Unranker chunkX chunkZ (if mask.getLsbD 4 then 4094 else 4096)` into `DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.

## 3. Closed Proofs of the Provable Components (`s1`, `s2`, `s3`)

### Component 1 (`mask_low_bits_spec`)
Let `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`.
- Using `BitVec.toNat_add`, `BitVec.toNat_mul`, `Nat.mod_mod_of_dvd` (`32 ∣ 2^64` and `16 ∣ 2^64`):
  - `mask.toNat % 16 = 0`. For `j < 4`, `mask.getLsbD j = mask.toNat.testBit j = (mask.toNat % 2^4).testBit j = (0 : Nat).testBit j = false`.
  - `mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`.
    By `BitVec.testBit_toNat` and `Nat.testBit_mod_two_pow` (at `2^5 = 32`),
    `mask.getLsbD 4 = (mask.toNat % 32).testBit 4`.
    Since `x.getLsbD 0 = x.toNat.testBit 0 = decide (x.toNat % 2 = 1)`, checking all 4 cases `(chunkX.toNat % 2, chunkZ.toNat % 2) ∈ {0, 1}²` proves `mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)`.
  - For any `x : u64`, `x.getLsbD 0 = false` gives `x.toNat.testBit 0 = false`, so `x.toNat % 2 = 0`, hence `2 ∣ x.toNat`.

### Component 2 (`decoration_seed_of_high59_unranker`)
Given `hmask : ∀ j < 4, (chunkMask chunkX chunkZ).getLsbD j = false` and `hunrank : High59Unranker chunkX chunkZ (if (chunkMask chunkX chunkZ).getLsbD 4 then 4094 else 4096)`:
1. Unpack `rs`, `cHigh`, `hpos : 0 < rs.prod`, `hle : rs.prod ≤ 2^58`, `hcost`, `hsurj`.
2. Build `low5 : LUTCircuit (64 + digitWidth rs) 5 := Cslib.Circuits.Circuit.wiring _ (fun i : Fin 5 => Fin.castAdd (digitWidth rs) ⟨i.val, by omega⟩)`.
   Its cost is `0` (`Circuit.cost_wiring`), and its evaluation at `(inputWires rs o g)` on `i : Fin 5` is `o.getLsbD i.val` (`Circuit.eval_wiring`, `inputWires_castAdd`).
3. Build `base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh` (since `5 + 59 = 64` definitionally).
   By `Circuit.cost_append`, `base64.program.cost affineLUTCost = cHigh.program.cost affineLUTCost`.
   By `Circuit.eval_append`, `append_val_lt`, `append_val_ge`:
   - for `j < 5`: `base64.eval ... ⟨j, hj⟩ = o.getLsbD j`;
   - for `5 ≤ j < 64`: `base64.eval ... ⟨j, hj⟩ = cHigh.eval ... ⟨j - 5, by omega⟩`.
4. Define `c64 : LUTCircuit (64 + digitWidth rs) 64 := if (chunkMask chunkX chunkZ).getLsbD 4 then (xorConstInto true (4 : Fin 64)).comp base64 else base64`.
5. Cost bound:
   - If `mask.getLsbD 4 = true`: `cost(c64) = cost(base64) + 2 = cost(cHigh) + 2 ≤ 4094 + 2 = 4096`.
   - If `mask.getLsbD 4 = false`: `cost(c64) = cost(base64) = cost(cHigh) ≤ 4096`.
6. Bitwise completeness:
   Fix `world : u64`, let `o := decorationSeed world chunkX chunkZ`, obtain `g : Fin rs.prod` from `hsurj world`.
   From `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`, for every `j < 5`, `(o ^^^ mask).getLsbD j = world.getLsbD j`.
   We prove `bvOfFn (c64.eval affineLUTInterp (inputWires rs o g)) = world` by `BitVec.eq_of_getLsbD_eq`:
   - `j < 4`: `⟨j, hj⟩ ≠ (4 : Fin 64)`, so bit `j` is `o.getLsbD j = o.getLsbD j ^^ false = (o ^^^ mask).getLsbD j = world.getLsbD j` (using `hmask j`).
   - `j = 4`: if `mask.getLsbD 4 = true`, bit `4` is `true ^^ o.getLsbD 4 = o.getLsbD 4 ^^ mask.getLsbD 4 = world.getLsbD 4`; if `false`, bit `4` is `o.getLsbD 4 = o.getLsbD 4 ^^ mask.getLsbD 4 = world.getLsbD 4`.
   - `5 ≤ j < 64`: `⟨j, hj⟩ ≠ (4 : Fin 64)`, so bit `j` is `cHigh.eval ... ⟨j - 5, _⟩ = (bvOfFn (cHigh.eval ...)).getLsbD (j - 5) = (world.extractLsb' 5 59).getLsbD (j - 5) = world.getLsbD (5 + (j - 5)) = world.getLsbD j`.
7. Package into `DecorationSeedTheorem`:
   `Fast := fun N decode => ConcreteUFast u64 4096 N 64 decode`, `N := rs.prod`, `R := ⟨spec.eval, fun w => Classical.choose (hex w), fun w => Classical.choose_spec (hex w)⟩`.
   `(rs.prod : ℝ) ≤ ((2 ^ 58 : ℕ) : ℝ) = (2 : ℝ) ^ (58 : ℕ)` via `Nat.cast_le` and `Nat.cast_pow`.

### Component 3 (`even_even_high59_unranker`)
Given `hx : 2 ∣ chunkX.toNat` and `hz : 2 ∣ chunkZ.toNat`:
1. Take `rs := [2 ^ 58]`. Then `rs.prod = 2 ^ 58`, `0 < rs.prod`, `rs.prod ≤ 2 ^ 58`, and `hwidth : digitWidth [2 ^ 58] = 58`.
2. Wire selector `wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58])`:
   - `i.val = 0 ↦ Fin.castAdd _ (5 : Fin 64)` (reads `o.getLsbD 5`),
   - `i.val ≠ 0 ↦ Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩` (reads `g.val.testBit (i.val - 1)`).
3. `cHigh := (xorConstInto ((chunkMask chunkX chunkZ).getLsbD 5) (0 : Fin 59)).comp (Cslib.Circuits.Circuit.wiring _ wireEvenHigh)`.
   Cost: `0 + 2 = 2 ≤ 4096`.
4. Completeness: for `world : u64`, set `g : Fin [2 ^ 58].prod := ⟨world.toNat / 64, ...⟩`.
   By `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 1) (by simpa using hx) (by simpa using hz)`, `(o ^^^ mask).setWidth 6 = world.setWidth 6`, so `(o ^^^ mask).getLsbD 5 = world.getLsbD 5`.
   For `i : Nat` with `i < 59`:
   - `i = 0`: bit 0 of `bvOfFn (cHigh.eval ...)` is `mask.getLsbD 5 ^^ o.getLsbD 5 = (o ^^^ mask).getLsbD 5 = world.getLsbD 5 = (world.extractLsb' 5 59).getLsbD 0`.
   - `1 ≤ i < 59`: bit `i` is `g.val.testBit (i - 1) = (world.toNat / 2^6).testBit (i - 1) = world.toNat.testBit (6 + (i - 1)) = world.getLsbD (5 + i) = (world.extractLsb' 5 59).getLsbD i`.

## 4. Analysis of the Odd-Chunk Obstacle (`s4`: `odd_chunk_high59_unranker`)
When `chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true`:
- `decorationSeed_xor_mask_setWidth` stops at `k = 0` (only `world[0..4]` is 2-adically linear).
- Bit 5 of `o` is:
  - `world[5] ⊕ mask[5] ⊕ a[1]` for `(Odd, Even)`,
  - `world[5] ⊕ mask[5] ⊕ b[1]` for `(Even, Odd)`,
  - `world[5] ⊕ mask[5] ⊕ a[1] ⊕ b[1]` for `(Odd, Odd)`,
  where `a = nextLongJ(xSetSeed(world)) ||| 1`, `b = nextLongJ(state1) ||| 1`.
- Whitebox cryptanalytic obstruction:
  1. `xSetSeed` evaluates `mix64` twice (4 full 64-bit multiplications by `kMix1, kMix2`), and the cone of influence of even the single bit `a[1] = r2[33]` covers all 64 bits of both `lo` and `hi` (due to `rotl(lo1 + hi1, 17)` carries and `mix64` xorshift diffusion), requiring `> 10,000` GF(2) gates for forward evaluation, well above the 4096-gate limit.
  2. Guessing 58 bits of `a[1..59]` instead of `w` fails because `a(w)[1..59]` on a single 5-bit coset `W_L` has image size `≈ (1 - 1/e) · 2^59 ≈ 0.632 · 2^59 > 2^58`.
  3. Guessing 58 bits of `lo` or `hi` fails because `mix64` mixes top bits into bit 0 (`s[0..4]` determines 0 bits of `lo`), leaving 6 unknown bits of `lo`, and `mix64⁻¹` alone requires two full 64-bit constant multiplications.
  4. Forward pair-testing `if D(w_0) == o then w_0 else w_1` fails both on gate budget and on collisions (`~16` expected colliding pairs `D(w_0) = D(w_0 ⊕ 32)`).
  5. Conversely, refuting `odd_chunk_high59_unranker` in Lean requires an unconditional `> 4094`-gate (`> 33.5n`) circuit lower bound over the full basis `{const, xor, and}`, since information-theoretically `max_o |D⁻¹(o)| ≈ 15 << 2^58`.

## 5. Combination (`s5`, inline glue)
Given `chunkX, chunkZ : u64`:
1. Call `mask_low_bits_spec chunkX chunkZ` to get `hmask`, `hbit4`, `hdivX`, `hdivZ`.
2. Case split on `hx0 : chunkX.getLsbD 0` and `hz0 : chunkZ.getLsbD 0`:
   - `(false, false)`: `hbit4` gives `(chunkMask chunkX chunkZ).getLsbD 4 = false`, so the required budget is `4096`; apply `decoration_seed_of_high59_unranker` with `even_even_high59_unranker chunkX chunkZ (hdivX hx0) (hdivZ hz0)`.
   - `(true, false)`, `(false, true)`, `(true, true)`: apply `decoration_seed_of_high59_unranker` with `odd_chunk_high59_unranker chunkX chunkZ (Or.inl hx0 | Or.inr hz0)`.
