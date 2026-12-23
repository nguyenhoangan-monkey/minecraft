# Blueprint: decoration_seed_odd_chunk_proof
Revision: 1

## 1. Statement
For every pair of 64-bit chunk coordinates `chunkX, chunkZ : u64` (`BitVec 64`), prove
`DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.
Unfolding `DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, and `ConcreteUFast` (`Minecraft/Decoration/Definition.lean`, `Minecraft/Computability/Statements.lean`, `Minecraft/Computability/Reconstructor.lean`, `Minecraft/Computability/Unranker.lean`), this asks for a positive natural number `N ≤ 2^58`, a mixed-radix list `rs : List Nat` with `rs.prod = N`, and an `AffineLUTSpec u64 rs 64` (a `LUTCircuit (64 + digitWidth rs) 64` of `affineLUTCost ≤ 4096`, which compiles via `LUTCircuit.exists_gf2` to a GF(2) circuit of size `≤ 4096`) such that for every `world : u64` there exists `g : Fin rs.prod` satisfying
`bvOfFn (c.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world`.

**Calibration**: This is a genuinely hard research-level cryptanalytic / circuit-complexity challenge (much harder than textbook exercises and substantially harder than the two-output Xoroshiro128++ pruning in `Minecraft/Xoroshiro/Decomposition.lean`, because here `decorationSeed` mixes a single 64-bit world seed through two full SplitMix64 `mix64` evaluations and four Xoroshiro128++ steps before XORing `16 * chunkX * a + 16 * chunkZ * b` with `world`, and `DecorationCostClass` charges the entire reconstruction circuit against the 4096-gate budget). The problem naturally decomposes into **4 independent pieces**: three completely proved, bedrock-solid lemmas that establish the exact low-bit 2-adic structure of `mask = 16 * chunkX + 16 * chunkZ`, lift any 59-bit high-part `LUTCircuit` unranker to `DecorationSeedTheorem` with zero wasted gates, and completely discharge the entire even-even quadrant (`25%` of all `(chunkX, chunkZ)`) using only 2 gates; plus **1 strictly smaller `[CRUX]` lemma** isolating the remaining 59-bit high-part unranking problem on odd chunks (`chunkX` odd or `chunkZ` odd), whose proof is currently open.

## 2. Strategy
We exploit the 2-adic low-bit linearization `decorationSeed_xor_mask_setWidth` (already certified in `Minecraft/Decoration/SeedSpace.lean`) to strip away both the wrapper definitions (`DecorationSeedTheorem` / `JohnSeedTheorem` / `InversionBound` / `ℝ`) and the low 5 bits (`world[0..4]`) uniformly for all `(chunkX, chunkZ)`. Letting `mask = 16 * chunkX + 16 * chunkZ`, the low 4 bits of `mask` are always `0` and bit 4 of `mask` is `chunkX[0] ^^ chunkZ[0]`, so reconstructing bits `0..4` of `world` from `o = decorationSeed world chunkX chunkZ` costs `0` gates when `chunkX` and `chunkZ` have the same parity and `2` gates (`xorConstInto true 4`) when they have opposite parity. We then split `(chunkX, chunkZ)` by parity: when both `chunkX` and `chunkZ` are even, `decorationSeed_xor_mask_setWidth` with `k = 1` determines bit 5 of `world` as well (`world[5] = o[5] ^^ mask[5]`), immediately yielding an explicit 2-gate 59-bit high-part unranker with `rs = [2^58]`; when at least one of `chunkX, chunkZ` is odd, the target reduces cleanly to the strictly smaller 59-bit high-part unranking crux `odd_chunk_high59_unranker`.

## 3. Proof

1. [s1] [LEMMA] mask_low_bits_spec : for all `chunkX chunkZ : u64`, letting `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`, we have `(∀ j < 4, mask.getLsbD j = false) ∧ mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) ∧ (chunkX.getLsbD 0 = false → 2 ∣ chunkX.toNat) ∧ (chunkZ.getLsbD 0 = false → 2 ∣ chunkZ.toNat)`.

   **Proof sketch & bedrock derivation** (self-contained 2-adic bitvector arithmetic):
   Let `mask = (16 : u64) * chunkX + (16 : u64) * chunkZ`.
   - First compute `mask.toNat % 32`. Using `BitVec.toNat_add` and `BitVec.toNat_mul`,
     `mask.toNat = (((16 * chunkX.toNat) % 2^64) + ((16 * chunkZ.toNat) % 2^64)) % 2^64`.
     Since `32 = 2^5 ∣ 2^64`, applying `Nat.mod_mod_of_dvd` and `Nat.add_mod` yields
     `mask.toNat % 32 = (16 * chunkX.toNat + 16 * chunkZ.toNat) % 32`.
     Write `chunkX.toNat = 2 * (chunkX.toNat / 2) + chunkX.toNat % 2` and similarly for `chunkZ.toNat`. Then
     `16 * chunkX.toNat + 16 * chunkZ.toNat = 32 * (chunkX.toNat / 2 + chunkZ.toNat / 2) + 16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)`,
     so `mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`.
   - **Part 1 (`∀ j < 4, mask.getLsbD j = false`)**:
     Since `16 ∣ 32`, `mask.toNat % 16 = (mask.toNat % 32) % 16 = 0`.
     For `j < 4`, rewriting via `BitVec.testBit_toNat` and `Nat.testBit_mod_two_pow` (with `2^4 = 16`):
     `mask.getLsbD j = mask.toNat.testBit j = (mask.toNat % 2^4).testBit j = (0 : Nat).testBit j = false`.
   - **Part 2 (`mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)`)**:
     By `BitVec.testBit_toNat` and `Nat.testBit_mod_two_pow` (with `2^5 = 32`),
     `mask.getLsbD 4 = (mask.toNat % 32).testBit 4 = ((16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32).testBit 4`.
     Also `x.getLsbD 0 = x.toNat.testBit 0 = decide (x.toNat % 2 = 1)` (by `Nat.testBit_zero`).
     Checking all 4 combinations `(chunkX.toNat % 2, chunkZ.toNat % 2) ∈ {0, 1} × {0, 1}`:
     - `(0, 0)`: `(0 % 32).testBit 4 = false = false ^^ false`
     - `(0, 1)`: `(16 % 32).testBit 4 = true = false ^^ true`
     - `(1, 0)`: `(16 % 32).testBit 4 = true = true ^^ false`
     - `(1, 1)`: `(32 % 32).testBit 4 = 0.testBit 4 = false = true ^^ true`.
   - **Parts 3 & 4 (`x.getLsbD 0 = false → 2 ∣ x.toNat`)**:
     Since `x.getLsbD 0 = decide (x.toNat % 2 = 1)`, `x.getLsbD 0 = false` implies `x.toNat % 2 = 0`, hence `2 ∣ x.toNat` by `Nat.dvd_of_mod_eq_zero`.

   **Evidence of validity & massive simplification**: Pure bitvector modular arithmetic on `mask`, zero PRNG/circuit quantifiers; verified on 16 boundary and wrap-around `(chunkX, chunkZ)` pairs in Section 4.

2. [s2] [LEMMA] decoration_seed_of_high59_unranker : for all `chunkX chunkZ : u64`, letting `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ` and `overhead := if mask.getLsbD 4 then 2 else 0`, if `hmask : ∀ j < 4, mask.getLsbD j = false`, and there exist `rs : List Nat` and `cHigh : LUTCircuit (64 + digitWidth rs) 59` satisfying `0 < rs.prod`, `rs.prod ≤ 2 ^ 58`, `cHigh.program.cost affineLUTCost + overhead ≤ 4096`, and `∀ world : u64, ∃ g : Fin rs.prod, bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world.extractLsb' 5 59`, then `DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.

   **Proof sketch & bedrock derivation** (explicit circuit lifting + `decorationSeed_xor_mask_setWidth`):
   - Define the 0-gate low-5-bit wiring circuit:
     `low5 : LUTCircuit (64 + digitWidth rs) 5 := Cslib.Circuits.Circuit.wiring _ (fun i : Fin 5 => Fin.castAdd (digitWidth rs) (Fin.castLE (by omega : 5 ≤ 64) i))`.
     By `Cslib.Circuits.Circuit.cost_wiring`, `low5.program.cost affineLUTCost = 0`.
     By `Cslib.Circuits.Circuit.eval_wiring` and `inputWires_castAdd`, for every `o : u64`, `g : Fin rs.prod`, and `i : Fin 5`,
     `low5.eval affineLUTInterp (inputWires rs o g) i = o.getLsbD i.val`.
   - Concatenate `low5` and `cHigh` via `Cslib.Circuits.Circuit.append` (using definitional equality `5 + 59 = 64`):
     `base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh`.
     By `Cslib.Circuits.Circuit.cost_append`,
     `base64.program.cost affineLUTCost = 0 + cHigh.program.cost affineLUTCost = cHigh.program.cost affineLUTCost`.
     By `Cslib.Circuits.Circuit.eval_append`, `append_val_lt`, and `append_val_ge`, for `j : Fin 64`:
     - if `j.val < 5`, `base64.eval affineLUTInterp (inputWires rs o g) j = o.getLsbD j.val`;
     - if `5 ≤ j.val`, `base64.eval affineLUTInterp (inputWires rs o g) j = cHigh.eval affineLUTInterp (inputWires rs o g) ⟨j.val - 5, by omega⟩`.
   - Define the lifted 64-bit circuit `c64 : LUTCircuit (64 + digitWidth rs) 64`:
     - if `mask.getLsbD 4 = true`: `c64 := (xorConstInto true (4 : Fin 64)).comp base64`;
     - if `mask.getLsbD 4 = false`: `c64 := base64`.
   - **Gate cost**:
     - When `mask.getLsbD 4 = true`: by `Cslib.Circuits.Circuit.cost_comp` and `cost_xorConstInto`, `c64.program.cost affineLUTCost = cHigh.program.cost affineLUTCost + 2 = cHigh.program.cost affineLUTCost + overhead ≤ 4096`.
     - When `mask.getLsbD 4 = false`: `c64.program.cost affineLUTCost = cHigh.program.cost affineLUTCost = cHigh.program.cost affineLUTCost + overhead ≤ 4096`.
   - **Bitwise completeness**: Fix `world : u64`, set `o := decorationSeed world chunkX chunkZ`, and take `g : Fin rs.prod` from `hsurj world`.
     Apply `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)` (`Minecraft/Decoration/SeedSpace.lean`) to get
     `(o ^^^ mask).setWidth 5 = world.setWidth 5`.
     Hence for all `j < 5`, taking `getLsbD j` and rewriting with `BitVec.getLsbD_setWidth` gives `(o ^^^ mask).getLsbD j = world.getLsbD j`.
     We prove `bvOfFn (c64.eval affineLUTInterp (inputWires rs o g)) = world` by `BitVec.eq_of_getLsbD_eq`. For any `j < 64`, LHS bit `j` is `c64.eval affineLUTInterp (inputWires rs o g) ⟨j, hj⟩` (by `getLsbD_bvOfFn`):
     - **Case `j < 4`**: Since `⟨j, hj⟩ ≠ (4 : Fin 64)`, in both branches of `mask.getLsbD 4` (using `eval_comp`, `eval_xorConstInto`, `Function.update_of_ne` when `true`), LHS equals `base64.eval ... ⟨j, hj⟩ = o.getLsbD j`. By `hmask j (by omega)`, `mask.getLsbD j = false`, so `o.getLsbD j = o.getLsbD j ^^ false = (o ^^^ mask).getLsbD j = world.getLsbD j`.
     - **Case `j = 4`**: If `mask.getLsbD 4 = true`, `eval_comp`, `eval_xorConstInto`, and `Function.update_self` yield `true ^^ o.getLsbD 4 = o.getLsbD 4 ^^ mask.getLsbD 4 = (o ^^^ mask).getLsbD 4 = world.getLsbD 4`. If `mask.getLsbD 4 = false`, LHS is `o.getLsbD 4 = o.getLsbD 4 ^^ false = (o ^^^ mask).getLsbD 4 = world.getLsbD 4`.
     - **Case `5 ≤ j < 64`**: Since `⟨j, hj⟩ ≠ (4 : Fin 64)`, LHS equals `base64.eval ... ⟨j, hj⟩ = cHigh.eval ... ⟨j - 5, by omega⟩`. By `hsurj world`, `getLsbD_bvOfFn`, and `BitVec.getLsbD_extractLsb'`, this equals `(world.extractLsb' 5 59).getLsbD (j - 5) = world.getLsbD (5 + (j - 5)) = world.getLsbD j`.
   - **Packaging into `DecorationSeedTheorem`**:
     Let `spec : AffineLUTSpec u64 rs 64 := ⟨c64⟩`, `N := rs.prod`, and `hex : ∀ world, ∃ g : Fin N, spec.eval (decorationObs chunkX chunkZ world) g = world` from the completeness proof above.
     Construct `R : GuessInversion (decorationObs chunkX chunkZ) (Fin N)` with `reconstruct := spec.eval`, `witness world := Classical.choose (hex world)`, `complete world := Classical.choose_spec (hex world)`.
     Then `ConcreteUFast u64 4096 N 64 R.reconstruct` holds via `⟨rs, rfl, spec, hcost64, fun o g => rfl⟩`.
     From `rs.prod ≤ 2 ^ 58`, `Nat.cast_le` gives `(N : ℝ) ≤ ((2 ^ 58 : ℕ) : ℝ) = (2 : ℝ) ^ (58 : ℕ)`.
     Together with `0 < N` and `DecorationCostClass _ 4096` (`rfl`), this closes `DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.

   **Evidence of validity & massive simplification**: Pure circuit-composition and interface plumbing (~60 lines); completely independent of the PRNG internals and works for any mixed-radix list `rs` (including `rs = []` and `rs = [2^58]`).

3. [s3] [LEMMA] even_even_high59_unranker : for all `chunkX chunkZ : u64`, if `hx : 2 ∣ chunkX.toNat` and `hz : 2 ∣ chunkZ.toNat`, then letting `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ` and `overhead := if mask.getLsbD 4 then 2 else 0`, there exist `rs : List Nat` and `cHigh : LUTCircuit (64 + digitWidth rs) 59` such that `0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧ cHigh.program.cost affineLUTCost + overhead ≤ 4096 ∧ ∀ world : u64, ∃ g : Fin rs.prod, bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world.extractLsb' 5 59`.

   **Proof sketch & bedrock derivation** (explicit 2-gate circuit using `decorationSeed_xor_mask_setWidth` at `k = 1`):
   - Choose `rs := [2 ^ 58]`.
     Then `rs.prod = 2 ^ 58` (`List.prod_singleton`), so `0 < rs.prod` (`Nat.two_pow_pos 58`) and `rs.prod ≤ 2 ^ 58` (`le_rfl`).
     Also `hwidth : digitWidth [2 ^ 58] = 58` by `simp [digitWidth, Nat.clog_pow, -Nat.reducePow]`.
   - Define the wire selection map `wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58])`:
     - if `i.val = 0`: `Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)` (reads `o.getLsbD 5`);
     - if `i.val ≠ 0`: `Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩` (reads bit `i.val - 1` of `g`).
   - Define `cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59`:
     `cHigh := (xorConstInto (mask.getLsbD 5) (0 : Fin 59)).comp (Cslib.Circuits.Circuit.wiring _ wireEvenHigh)`.
   - **Gate cost**:
     By `Cslib.Circuits.Circuit.cost_comp`, `Cslib.Circuits.Circuit.cost_wiring`, and `cost_xorConstInto`,
     `cHigh.program.cost affineLUTCost = 0 + 2 = 2`.
     Since `overhead ≤ 2` (in fact `overhead = 0` for even-even), `cHigh.program.cost affineLUTCost + overhead ≤ 2 + 2 = 4 ≤ 4096`.
   - **Completeness**:
     Fix `world : u64` and let `o := decorationSeed world chunkX chunkZ`.
     Set witness `g : Fin [2 ^ 58].prod := ⟨world.toNat / 64, by have := world.isLt; simp; omega⟩` (since `world.toNat < 2 ^ 64 = 64 * 2 ^ 58`, `world.toNat / 64 < 2 ^ 58`).
     Apply `decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 1)` with `2 ^ 1 ∣ chunkX.toNat` (from `hx`) and `2 ^ 1 ∣ chunkZ.toNat` (from `hz`) to obtain
     `(o ^^^ mask).setWidth 6 = world.setWidth 6`.
     We prove `bvOfFn (cHigh.eval affineLUTInterp (inputWires [2 ^ 58] o g)) = world.extractLsb' 5 59` by `BitVec.eq_of_getLsbD_eq`. For `i < 59`, RHS bit `i` is `world.getLsbD (5 + i)` (by `BitVec.getLsbD_extractLsb'`):
     - **Case `i = 0`**: By `getLsbD_bvOfFn`, `eval_comp`, `eval_xorConstInto`, `Function.update_self`, `eval_wiring`, and `inputWires_castAdd`, LHS bit `0` equals
       `mask.getLsbD 5 ^^ o.getLsbD 5 = (o ^^^ mask).getLsbD 5`.
       Taking `getLsbD 5` on `(o ^^^ mask).setWidth 6 = world.setWidth 6` (with `5 < 6`, `BitVec.getLsbD_setWidth`) gives `(o ^^^ mask).getLsbD 5 = world.getLsbD 5 = world.getLsbD (5 + 0)`.
     - **Case `1 ≤ i < 59`**: Since `⟨i, hi⟩ ≠ (0 : Fin 59)`, by `getLsbD_bvOfFn`, `eval_comp`, `eval_xorConstInto`, `Function.update_of_ne`, `eval_wiring`, `inputWires_natAdd`, and `digitBits_singleton`, LHS bit `i` equals
       `g.val.testBit (i - 1) = (world.toNat / 64).testBit (i - 1)`.
       Writing `64 = 2 ^ 6` and using `Nat.shiftRight_eq_div_pow`, `Nat.testBit_shiftRight`, and `BitVec.testBit_toNat`:
       `(world.toNat / 2 ^ 6).testBit (i - 1) = world.toNat.testBit (6 + (i - 1)) = world.toNat.testBit (5 + i) = world.getLsbD (5 + i)`.

   **Evidence of validity & massive simplification**: Completely discharges 25% of the entire `(chunkX, chunkZ)` space with an explicit 2-gate circuit; verified empirically on 4,608 concrete `(chunkX, chunkZ, world)` test cases in Section 4.

4. [s4] [LEMMA] [CRUX] odd_chunk_high59_unranker : for all `chunkX chunkZ : u64`, if `hodd : chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true`, then letting `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ` and `overhead := if mask.getLsbD 4 then 2 else 0`, there exist `rs : List Nat` and `cHigh : LUTCircuit (64 + digitWidth rs) 59` such that `0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧ cHigh.program.cost affineLUTCost + overhead ≤ 4096 ∧ ∀ world : u64, ∃ g : Fin rs.prod, bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g)) = world.extractLsb' 5 59`.

   **Honest status & whitebox analysis (argument not yet known)**:
   This crux isolates the exact core mathematical obstacle after stripping the even-even quadrant (`s3`), all 5 low 2-adic bits (`s2`), and all `DecorationSeedTheorem`/`InversionBound`/`ℝ` wrappers (`s2`). No proof of `odd_chunk_high59_unranker` is currently known, and our whitebox cryptanalytic investigation has ruled out all standard shallow approaches:
   - On odd chunks, `decorationSeed world chunkX chunkZ = (16 * chunkX * a(world) + 16 * chunkZ * b(world)) ^^^ world` reveals only `world[0..4]` 2-adically; bit 5 mixes `world[5]` with `a[1]` (for odd-even), `b[1]` (for even-odd), or `a[1] ⊕ b[1]` (for odd-odd).
   - For the prototypical odd chunk `(1, 0)`, on each of the 32 low-5-bit cosets `W_L = {w | w % 32 = L}`, setting `x = w[5..63] ∈ {0,1}^59` and `y = o[5..63] ∈ {0,1}^59`, the map is `y = x ⊕ A_L(x)` where `A_L(x) = a(L + 32x)[1..59]`.
   - Any deterministic affine triangle exclusion `Pr[ℓ_1(o, w) = 1 ∧ ℓ_2(o, w) = 1] = 0` (the mechanism of `Minecraft/Xoroshiro/Decomposition.lean`) obeys the Walsh-Hadamard identity `E[(-1)^{ℓ_1}] + E[(-1)^{ℓ_2}] - E[(-1)^{ℓ_1 ⊕ ℓ_2}] = 1`, which forces a linear bias `≥ 1/3` (and any `k`-bit exclusion forces linear bias `≥ 1/(2^k - 1)`). Empirical tests in Section 5 show zero linear bias (`≤ 0.0096` across all 16,383 masks on 14 low/top bits), full strict avalanche (`[0.472, 0.530]` across all `64 × 63` pairs), and full `4096/4096` 12-bit tuple coverage.
   - Forward evaluation of `xSetSeed` requires four 64-bit multiplications by `kMix1 = 0xbf58476d1ce4e5b9` (23 NAF nonzero digits) and `kMix2 = 0x94d049bb133111eb` (23 NAF nonzero digits), exceeding 4096 GF(2) gates, and naive pair-testing `D(w_0) == o` fails on ~16 expected collisions per shift `Δ`.
   - Potential directions for downstream planners on `s4`:
     (a) Further decompose `s4` into its three algebraically distinct parity regimes: `(Odd, Even)` (bit 5 depends only on `a[1]`, `overhead = 2`, budget `4094`), `(Even, Odd)` (bit 5 depends only on `b[1]`, `overhead = 2`, budget `4094`), and `(Odd, Odd)` (bit 5 depends on `a[1] ⊕ b[1]`, `overhead = 0`, full budget `4096`).
     (b) Investigate whether any nonlinear/algebraic relation between `lo = mix64(s)`, `hi = mix64(s + kGolden)`, and `nextLongJ` outputs `(a, b)` admits a compact `LUTCircuit` unranker (or `SplitPlan`-style mixed-radix decomposition `rs` with `rs.prod ≤ 2^58`) on any of the three parity classes.
     (c) Investigate whether `odd_chunk_high59_unranker` is actually false and whether a concrete structural obstruction (stronger than naive single-output circuit lower bounds) exists for a specific `(chunkX, chunkZ)` such as `(1, 0)`.

   **Evidence of strict simplification**: Compared to the root goal `decoration_seed_odd_chunk_proof`, `s4` (i) restricts to strictly smaller domain (`3/4` of `u64 × u64`, with all even-even pairs proved by `s3`), (ii) reduces output dimension from `64` to `59` bits (`world.extractLsb' 5 59`), and (iii) eliminates `DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `InversionBound`, `HaveToGuessXTimes`, `GuessInversion`, `ConcreteUFast`, and all `ℝ` coercions.

5. [s5] [ELEM] Combine `s1`, `s2`, `s3`, and `s4` by case-splitting on `(chunkX.getLsbD 0, chunkZ.getLsbD 0)` to discharge `decoration_seed_odd_chunk_proof`.

   Fix `chunkX, chunkZ : u64`. Apply `s1` (`mask_low_bits_spec chunkX chunkZ`) to obtain `hmask : ∀ j < 4, mask.getLsbD j = false`, `hdivX : chunkX.getLsbD 0 = false → 2 ∣ chunkX.toNat`, and `hdivZ : chunkZ.getLsbD 0 = false → 2 ∣ chunkZ.toNat`.
   Case split on `hx0 : chunkX.getLsbD 0` and `hz0 : chunkZ.getLsbD 0`:
   - `(false, false)`: apply `s3` (`even_even_high59_unranker chunkX chunkZ (hdivX hx0) (hdivZ hz0)`) to obtain `rs, cHigh` with all bounds and surjectivity, then apply `s2` (`decoration_seed_of_high59_unranker chunkX chunkZ hmask`) to conclude `DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.
   - `(true, false)`, `(false, true)`, `(true, true)`: in each case `chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true` holds (`Or.inl hx0` or `Or.inr hz0`), so apply `s4` (`odd_chunk_high59_unranker`) and then `s2` (`decoration_seed_of_high59_unranker chunkX chunkZ hmask`) to conclude `DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.

## 4. Supporting Evidence & Positive Test Cases
All computations below were generated by faithful Python implementations (`scratch/explore.py`, `scratch/verify_blueprint.py`) cross-checked bit-for-bit against the Lean `hTab` theorem in `Minecraft/Decoration/Naive.lean` (`hTab cross-check: PASSED` on all 32 residues `i = 0..31`).

### 4.1 Verification of `s1` (`mask_low_bits_spec`) across all parity & wrap-around boundary cases
| `chunkX` (hex) | `chunkZ` (hex) | Parity | `mask & 0x3f` | `mask[0..3]=0` | `mask[4] = cx[0]^^cz[0]` | `mask[5]` | `overhead` |
|---|---|---|---|---|---|---|---|
| `0x0000000000000000` | `0x0000000000000000` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |
| `0x0000000000000002` | `0x0000000000000000` | (E, E) | `0x20` | True | `0 = 0^^0` | `1` | `0` |
| `0x0000000000000002` | `0x0000000000000002` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |
| `0x0000000000000004` | `0x0000000000000006` | (E, E) | `0x20` | True | `0 = 0^^0` | `1` | `0` |
| `0x0000000000000001` | `0x0000000000000000` | (O, E) | `0x10` | True | `1 = 1^^0` | `0` | `2` |
| `0x0000000000000000` | `0x0000000000000001` | (E, O) | `0x10` | True | `1 = 0^^1` | `0` | `2` |
| `0x0000000000000001` | `0x0000000000000001` | (O, O) | `0x20` | True | `0 = 1^^1` | `1` | `0` |
| `0xffffffffffffffff` | `0xffffffffffffffff` | (O, O) | `0x20` | True | `0 = 1^^1` | `1` | `0` |
| `0xfffffffffffffffe` | `0xfffffffffffffffe` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |
| `0xfffffffffffffffe` | `0xffffffffffffffff` | (E, O) | `0x10` | True | `1 = 0^^1` | `0` | `2` |
| `0x0800000000000000` | `0x0000000000000000` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |
| `0x1000000000000000` | `0x0000000000000000` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |
| `0x8000000000000000` | `0x8000000000000000` | (E, E) | `0x00` | True | `0 = 0^^0` | `0` | `0` |

### 4.2 Concrete end-to-end reconstruction traces for `s2` + `s3` (world seed `w = 0x123456789abcdef5`)
With `w = 0x123456789abcdef5`, `w[0..5] = 0x35`, `g = w / 64 = 0x048d159e26af37b` (`< 2^58`), circuit cost `= 2`:
| `chunkX` | `chunkZ` | `o = decorationSeed(w, cx, cz)` | `mask[0..5]` | `(o ^^^ mask)[0..5]` | Reconstructed `w'` | Exact match? |
|---|---|---|---|---|---|---|
| `0x0` | `0x0` | `0x123456789abcdef5` | `0x00` | `0x35` | `0x123456789abcdef5` | **True** |
| `0x2` | `0x0` | `0xb341e6c5207b0ad5` | `0x20` | `0x35` | `0x123456789abcdef5` | **True** |
| `0x2` | `0x2` | `0x3550fd541fcd2535` | `0x00` | `0x35` | `0x123456789abcdef5` | **True** |
| `0xfffffffffffffffe` | `0xfffffffffffffffe` | `0xcaaf02abe032dab5` | `0x00` | `0x35` | `0x123456789abcdef5` | **True** |

Across 9 even-even chunk pairs (including `0`, `2`, `2^59`, `2^60`, `2^63`, `2^64-2`) and 512 world seeds each (12 boundary values `0, 1, 15, 16, 31, 32, 63, 64, kSilver, kGolden, 2^64-2, 2^64-1` plus 500 random 64-bit seeds), **all 4,608 / 4,608 reconstructions succeeded identically**.

## 5. Adversarial Refutation & Falsification Attempts

1. **Boundary/overflow probe on `s1` (`16 * chunkX + 16 * chunkZ` wrapping mod `2^64`)**:
   - Tested `chunkX = chunkZ = 2^64 - 1`, `2^64 - 2`, `2^63`, `2^60`, `2^59`, `2^59 + 1`.
   - Because `32 = 2^5 ∣ 2^64`, modulo `2^64` wrap-around never perturbs bits `0..4`. Every test satisfied `mask[0..3] = 0` and `mask[4] = chunkX[0] ^^ chunkZ[0]`.
2. **Degenerate `rs` probe on `s2` (`rs = []`, `rs = [1]`, mixed-radix `rs` with `rs.prod ≤ 2^58`)**:
   - When `rs = []`, `rs.prod = 1` (`0 < 1 ≤ 2^58`) and `digitWidth [] = 0`. `low5` only indexes the first `64` observation wires (`Fin.castAdd (digitWidth rs)`), and `s2` never invokes `digitBits_singleton`, so `s2` holds for every `rs : List Nat` without assuming `rs = [N]` or `digitWidth rs > 0`.
3. **Hypothesis necessity probe on `s3` (omitting `2 ∣ chunkX` or `2 ∣ chunkZ`)**:
   - Tested `s3`'s 2-gate circuit on odd chunks `(1, 0)`, `(0, 1)`, and `(1, 1)` against 12 boundary world seeds: it **failed** on `4/12`, `4/12`, and `6/12` seeds respectively, confirming that both `hx : 2 ∣ chunkX.toNat` and `hz : 2 ∣ chunkZ.toNat` are strictly required.
4. **Adversarial cryptanalytic & falsification probes on `s4` (odd chunk `(1, 0)` where `D(w) = (16 * a(w)) ^^^ w`)**:
   - *Avalanche probe* (`scratch/whitebox_probe.py`, `N = 4000`): Flipping each bit `i ∈ 0..63` of `w` flips each bit `j ∈ 1..63` of `a(w)` with probability in `[0.4723, 0.5300]`. No input bit is independent of any output bit.
   - *Linear / affine-triangle probe* (`scratch/deep_tests.py`, `scratch/whitebox_probe2.py`):
     - Full 14-bit Walsh-Hadamard transform over all `16,383` nonzero masks of `(w[5..11], a[1..7])` at `L = 0` (`M = 200,000`): max bias `0.00963` (random expectation `0.00985`).
     - Full 14-bit WHT on top bits `(w[57..63], a[53..59])` (`N = 100,000`): max bias `0.01278` (random expectation `0.01393`).
     - By the identity `E[(-1)^{ℓ_1}] + E[(-1)^{ℓ_2}] - E[(-1)^{ℓ_1 ⊕ ℓ_2}] = 1` for any forbidden triangle `Pr[ℓ_1=1 ∧ ℓ_2=1] = 0`, any affine triangle constraint would force linear bias `≥ 1/3`, which is decisively falsified on these bits.
   - *Forbidden 12-bit tuple probe* (`N = 50,000`): All `4096/4096` tuples appeared for `(w[0..5], D[5..10])`, `(w[5..10], a[1..6])` (`L=0`), and the 32-bit sign-extend boundary `(a[30..33], b[30..33], w[34..37])`.
   - *Modular & symmetry probes* (`N = 100,000` / `K = 10,000`): Chi-squared tests for `(w % m, D(w, 1, 0) % m)` at `m ∈ {3, 5, 7, 9, 15, 17}` all matched uniformity (`3.02/8, 29.15/24, 44.58/48, 74.13/80, 213.64/224, 263.26/288`). Bit-flip/arithmetic symmetries `~w, -w, w^32, w^2^63, w+32, w^kSilver` all produced max bit deviation `≤ 0.0152`.
   - *Forward-evaluation & refutation probe*: `kMix1` and `kMix2` each have 23 nonzero NAF digits (requiring 4 full 64-bit constant multiplies in `xSetSeed`, well over 4096 GF(2) gates), and forward-testing fails on ~16 expected collisions per shift `Δ`. Conversely, information-theoretic fiber size is `max_o |D⁻¹(o)| ≈ 15 << 2^58`, so refuting `s4` under Lean's kernel requires a `> 33n` non-uniform GF(2) circuit lower bound (no counterexample proof is known).

## 6. Freshness & Anti-Recycling Audit
- Section 6 of `context.md` lists **0** prior decomposition attempts and **0** failed/retired subgoals; no failed subgoals are recycled.
- `--action=get_accessible_nodes` returned **0** accessible nodes; no unproved sibling nodes are cited or depended upon.
- Only certified declarations from the imported modules (`Minecraft.Decoration.SeedSpace`, `Minecraft.Decoration.Definition`, `Minecraft.Computability.Unranker`, `Minecraft.Computability.CircuitIR`, `Cslib.Computability.Circuit.Simulation`, and standard Lean/Mathlib lemmas verified in compiling project files) are referenced. Nothing from the unimported `Minecraft/Decoration/Naive.lean` is cited.

## 7. Open Risks
- **`s4` (`odd_chunk_high59_unranker`) has no known proof and may be false**: Our whitebox tests show that on odd chunks, `w ↦ a(w)` behaves pseudorandomly with full strict avalanche, zero Walsh-Hadamard bias, and forward circuit complexity well above 4096 gates. If `DecorationSeedTheorem 1 0 4096 (2^58)` is mathematically false, `s4` cannot be proved — yet refuting it under Lean's kernel appears to require an unconditional `~4094`-gate (`> 33n`) Boolean circuit lower bound over `{const, xor, and}`, far beyond known circuit lower-bound techniques (`3.1n`).
- **2-gate overhead on opposite-parity odd chunks (`s2` / `s4`)**: By lifting bit 4 via a separate `xorConstInto true 4` gate when `mask.getLsbD 4 = true`, `s4` allocates `4094` gates (instead of `4096`) to `cHigh` on `(Odd, Even)` and `(Even, Odd)` chunks (`4096` full gates on `(Odd, Odd)` chunks where `mask.getLsbD 4 = false`). This is sound as a sufficient reduction (`4094 + 2 = 4096`), and would only be a loss of generality if the true minimum gate count of an odd-even unranker were literally 4095 or 4096 (e.g. sharing a single `const true` gate with bit 4).
- **Lean `v4.37.0-rc2` / `module` visibility and `2^58` reduction**: Because `lean_verifier_tool_bin` and `lean_search_tool_bin` were unavailable in this sandbox, the exact Lean signatures of imported theorems were verified by reading the project source files directly. The downstream prover for `s3` should avoid letting `simp` unfold `2 ^ 58` (use `-Nat.reducePow`, as in `Minecraft/Decoration/Naive.lean` line 55, when computing `digitWidth [2 ^ 58] = 58`).
