# Blueprint: mixed_parity_high59_unranker
Revision: 1

## 1. Statement
For every pair of 64-bit chunk coordinates `chunkX, chunkZ : u64` of opposite parity (`(chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true`), prove `High59Unranker chunkX chunkZ 4094`: there exist a mixed-radix list `rs : List Nat` with `0 < rs.prod ≤ 2^58` and a `LUTCircuit (64 + digitWidth rs) 59` `cHigh` of `affineLUTCost ≤ 4094` such that for every world seed `world : u64`, there exists a guess `g : Fin rs.prod` with
$$\mathrm{bvOfFn}\big(c_{\mathrm{High}}.\mathrm{eval}\ \mathrm{affineLUTInterp}\ (\mathrm{inputWires}\ rs\ (\mathrm{decorationSeed}\ \mathrm{world}\ \mathrm{chunkX}\ \mathrm{chunkZ})\ g)\big) = \mathrm{world}.\mathrm{extractLsb'}\ 5\ 59.$$

**Decomposition.** `decorationSeed` composes two SplitMix64 `mix64` rounds, four truncated `next64` outputs through signed `nextLongJ`, the linear combination `16 * chunkX * a + 16 * chunkZ * b`, and `^^^ world`, while exposing only 64 mixed bits under a `4094`-gate budget. The plan is a **4-lemma decomposition** combining **Strategy C (Algebraic Normalization)** and **Strategy A (Fixed-Pivot Low-Weight Per-Coset 1-Bit Selector Reduction)**: `[s1]` and `[s2]` are already proved; the remaining cruxes are `[s3]` (finite combinatorial shift existence) and `[s4]` (1-bit GF(2) promise separator at budget `3,936` gates).

## 2. Strategy
Combine **Strategy C** and **Strategy A**:
1. **Strategy C (Algebraic Normalization, `[s1]`)**: Eliminate `StateM`, eliminate `signExtend 64` in `nextLongJ` via the exact identity `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (((hi32 - lo32[31]) <<< 32) ||| lo32)`, and truncate `(chunkX, chunkZ)` and `(a, b)` modulo `2^60` (since `16 * 2^60 ≡ 0 mod 2^64`). Simultaneously extract the exact mixed-parity low-5-bit coset bijection `(D w).setWidth 5 = w.setWidth 5 ^^^ 16#5`, which guarantees collisions never cross between the 32 cosets `L = w.setWidth 5` and determines `L = o[0..4] ^^^ 16#5` directly from `o = D w`.
2. **Strategy A (Low-Weight Fixed-Pivot Per-Coset 1-Bit Selector Reduction, `[s2]`–`[s4]`)**: On each of the 32 cosets `L : BitVec 5`, pair the `2^59` high vectors `x = w.extractLsb' 5 59` into `2^58` disjoint pairs `{u, u ^^^ Δ L}` using a per-coset odd shift `Δ L : BitVec 59` with fixed pivot `(Δ L).getLsbD 0 = true` and Hamming weight `≤ 4` (at most 3 set bits in positions `1..58`, giving `1 + 58 + C(58,2) + C(58,3) = 32,568` candidate shifts per coset). Because every `Δ L` has bit 0 equal to `1`, every `x` encodes canonically as a 58-bit guess `g = (if x[0] then x ^^^ Δ L else x).extractLsb' 1 58` (`rs = [2^58]`) plus the single selector bit `s = x[0] = w.getLsbD 5`. Reconstructing all 59 bits of `x` from `(o, g)` and a 1-bit selector circuit `cSel : LUTCircuit (64 + 58) 1` requires only a **62-gate** 5-level gated minterm tree (`m_r = s && [o[0..4] = r]`, 31 AND + 31 XOR) followed by a **≤ 96-gate** sparse `xorList` layer (`∑_L hiWeight(Δ L) ≤ 32 × 3 = 96`), totaling at most **158 gates** and leaving **3,936 gates** for `cSel`.

## 3. Proof

### Shared Definitions (`-- [START_DEFINITIONS]`)
All definitions below use only `BitVec`, `Fin`, `List`, and `LUTCircuit` primitives:

- `mixedParityXoroOut (st : u64 × u64) : u64 := rotl (st.1 + st.2) 17 + st.1`
- `mixedParityXoroStep (st : u64 × u64) : u64 × u64 := let h := st.2 ^^^ st.1; (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)`
- `mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 := let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32; (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64`
- `mixedParityNormMultipliers (w : u64) : u64 × u64`:
  ```
  let s0 := xSetSeed w
  let r1 := mixedParityXoroOut s0; let s1 := mixedParityXoroStep s0
  let r2 := mixedParityXoroOut s1; let s2 := mixedParityXoroStep s1
  let r3 := mixedParityXoroOut s2; let s3 := mixedParityXoroStep s2
  let r4 := mixedParityXoroOut s3
  let a := mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1
  let b := mixedParityNextLongJNorm (r3.extractLsb' 32 32) (r4.extractLsb' 32 32) ||| 1
  (a, b)
  ```
- `mixedParityNormSeed (w : u64) (cX cZ : BitVec 60) : u64`:
  ```
  let (a, b) := mixedParityNormMultipliers w
  ((16 : u64) * cX.setWidth 64 * (a.setWidth 60).setWidth 64 +
    (16 : u64) * cZ.setWidth 64 * (b.setWidth 60).setWidth 64) ^^^ w
  ```
- `mixedParityShiftHiWeight (δ : BitVec 59) : Nat := ((List.finRange 58).filter fun j => δ.getLsbD (j.val + 1)).length`
  (exact count of nonzero non-pivot bits of `δ` in positions `1..58`; `mixedParityShiftHiWeight δ ≤ 3` means Hamming weight `≤ 4` when `δ.getLsbD 0 = true`).
- `mixedParityPairGuess (Δ : BitVec 5 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod`:
  ```
  let x : BitVec 59 := w.extractLsb' 5 59
  let u : BitVec 59 := if w.getLsbD 5 then x ^^^ Δ (w.setWidth 5) else x
  ⟨(u.extractLsb' 1 58).toNat, by simp [(u.extractLsb' 1 58).isLt]⟩
  ```

---

1. [s1] [LEMMA] mixed_parity_algebraic_normal_form : for all `chunkX chunkZ : u64` with `hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true`, letting `cX := chunkX.setWidth 60` and `cZ := chunkZ.setWidth 60`:
   (a) `∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ`,
   (b) `∀ w : u64, (mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`, and
   (c) `(cX.getLsbD 0 ^^ cZ.getLsbD 0) = true`.

   **Status**: **100% PROVABLE NOW** (pure elementary `BitVec` / modular arithmetic).

   **Full Bedrock Proof**:
   - **Part (c)**: For any `v : u64`, `(v.setWidth 60).getLsbD 0 = v.getLsbD 0` by `BitVec.getLsbD_setWidth` (since `0 < 60`). Substituting into `hparity` yields `(cX.getLsbD 0 ^^ cZ.getLsbD 0) = true`.
   - **Part (a), Step 1 (`StateM` unfolding & `extractLsb'` match)**: Unfolding `decorationSeed`, `nextLongJ`, `next64`, and `StateM.run'` directly evaluates the 4 consecutive `next64` steps `s0 → (r1, s1) → (r2, s2) → (r3, s3) → (r4, _)`, where `r_k = mixedParityXoroOut s_{k-1}` and `s_k = mixedParityXoroStep s_{k-1}`. For any `x : u64`, `((x >>> 32).truncate 32) = x.extractLsb' 32 32` by `BitVec.eq_of_getLsbD_eq`, since for every `i < 32`, `((x >>> 32).truncate 32).getLsbD i = (x >>> 32).getLsbD i = x.getLsbD (32 + i) = (x.extractLsb' 32 32).getLsbD i`.
   - **Part (a), Step 2 (Exact `nextLongJ` sign-extension normalization)**: We prove for all `hi32 lo32 : BitVec 32`:
     `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = mixedParityNextLongJNorm hi32 lo32`.
     Compare `.toNat` (using `BitVec.eq_of_toNat_eq`). Note first that `(hi32.signExtend 64 <<< 32).toNat = (hi32.toNat * 2^32) % 2^64 = hi32.toNat * 2^32`, because `hi32.signExtend 64` agrees with `hi32` on bits `0..31` and shifting left by 32 discards bits `32..63`, while `hi32.toNat < 2^32` ensures `hi32.toNat * 2^32 < 2^64`. Split on `lo32.getLsbD 31`:
     - **Case `lo32.getLsbD 31 = false`** (`lo32.toNat < 2^31`): `(lo32.signExtend 64).toNat = lo32.toNat`. Thus the LHS `.toNat` is `(hi32.toNat * 2^32 + lo32.toNat) % 2^64 = hi32.toNat * 2^32 + lo32.toNat`. On the RHS, `hiAdj = hi32`, and `(hi32.setWidth 64 <<< 32)` has bits `0..31` equal to `0` while `lo32.setWidth 64` has bits `32..63` equal to `0`, so bitwise `|||` equals addition: `hi32.toNat * 2^32 + lo32.toNat`.
     - **Case `lo32.getLsbD 31 = true`** (`2^31 ≤ lo32.toNat < 2^32`): `lo32.signExtend 64` sets bits `32..63` to `1`, so `(lo32.signExtend 64).toNat = (2^32 - 1) * 2^32 + lo32.toNat = 2^64 - 2^32 + lo32.toNat`.
       - Subcase `hi32.toNat ≥ 1`: LHS `.toNat` is `(hi32.toNat * 2^32 + 2^64 - 2^32 + lo32.toNat) % 2^64 = (hi32.toNat - 1) * 2^32 + lo32.toNat`. On the RHS, `hiAdj = hi32 - 1#32` has `.toNat = hi32.toNat - 1`, giving `(hi32.toNat - 1) * 2^32 + lo32.toNat`.
       - Subcase `hi32.toNat = 0`: LHS `.toNat` is `(2^64 - 2^32 + lo32.toNat) % 2^64 = (2^32 - 1) * 2^32 + lo32.toNat`. On the RHS, `hiAdj = 0#32 - 1#32` has `.toNat = 2^32 - 1`, giving `(2^32 - 1) * 2^32 + lo32.toNat`.
     Applying this to `(r1, r2)` and `(r3, r4)` shows the multipliers `(a, b)` inside `decorationSeed` equal `mixedParityNormMultipliers w`. (Note: as an immediate syntactic bonus of this normal form, `a[1] = r2[33]` and `b[1] = r4[33]` hold directly because bits `0..31` of `mixedParityNextLongJNorm` are `lo32` unmodified.)
   - **Part (a), Step 3 (60-bit truncation of `16 * x * y`)**: For any `x y : u64`, prove `(16 : u64) * x * y = (16 : u64) * (x.setWidth 60).setWidth 64 * (y.setWidth 60).setWidth 64` via `BitVec.eq_of_toNat_eq`. Indeed, `((x.setWidth 60).setWidth 64).toNat = x.toNat % 2^60`, and writing `x.toNat = x.toNat % 2^60 + 2^60 * qx` and `y.toNat = y.toNat % 2^60 + 2^60 * qy`, since `16 * 2^60 = 2^64`, expanding `16 * x.toNat * y.toNat` gives `16 * (x.toNat % 2^60) * (y.toNat % 2^60) + 2^64 * (...) ≡ 16 * (x.toNat % 2^60) * (y.toNat % 2^60) (mod 2^64)`. Applying this to `(chunkX, a)` and `(chunkZ, b)` completes part (a).
   - **Part (b) (Mixed-parity low-5-bit coset bijection)**: By part (a), it suffices to show `(decorationSeed w chunkX chunkZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`. Apply `decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`, giving `(decorationSeed w chunkX chunkZ ^^^ mask).setWidth 5 = w.setWidth 5` where `mask := (16 : u64) * chunkX + (16 : u64) * chunkZ`. By `BitVec.setWidth_xor`, `(decorationSeed w chunkX chunkZ).setWidth 5 ^^^ mask.setWidth 5 = w.setWidth 5`. Computing `mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32` (since `32 ∣ 2^64`), the hypothesis `hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true` forces `chunkX.toNat % 2 + chunkZ.toNat % 2 = 1`, hence `mask.toNat % 32 = 16`, so `mask.setWidth 5 = 16#5`. XORing both sides with `16#5` (`BitVec.xor_assoc`, `BitVec.xor_self`, `BitVec.xor_zero`) yields `(decorationSeed w chunkX chunkZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`.
   - *(Companion algebraic notes available to downstream provers attacking `[s3]`–`[s4]`: (i) bit-5 identity `D(w)[5] = w[5] ^^ mask[5] ^^ (if cX[0] then a[1] else b[1])` with `a[1] = r2[33]`, `b[1] = r4[33]`, since `(16*cX*a + 16*cZ*b) - mask = 32*(cX*(a/2) + cZ*(b/2))`; (ii) simultaneous negation symmetry `D(w, -cX, -cZ) = D(w, cX, cZ) ^^^ 0xFFFFFFFFFFFFFFE0`, since `M ≡ 16 mod 32` implies `-M = M ^^^ 0xFFFFFFFFFFFFFFE0`.)*

2. [s2] [LEMMA] mixed_parity_high59_of_low_weight_shift_selector : for any map `D : u64 → u64`, per-coset shift family `Δ : BitVec 5 → BitVec 59`, and single-output selector circuit `cSel : LUTCircuit (64 + digitWidth [2 ^ 58]) 1` satisfying:
   - `hcoset : ∀ w : u64, (D w).setWidth 5 = w.setWidth 5 ^^^ 16#5`,
   - `hodd : ∀ L : BitVec 5, (Δ L).getLsbD 0 = true`,
   - `hwt : ∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3`,
   - `hcost : cSel.program.cost affineLUTCost ≤ 3936`, and
   - `hsep : ∀ w : u64, cSel.eval affineLUTInterp (inputWires [2 ^ 58] (D w) (mixedParityPairGuess Δ w)) 0 = w.getLsbD 5`,
   there exist `rs : List Nat` and `cHigh : LUTCircuit (64 + digitWidth rs) 59` with `0 < rs.prod`, `rs.prod ≤ 2 ^ 58`, `cHigh.program.cost affineLUTCost ≤ 4094`, and
   `∀ world : u64, ∃ g : Fin rs.prod, bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (D world) g)) = world.extractLsb' 5 59`.

   **Status**: **100% PROVABLE NOW** (pure `LUTCircuit` combinator construction and bitwise verification; completely independent of `mix64`/`Xoroshiro128++`).

   **Full Bedrock Proof**:
   Take `rs := [2 ^ 58]`. Immediately `0 < [2 ^ 58].prod`, `[2 ^ 58].prod ≤ 2 ^ 58`, and `hwidth : digitWidth [2 ^ 58] = 58` (via `simp [digitWidth, Nat.clog_pow, -Nat.reducePow]`). Let `N := 64 + digitWidth [2 ^ 58]` (`= 122`). Construct `cHigh : LUTCircuit N 59` as the composition of four explicit stages, using only exported primitives from `Minecraft/Computability/Unranker.lean` (`Circuit.wiring`, `Circuit.comp`, `Circuit.append`, `pairWires`, `xorInto`, `xorList`, `eval_xorList`, `parity`, `parity.map`):

   - **Stage 1 (`cStage1 : LUTCircuit N 64`, cost = `cSel.program.cost affineLUTCost ≤ 3936`)**:
     Wire `o[0..4]` (5 wires, `Fin.castAdd _ ⟨i.val, by omega⟩`, cost 0), append `cSel` (1 wire, cost `≤ 3936`), and append `g[0..57]` (58 wires, `Fin.natAdd 64 ⟨j.val, by rw [hwidth]; omega⟩`, cost 0).
     On `inputWires [2 ^ 58] o g`, `cStage1` outputs the 64-wire vector:
     - wires `0..4`: `o.getLsbD i` (`i < 5`),
     - wire `5`: `s := cSel.eval affineLUTInterp (inputWires [2 ^ 58] o g) 0`,
     - wires `6..63`: `g.val.testBit j` (`j < 58`, via `inputWires_natAdd` and `digitBits_singleton`).

   - **Stage 2 (`cTree : LUTCircuit 64 91`, exact cost = `62` gates)**:
     First define the 2-gate branch splitter `splitWire : LUTCircuit 2 2` on inputs `(s, b)`:
     - Gate 0: `and(input 0, input 1)` = `s && b` (cost 1),
     - Gate 1: `xor(input 0, gate 0)` = `s ^^ (s && b) = s && !b` (cost 1),
     - Output `0` := `gate 1` (`s && !b`), Output `1` := `gate 0` (`s && b`).
     Total cost of `splitWire` = `2`.
     Next, for any `k : Nat`, define `splitPairs (k : Nat) : LUTCircuit (1 + k) (2 * k)` (inputs `(b, w[0..k-1])`) by structural recursion on `k`: `k = 0` is `Circuit.wiring _ Fin.elim0` (cost 0); `k + 1` appends `splitPairs k` (on `b, w[0..k-1]`) with `splitWire` (on `w[k], b`), giving cost `2 * k` and outputs `2*j ↦ w[j] && !b`, `2*j + 1 ↦ w[j] && b`. Follow `splitPairs k` with a 0-gate de-interleaving wiring `deinterleave k : LUTCircuit (2 * k) (2 * k)` mapping `r < k ↦ 2 * r` and `k ≤ r < 2 * k ↦ 2 * (r - k) + 1`, yielding `splitLayer k : LUTCircuit (1 + k) (2 * k)` of exact cost `2 * k`, whose output `r : Fin (2 * k)` equals `w[r] && !b` if `r < k` and `w[r - k] && b` if `k ≤ r`.
     Now define `gatedMintermTree : (d : Nat) → LUTCircuit (d + 1) (2 ^ d)` on inputs `(b[0..d-1], s)`:
     - `d = 0`: `Circuit.wiring _ id : LUTCircuit 1 1` (cost `0 = 2 * (2^0 - 1)`).
     - `d + 1`: wire `b[d]` alongside `(gatedMintermTree d)` applied to `(b[0..d-1], s)` (producing `1 + 2^d` wires at cost `2 * (2^d - 1)`), compose with `splitLayer (2^d)` (cost `2 * 2^d`), and cast output width `2 * 2^d = 2^(d+1)` via 0-gate wiring.
     By induction on `d`:
     1. **Cost**: `(gatedMintermTree d).program.cost affineLUTCost = 2 * (2 ^ d - 1)`. At `d = 5`, this is `2 * 31 = 62` gates exactly.
     2. **Evaluation**: For every `x : Fin (d + 1) → Bool` and `r : Fin (2 ^ d)`,
        `(gatedMintermTree d).eval affineLUTInterp x r = (x (Fin.last d) && decide (∀ i : Fin d, x i.castSucc = r.val.testBit i.val))`.
        *(Inductive step `d → d + 1`: for `r < 2^d`, `r.val.testBit d = false` and `splitLayer` multiplies `m_d[r]` by `!x d`; for `2^d ≤ r < 2^(d+1)`, `r.val.testBit d = true`, `(r - 2^d).testBit i = r.testBit i` for all `i < d`, and `splitLayer` multiplies `m_d[r - 2^d]` by `x d`.)*
     Define `cTree : LUTCircuit 64 91` as the append of:
     - pass-through wiring of `(s, g[0..57])` (`59` wires, selecting wires `5..63`, cost 0), and
     - `(gatedMintermTree 5).comp (wiring selecting wires 0..5)` (`32` wires, cost `62`).
     On the output of `cStage1`, `cTree` outputs `91 = 1 + 58 + 32` wires:
     - wire `0`: `s`,
     - wire `j.val + 1` (`j : Fin 58`): `g.val.testBit j.val`,
     - wire `59 + r.val` (`r : Fin 32`): `m[r] := s && decide (o.setWidth 5 = BitVec.ofNat 5 r.val)`.

   - **Stage 3 (`cSparseXor : LUTCircuit 91 91`, exact cost = `∑_{r : Fin 32} mixedParityShiftHiWeight (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)) ≤ 96` gates)**:
     For each `j : Fin 58`, define the list of active minterm wire indices for output bit `j + 1`:
     `activeMintermWires Δ j : List (Fin 91) := ((List.finRange 32).filter fun r => (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j.val + 1)).map fun r => ⟨59 + r.val, by omega⟩`.
     Define `cSparseXor : LUTCircuit 91 91` by folding over `j ∈ List.finRange 58`:
     `cSparseXor := (List.finRange 58).foldr (fun j acc => (xorList (activeMintermWires Δ j) ⟨j.val + 1, by omega⟩).comp acc) (Circuit.wiring _ id)`.
     1. **Exact cost**: For any `ts : List (Fin 91)` and `k : Fin 91`, `(xorList ts k).program.cost affineLUTCost = ts.length` (by induction on `ts`, since `(xorInto i k).program.cost affineLUTCost = 1` by `simp [xorInto, updateWire, affineLUTCost]`). Hence by `Circuit.cost_comp` and `Circuit.cost_wiring`:
        `cSparseXor.program.cost affineLUTCost = ((List.finRange 58).map fun j => (activeMintermWires Δ j).length).sum`.
        By finite double counting over `List.finRange 58 × List.finRange 32` (swapping the two sums of indicator `Bool`s), this equals:
        `((List.finRange 32).map fun r => mixedParityShiftHiWeight (Δ (BitVec.ofNat 5 r.val ^^^ 16#5))).sum`.
        By `hwt`, each of the 32 summands is `≤ 3`, so `cSparseXor.program.cost affineLUTCost ≤ 32 * 3 = 96`.
     2. **Exact evaluation**: Every wire in `activeMintermWires Δ j` has index `≥ 59`, whereas the destination wire `⟨j.val + 1, _⟩` lies in `1..58` (strictly `< 59`, distinct from wire `0` and from all other `j' ≠ j`). Therefore:
        - `⟨j.val + 1, _⟩ ∉ activeMintermWires Δ j`, satisfying `eval_xorList`;
        - No step modifies wire `0` (`s`) or any minterm wire `59..90`;
        - After folding over all `j : Fin 58` (a `Nodup` list), wire `0` remains `s`, and each wire `j.val + 1` becomes `g.val.testBit j.val ^^ parity state (activeMintermWires Δ j)`.
        By `parity.map` (`Minecraft/Computability/Unranker.lean`), writing `r0 : Fin 32 := ⟨(o.setWidth 5).toNat, (o.setWidth 5).isLt⟩`, since `state ⟨59 + r.val, _⟩ = (if r = r0 then s else false)` and `(List.finRange 32).filter P` is `Nodup` with `r0 ∈ (List.finRange 32).filter P ↔ P r0 = true`, a 5-line induction on `Nodup` lists yields:
        `parity state (activeMintermWires Δ j) = (s && (Δ (BitVec.ofNat 5 r0.val ^^^ 16#5)).getLsbD (j.val + 1))`.
        Since `BitVec.ofNat 5 r0.val = o.setWidth 5`, when `o = D world`, `hcoset world` gives `o.setWidth 5 ^^^ 16#5 = (world.setWidth 5 ^^^ 16#5) ^^^ 16#5 = world.setWidth 5 =: L`. Thus wire `j.val + 1` evaluates to `g.val.testBit j.val ^^ (s && (Δ L).getLsbD (j.val + 1))`.

   - **Stage 4 (`cProj : LUTCircuit 91 59`, cost = `0` gates)**:
     `cProj := Circuit.wiring _ (fun i : Fin 59 => ⟨i.val, by omega⟩)` outputs wires `0..58`.

   - **Assembly, Total Cost, and Bitwise Surjectivity**:
     Set `cHigh := cProj.comp (cSparseXor.comp (cTree.comp cStage1))`.
     By `Circuit.cost_comp`:
     `cHigh.program.cost affineLUTCost = cSel.program.cost affineLUTCost + 62 + cSparseXor.program.cost affineLUTCost ≤ 3936 + 62 + 96 = 4094`.
     Given any `world : u64`, choose `g := mixedParityPairGuess Δ world : Fin [2 ^ 58].prod`. Let `L := world.setWidth 5`, `x := world.extractLsb' 5 59`, and `u := if world.getLsbD 5 then x ^^^ Δ L else x`. By `hsep world`, `s = world.getLsbD 5`. We verify `bvOfFn (cHigh.eval affineLUTInterp (inputWires [2 ^ 58] (D world) g)) = x` via `BitVec.eq_of_getLsbD_eq` for all `i < 59`:
     - **Case `i = 0`**: Output bit `0` is `s = world.getLsbD 5 = (world.extractLsb' 5 59).getLsbD 0` (`BitVec.getLsbD_extractLsb'`).
     - **Case `i = j + 1` (`j < 58`)**: Output bit `j + 1` is `g.val.testBit j ^^ (s && (Δ L).getLsbD (j + 1))`. By definition of `mixedParityPairGuess`, `g.val = (u.extractLsb' 1 58).toNat`, so `g.val.testBit j = (u.extractLsb' 1 58).getLsbD j = u.getLsbD (1 + j)`. Split on `hw5 : world.getLsbD 5`:
       - `false`: `u = x`, `s = false`, so `x.getLsbD (1 + j) ^^ false = x.getLsbD (j + 1)`.
       - `true`: `u = x ^^^ Δ L`, `s = true`, so `(x.getLsbD (1 + j) ^^ (Δ L).getLsbD (1 + j)) ^^ (Δ L).getLsbD (j + 1) = x.getLsbD (j + 1)`.
     *(Note: `hodd` is not even needed inside Stage 3–4's bitwise cancellation, only to ensure `u.getLsbD 0 = false` so the pair bijection `{u, u ^^^ Δ L}` is lossless and `hsep` is consistent!)* Q.E.D.

3. [s3] [LEMMA] mixed_parity_exists_low_weight_odd_shift : for every `cX cZ : BitVec 60` with `hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true`, there exists a per-coset shift family `Δ : BitVec 5 → BitVec 59` such that:
   - `∀ L : BitVec 5, (Δ L).getLsbD 0 = true`,
   - `∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3`, and
   - `∀ w : u64, mixedParityNormSeed w cX cZ ≠ mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ`.

   **Status**: **OPEN COMBINATORIAL CRUX** (pure finite collision-avoidance on `mixedParityNormSeed`; zero circuits).

   **Proof Sketch & Mathematical Mechanism**:
   Because the coset bijection (`[s1]`) keeps `w` and `w ^^^ ((Δ L).setWidth 64 <<< 5)` in the same 5-bit coset `W_L = {w : w.setWidth 5 = L}`, the 32 cosets `L : BitVec 5` completely decouple: it suffices to choose `Δ L` independently for each `L : BitVec 5`. Fix `L : BitVec 5`, and let
   $$S_{\le 4} := \{\delta \in \mathrm{BitVec}\ 59 \mid \delta.\mathrm{getLsbD}\ 0 = \mathrm{true} \land \mathrm{mixedParityShiftHiWeight}\ \delta \le 3\}.$$
   Its cardinality is $|S_{\le 4}| = 1 + 58 + \binom{58}{2} + \binom{58}{3} = 32{,}568$. For each $\delta \in S_{\le 4}$, let
   $$c(L, \delta) := \big|\{x \in \mathrm{BitVec}\ 59 \mid x.\mathrm{getLsbD}\ 0 = \mathrm{false} \land \mathrm{mixedParityNormSeed}\ (\mathrm{mkWorld}\ L\ x)\ cX\ cZ = \mathrm{mixedParityNormSeed}\ (\mathrm{mkWorld}\ L\ (x \oplus \delta))\ cX\ cZ\}\big|,$$
   and define the total restricted cross-parity collision count $C_{2,\le 4}(L) := \sum_{\delta \in S_{\le 4}} c(L, \delta)$.
   - **Pigeonhole Reduction (elementary, provable inside `[s3]`)**: If $C_{2,\le 4}(L) < 32{,}568 = |S_{\le 4}|$, then by the pigeonhole/averaging principle there exists $\delta_L \in S_{\le 4}$ with $c(L, \delta_L) = 0$. For any $w \in W_L$ with high part $x$, since $\delta_L[0] = \mathrm{true}$, exactly one of $x$ and $x \oplus \delta_L$ has bit 0 equal to `false`, so $c(L, \delta_L) = 0$ implies $\mathrm{mixedParityNormSeed}\ w\ cX\ cZ \neq \mathrm{mixedParityNormSeed}\ (w \oplus (\delta_L \ll 5))\ cX\ cZ$ for all $w \in W_L$.
   - **Why `[s3]` is almost certainly true (and where the whitebox difficulty lives)**: For a random map $W_L \to O_L$ of size $2^{59}$, each $\delta \in S_{\le 4}$ has $2^{58}$ unordered pairs colliding independently with probability $2^{-59}$, so $\mathbb{E}[c(L, \delta)] = 1/2$, $\mathbb{E}[C_{2,\le 4}(L)] = 16{,}284 = \frac{1}{2}|S_{\le 4}|$ (a full factor-of-2 slack, $\approx 127.6\sigma$ below `32,568`), and $\approx 32{,}568 \cdot e^{-1/2} \approx 19{,}753$ valid shifts exist per coset (failure probability $< 10^{-13191}$ per chunk and $< 10^{-13155}$ union-bounded over all $2^{119}$ distinct mixed-parity `(cX, cZ)`). However, per the black-box barrier established in `findings.md` (an arbitrary bijection replacing `mix64` can collapse an entire coset `W_L` to a single output), proving either $C_{2,\le 4}(L) < 32{,}568$ or directly constructing a collision-free $\delta_L \in S_{\le 4}$ MUST exploit the concrete whitebox algebraic structure of `mix64` + `Xoroshiro128++` + `^^^ w`.

4. [s4] [LEMMA] [CRUX] mixed_parity_low_weight_coset_selector : for every `cX cZ : BitVec 60` with `hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true` and every per-coset shift family `Δ : BitVec 5 → BitVec 59` satisfying:
   - `hodd : ∀ L : BitVec 5, (Δ L).getLsbD 0 = true`,
   - `hwt : ∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3`, and
   - `hcf : ∀ w : u64, mixedParityNormSeed w cX cZ ≠ mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ`,
   there exists a single-output selector circuit `cSel : LUTCircuit (64 + digitWidth [2 ^ 58]) 1` such that:
   - `cSel.program.cost affineLUTCost ≤ 3936`, and
   - `∀ w : u64, cSel.eval affineLUTInterp (inputWires [2 ^ 58] (mixedParityNormSeed w cX cZ) (mixedParityPairGuess Δ w)) 0 = w.getLsbD 5`.

   **Status**: **OPEN 1-BIT CIRCUIT-SYNTHESIS CRUX** (single-output GF(2) promise separator at budget `3,936` gates).

   **Well-Posedness (Set-Theoretic Consistency Proof)**:
   We prove rigorously that the specification of `cSel` is consistent (never demands both `false` and `true` on the same 122-bit input wire vector). Suppose `w₁, w₂ : u64` satisfy `mixedParityNormSeed w₁ cX cZ = mixedParityNormSeed w₂ cX cZ` and `mixedParityPairGuess Δ w₁ = mixedParityPairGuess Δ w₂`:
   - By `[s1](b)` (applied to `(cX.setWidth 64, cZ.setWidth 64)`), `w₁.setWidth 5 ^^^ 16#5 = w₂.setWidth 5 ^^^ 16#5`, so `w₁.setWidth 5 = w₂.setWidth 5 =: L`.
   - Let `xᵢ := wᵢ.extractLsb' 5 59` and `uᵢ := if wᵢ.getLsbD 5 then xᵢ ^^^ Δ L else xᵢ`. By `hodd L`, `u₁.getLsbD 0 = false = u₂.getLsbD 0` (since `false` stays `false`, and `true ^^ true = false`). Since `mixedParityPairGuess Δ w₁ = mixedParityPairGuess Δ w₂`, `u₁.extractLsb' 1 58 = u₂.extractLsb' 1 58`. Together with bit 0 equality, `u₁ = u₂`.
   - If `w₁.getLsbD 5 ≠ w₂.getLsbD 5`, WLOG `w₁.getLsbD 5 = false` and `w₂.getLsbD 5 = true`. Then `x₁ = u₁ = u₂ = x₂ ^^^ Δ L`, so `x₂ = x₁ ^^^ Δ L`, hence `w₂ = w₁ ^^^ ((Δ L).setWidth 64 <<< 5)`. Then `mixedParityNormSeed w₁ cX cZ = mixedParityNormSeed w₂ cX cZ` directly contradicts `hcf w₁`.
   - Therefore `w₁.getLsbD 5 = w₂.getLsbD 5`.

   **Proof Sketch, Known Constructive Upper Bound & Open Barrier**:
   - **Constructive truth at higher gate budget (`~30,000` gates)**: Define the `Δ`-independent canonical bit-5-zero candidate `w₀(o, g) : u64` with low 5 bits `o[0..4] ^^^ 16#5`, bit 5 = `false`, and bits `6..63` = `g`. For any `w : u64` with `o = mixedParityNormSeed w cX cZ` and `g = mixedParityPairGuess Δ w`: if `w[5] = false` then `w₀(o, g) = w` so `mixedParityNormSeed (w₀(o, g)) cX cZ = o`; if `w[5] = true` then `w₀(o, g) = w ^^^ ((Δ L).setWidth 64 <<< 5)` so by `hcf w`, `mixedParityNormSeed (w₀(o, g)) cX cZ ≠ o`. Thus the single-output predicate `decide (mixedParityNormSeed (w₀(o, g)) cX cZ ≠ o)` solves `[s4]` for **every** valid `Δ` simultaneously (constructible in `~12,600–30,000` GF(2) gates via forward evaluation).
   - **Where the open difficulty lives**: Compressing this 1-bit separator from `~12,600–30,000` gates down to `≤ 3,936` gates (`96.14%` of `4094`). Because the promise set `{(D(w), mixedParityPairGuess Δ w) | w : u64}` has density only `2^-58` inside `{0,1}^122`, and `hwt` guarantees that the competing world seeds `w₀` and `w₁ = w₀ ^^^ ((Δ L).setWidth 64 <<< 5)` differ in at most **4** bit positions (bit 5 plus at most 3 other bits), a valid proof of `[s4]` need NOT decide general 64-bit equality `D(w₀) == o` on off-promise inputs — it only needs a `≤ 3,936`-gate GF(2) digest/invariant distinguishing `D(w₀)` from `D(w₁)` on weight-`≤ 4` differentials. As documented in `findings.md`, all tested forward/partial/MITM evaluations of `mix64` (`> 5,440`g per `mix64`), linear/WHT/quadratic/ANF/mod-3/`L30⁻¹` invariants, and black-box arguments fail; settling `[s4]` requires either a novel `> 3×` whitebox circuit/algebraic compression or a `> 32.2n` (`> 3,936` gates on `122` inputs) non-uniform GF(2) circuit lower bound.

5. [s5] [ELEM] Combine `[s1]`, `[s3]`, `[s4]`, and `[s2]` to discharge `High59Unranker chunkX chunkZ 4094`.

   **Full Bedrock Proof**:
   1. Let `cX := chunkX.setWidth 60`, `cZ := chunkZ.setWidth 60`.
   2. Obtain `⟨hnorm, hcoset, hparity60⟩ := mixed_parity_algebraic_normal_form chunkX chunkZ hparity` (`[s1]`).
   3. Obtain `⟨Δ, hodd, hwt, hcf⟩ := mixed_parity_exists_low_weight_odd_shift cX cZ hparity60` (`[s3]`).
   4. Obtain `⟨cSel, hcost, hsep⟩ := mixed_parity_low_weight_coset_selector cX cZ hparity60 Δ hodd hwt hcf` (`[s4]`).
   5. Apply `mixed_parity_high59_of_low_weight_shift_selector (fun w => mixedParityNormSeed w cX cZ) Δ cSel hcoset hodd hwt hcost hsep` (`[s2]`) to obtain `⟨rs, cHigh, hpos, hle, hcostHigh, hsurj⟩`.
   6. Return `⟨rs, cHigh, hpos, hle, hcostHigh, fun world => by simpa only [hnorm world] using hsurj world⟩`, which is definitionally `High59Unranker chunkX chunkZ 4094`.

---

## 4. Supporting Evidence & Positive Test Cases
Computations below use exact `Minecraft/Reference.lean` semantics (`scratch/verify_strategy_ac.py`, `scratch/verify_low_weight_shifts.py`, `scratch/verify_c2_and_falsification.py`).

### 4.1 Strategy C Algebraic Normalization Verification (`[s1]`)
- **`mixedParityNextLongJNorm` edge-case matrix**: Verified exact equality `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = mixedParityNextLongJNorm hi32 lo32` across all `8 × 8 = 64` combinations of `hi32, lo32 ∈ {0, 1, 2, 2^31 - 1, 2^31, 2^31 + 1, 2^32 - 2, 2^32 - 1}` (including underflow `hi32 = 0, lo32 = 2^31` giving `0xFFFFFFFF80000000`).
- **`mixedParityNormSeed`, coset bijection, bit-5 formula, and negation symmetry**: Verified `100%` exact match across `16` mixed-parity chunk pairs (including boundary values `(1,0)`, `(0,1)`, `(1,2)`, `(3,2)`, `(1, 2^60)`, `(2^60+1, 0)`, `(2^63+1, 2^63)`, `(2^64-1, 0)`, `(0, 2^64-1)`, `(2^64-1, 2^64-2)`) × `115` worlds each (`15` boundary worlds `0, 1, 15, 16, 31, 32, 33, 63, 64, 2^63-1, 2^63, 2^64-33, 2^64-32, 2^64-1` + `100` random 64-bit worlds = `1,840` tests, zero mismatches).

### 4.2 Shift-Family Comparison, Exact Gate Overheads & Union-Bound Survival at $m = 59$
For each odd shift $\delta$ in a coset $W_L$ of size $2^{59}$, the random-map survival probability is $e^{-1/2} \approx 0.60653$ (failure probability $q = 1 - e^{-1/2} \approx 0.39347$). There are $2^{119}$ distinct mixed-parity chunk maps `(cX, cZ) : BitVec 60 × BitVec 60` (and $2^{127}$ total pairs `(chunkX, chunkZ) : u64 × u64`).

| Shift Family | Candidates / Coset ($m=59$) | Exact Lifting Overhead (gates) | Remaining `cSel` Budget (of `4094`) | $\log_{10} P(\text{fail on 1 chunk})$ | $\log_{10} P(\text{fail on any of } 2^{127} \text{ chunks})$ | Verdict |
|---|---:|---:|---:|---:|---:|---|
| General arbitrary pairing $\tau_L$ | — | $\Omega(2^{58}/58)$ | $< 0$ | — | — | **FAILS** (unimplementable circuit overhead) |
| Global shift $\Delta \neq 0$ | $2^{59}-1$ (coupled across 32 cosets) | $\text{wt}(\Delta)-1 \le 58$ | $4036$ | $\approx -2.8 \times 10^{10}$ (at $m=59$) | $\approx -2.8 \times 10^{10}$ | **DEAD at $m \le 23$**; no $C_2$ bound ($\sum C_2 \approx 16 \cdot 2^{59}$) |
| Unrestricted per-coset odd $\Delta_L$ | $2^{58}$ | $990$ (tree+comp) / $614$ (4-Russians) | $3104$ / $3480$ | $< -10^{17}$ | $< -10^{17}$ | Valid, but wastes `456–832` extra gates |
| Per-coset odd `wt ≤ 2` (`hiWt ≤ 1`) | $59$ | $62 + 32 = 94$ | $4000$ | $-22.4$ | **$+15.8$ (FALSE!)** | **FALSIFIED** (expected $\sim 10^{13}$ failing chunks!) |
| Per-coset odd `wt ≤ 3` (`hiWt ≤ 2`) | $1{,}712$ | $62 + 64 = 126$ | $3968$ | $-692.0$ | $-653.8$ | Valid, though $C_{2,\le 3}$ hits threshold at $m=6$ |
| **Per-coset odd `wt ≤ 4` (`hiWt ≤ 3`)** | **$32{,}568$** | **$62 + 96 = 158$** | **$3{,}936$ (`96.14%`)** | **$-13{,}191.4$** | **$-13{,}153.2$** | **CHOSEN** (massive slack + 158g lifting + $C_{2,\le 4}$ passes all $m$) |
| Per-coset odd `wt ≤ 5` (`hiWt ≤ 4`) | $456{,}838$ | $62 + 128 = 190$ | $3904$ | $-185{,}058.6$ | $-185{,}020.4$ | Valid, costs 32 extra gates for negligible benefit |

### 4.3 Reduced-Width Empirical Tables ($m = 6, 8, 10, 12$, All 32 Cosets)
For truncated `decorationSeed` mapping $x \in \{0,1\}^m \mapsto (D(L + 32x) \ggg 5) \bmod 2^m$ across all 32 cosets $L \in \{0..31\}$:

| Chunk `(cx, cz)` | $m$ | $\max_L C_2(L) / (2^m-1)$ | $\max_L C_{2,\mathrm{odd}}(L) / 2^{m-1}$ | `global_good` | $\max_L C_{2,\le 4}(L) / |S_{\le 4}(m)|$ | $\min_L \mathrm{good}(S_{\le 4})$ | $\min_L \mathrm{good}(\mathrm{wt}\le 2)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(1, 0)` | 6 | `47 / 63` | `25 / 32` | **0** | `22 / 26` (True) | `10 / 26` | **0 / 6 (FAIL)** |
| `(1, 0)` | 8 | `160 / 255` | `77 / 128` | **0** | `41 / 64` (True) | `32 / 64` | `2 / 8` |
| `(1, 0)` | 10 | `559 / 1023` | `287 / 512` | **0** | `83 / 130` (True) | `64 / 130` | `3 / 10` |
| `(1, 0)` | 12 | `2186 / 4095` | `1101 / 2048` | **0** | `134 / 232` (True) | `127 / 232` | `3 / 12` |
| `(0, 1)` | 6 | `40 / 63` | `21 / 32` | **0** | `17 / 26` (True) | `12 / 26` | `2 / 6` |
| `(0, 1)` | 8 | `149 / 255` | `82 / 128` | **0** | `46 / 64` (True) | `30 / 64` | `2 / 8` |
| `(0, 1)` | 10 | `555 / 1023` | `288 / 512` | **0** | `86 / 130` (True) | `67 / 130` | `4 / 10` |
| `(0, 1)` | 12 | `2137 / 4095` | `1091 / 2048` | **0** | `136 / 232` (True) | `129 / 232` | `3 / 12` |
| `(1, 2)` | 6 | `42 / 63` | `24 / 32` | **0** | `21 / 26` (True) | `11 / 26` | **0 / 6 (FAIL)** |
| `(1, 2)` | 8 | `149 / 255` | `83 / 128` | **0** | `48 / 64` (True) | `29 / 64` | `2 / 8` |
| `(1, 2)` | 10 | `554 / 1023` | `282 / 512` | **0** | `86 / 130` (True) | `62 / 130` | `2 / 10` |
| `(1, 2)` | 12 | `2158 / 4095` | `1076 / 2048` | **0** | `140 / 232` (True) | `124 / 232` | `5 / 12` |
| `(3, 2)` | 6 | — | — | **0** | `18 / 26` (True) | `11 / 26` | `2 / 6` |
| `(3, 2)` | 12 | — | — | **0** | `132 / 232` (True) | `131 / 232` | `5 / 12` |

*(Also tested `(2^60 + 1, 0)` and `(-1, 0)`: both gave bit-identical tables to `(1, 0)`, directly confirming Strategy C's 60-bit truncation and simultaneous negation symmetries.)*

### 4.4 Exact Gate-Level Verification of the 158-Gate Lifting Circuit (`[s2]`)
- **`gatedMintermTree 5`**: Exhaustively simulated on all `2 × 32 = 64` inputs `(s, o[0..4])` (`scratch/verify_c2_and_falsification.py`). Verified exact cost = `62` gates (`31` AND + `31` XOR) and exact indicator invariant `m[r] = (s && [o[0..4] = r])` on all `64 × 32 = 2,048` input-output checks.
- **Full `cHigh` (`cStage1` → `cTree` → `cSparseXor` via `xorList` → `cProj`)**:
  - Worst-case `hiWeight = 3` across all 32 cosets: simulated on `1,000` random 64-bit worlds on `(1, 0)`, achieving `1,000/1,000` exact 59-bit recovery at exact overhead `62 + 96 = 158` gates.
  - Mixed-weight `hiWeight ∈ {0, 1, 2, 3}` (total high weight `48`): simulated on `2,015` boundary + random 64-bit worlds on `(1, 2)`, achieving `2,015/2,015` exact 59-bit recovery at exact overhead `62 + 48 = 110 ≤ 158` gates.

---

## 5. Adversarial Refutation & Falsification Attempts
Every alternative formulation and every hypothesis of `[s1]`–`[s4]` was actively attacked to eliminate false subgoals before submission:

1. **[FALSIFY-ATTEMPT 1 — Single Global Shift $\Delta$]**: Tested across all 32 cosets at $m \in \{6, 8, 10, 12\}$ on `(1, 0)`, `(0, 1)`, `(1, 2)`, `(3, 2)`. Result: **`global_good = 0` in every single test**, matching the Poisson prediction $(2^m - 1)e^{-16} \ll 1$ for $m \le 23$. Moreover, even at $m = 59$, naive 2-collision counting fails completely because $\sum_{L=0}^{31} C_2(L) \approx 16 \cdot 2^{59} > 2^{59} - 1$. **Avoided** by switching to per-coset shifts $\Delta_L$, where each coset decouples with factor-of-2 slack ($\mathbb{E}[C_2(L)] = 2^{58} < 2^{59} - 1$).
2. **[FALSIFY-ATTEMPT 2 — Weight-$\le 2$ Per-Coset Shifts (`hiWeight ≤ 1`)]**: Has only `59` candidates per coset at $m = 59$. While $32 \cdot q^{59} \approx 10^{-22.4}$ looks small for one chunk, union-bounding over all $2^{119}$ distinct mixed-parity chunk maps yields $2^{119} \cdot 32 \cdot q^{59} \approx 2.6 \times 10^{13} \gg 1$ expected failing chunks (and at $m = 6$, `wt ≤ 2` already fails with `0/6` good shifts on `(1, 0)` and `(1, 2)`!). Similarly, for `wt ≤ 3` at $m = 6$ on `(1, 0)`, `max_C2_S3(L) = 16 / 16` hits the pigeonhole threshold. **Avoided** by choosing **`wt ≤ 4` (`hiWeight ≤ 3`)**, which has `32,568` candidates per coset, passes `max_C2_S4(L) < |S_<=4(m)|` at every $m \in \{6, 8, 10, 12\}$, and has union-bound failure probability $< 10^{-13155}$ over all mixed-parity chunks while costing only `158` lifting gates.
3. **[FALSIFY-ATTEMPT 3 — Naive `lutLayer` Lifting Overhead]**: Lifting an arbitrary per-coset shift $\Delta_L$ via 58 separate 5-input `lutGate`s (`cost_lutLayer_le` in `Unranker.lean`) costs up to $58 \times (2^{5+2} - 3) = 7{,}250 > 4{,}094$ gates (impossible!). Even a shared minterm tree + complement XOR on arbitrary unrestricted $\Delta_L$ costs `990` gates (`614` with Four-Russians). **Avoided** by combining the 62-gate `gatedMintermTree 5` with `hiWeight ≤ 3` sparse `xorList` wiring (`≤ 96` gates), cutting total lifting overhead to **`158` gates** (`3,936` gates preserved for `cSel`).
4. **[FALSIFY-ATTEMPT 4 — General Non-Shift Pairing $\tau_L$]**: Exists whenever $\max_o |D^{-1}(o)| \le 2^{58}$, but an arbitrary involution $\tau_L : \mathrm{BitVec}\ 59 \to \mathrm{BitVec}\ 59$ requires $\Omega(2^{58}/58)$ gates to compute `if s then τ_L(u) else u`, breaking the `4094`-gate model. **Avoided** by restricting to low-weight per-coset XOR shifts `u ↦ u ^^^ Δ_L`.
5. **[FALSIFY-ATTEMPT 5 — Necessity of `hparity` in `[s1]` and `[s2]`]**: Tested on same-parity chunks `(0, 0)`, `(2, 4)`, `(1, 1)`, `(3, 5)` at `w = 0`: `(decorationSeed 0 cx cz).setWidth 5 = 0 ≠ 16#5 = 0 ^^^ 16#5`. Thus `hparity` is strictly necessary for the `o[0..4] ^^^ 16#5` coset formula (and explicitly retained in `[s1]`, `[s3]`, `[s4]`, while `[s2]` abstracts it cleanly into `hcoset`).
6. **[FALSIFY-ATTEMPT 6 — Necessity of `hcf` in `[s4]`]**: Found an explicit concrete colliding pair at reduced width $m = 10$ on `(1, 0)`: `L = 0`, `w₀ = 1248` (`x₀ = 39`), `w₁ = 1920` (`x₁ = 60`), shift `δ = x₀ ^^^ x₁ = 0b11011 = 27 ∈ S_{≤ 4}` (`wt = 4`), shared truncated output `o_hi = 815`, shared `mixedParityPairGuess = 30`, yet `w₀[5] = 1 ≠ 0 = w₁[5]`. Without `hcf`, no function `cSel(o, g)` can exist even with infinite gates. **Avoided** by carrying `hcf` explicitly into `[s4]`.
7. **[FALSIFY-ATTEMPT 7 — Necessity of `hodd` in `[s2]` and `[s4]`]**: For an even shift `δ = 2` (`δ[0] = false`), `x₁ = 1` (`u₁ = 1 ^^^ 2 = 3`, `g₁ = 3 >>> 1 = 1`, `s₁ = 1`) and `x₂ = 2` (`u₂ = 2`, `g₂ = 2 >>> 1 = 1`, `s₂ = 0`) collide on the exact same guess `g = 1` with opposite bit 0 even though `x₁ ^^^ x₂ = 3 ≠ δ = 2`, breaking both the pair bijection and `[s4]`'s consistency proof! **Avoided** by requiring `hodd : ∀ L, (Δ L).getLsbD 0 = true` explicitly in `[s2]`, `[s3]`, and `[s4]`.
8. **[FALSIFY-ATTEMPT 8 — Degenerate Chunk Coordinates (`chunkZ = 0`, `2^60`, `2^64 - 1`)]**: Tested `(1, 0)`, `(0, 1)`, `(1, 2^60)`, `(2^60 + 1, 0)`, `(2^64 - 1, 0)`, `(2^64 - 1, 2^64 - 2)`. Because `hparity` guarantees one coordinate is odd, `16 * odd_coord` is invertible on bits `4..63`, so `D` never degenerates mod `2^64` on any mixed-parity chunk.

---

## 7. Open Risks
1. **Openness of `[s3]` and `[s4]` (Honest Frontier Accounting)**: `[s1]` and `[s2]` are **completely provable right now** and will permanently bank the Strategy C algebraic normalization and the 158-gate Strategy A lifting reduction in the DAG. By contrast, `[s3]` and `[s4]` isolate the genuinely open mathematical cruxes:
   - `[s3]` is almost certainly **true** (`19,753` expected witnesses per coset, $127.6\sigma$ pigeonhole margin), but proving it requires a non-black-box whitebox collision bound on `mix64` + `Xoroshiro128++` + `^^^ w`.
   - `[s4]` is **genuinely open** (truth value at `3,936` gates is unknown): constructing `cSel` needs a `> 3×` whitebox circuit compression beyond all tested `mix64` evaluations and invariants in `findings.md`, while refuting `[s4]` needs a `> 32.2n` (`> 3,936` gates on `122` inputs) unconditional GF(2) circuit lower bound.
2. **Universal `Δ` Quantification in `[s4]`**: Decoupling `[s3]` and `[s4]` requires `[s4]` to build a `≤ 3,936`-gate selector for *any* low-weight odd collision-free `Δ` (not just one special algebraic `Δ*`). Any `Δ`-independent separator (compressing `D(w₀(o, g)) ≠ o`) satisfies `[s4]` as stated; however, if a future whitebox breakthrough only works for a special structured subset of shifts `Δ*` (e.g., an `L30⁻¹`-aligned shift family), `[s3]` and `[s4]` would need their shared predicate on `Δ` narrowed to that structured family.
3. **158-Gate Lifting Slack**: Spending `158` gates on `[s2]` reduces `cSel`'s budget from `4094` to `3936` (`96.14%`). This loses generality only if a valid 59-bit unranker exists in `[3937, 4094]` while none exists at `≤ 3936`. (If desired later, tightening `hiWeight ≤ 3` to `hiWeight ≤ 2` immediately recovers 32 gates to `3968` while still keeping `1,712` candidates/coset and `< 10^{-653}` union-bound failure probability.)
