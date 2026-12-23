# Informal Proof: `decorationSeed_forward_circuit`

## Target
For all `chunkX chunkZ : u64`, construct `c : LUTCircuit 64 64` such that:
1. `c.program.cost affineLUTCost ≤ 31000`, and
2. for all `w : u64`, `bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = decorationSeed w chunkX chunkZ`.

## Core Mathematical Idea
Compositional circuit synthesis in `Cslib.Circuits.Synthesis` (either directly over `gf2Interp` followed by gate-by-gate lifting into `affineLUTInterp`, or — if Lean 4 `module` opacity hides `gf2Interp`/`affineLUTInterp` definitions — via an equivalent compositional state/cost invariant over `LUTCircuit` built from the exposed public `LUTCircuit` combinators `xorList`, `xorConstInto`, `andParityXorInto`, `Circuit.wiring`, `Circuit.comp`, `Circuit.append`).

In both encodings, the arithmetic decomposition and gate budget are identical (up to at most 1 gate per half-adder and 1 gate for constants if `andParityXorInto` replaces raw 2-input `AND`), well inside the 31,000 gate limit.

## Detailed Closed Proof

### 0. Bit-vector wire representation and zero-cost wiring
For a `w`-bit vector function `v : (Fin n → Bool) → BitVec w`, let
`bvBits v = { fun x => (v x).getLsbD i.val | i : Fin w }`.
Let `constF := fun _ => false` and `constT := fun _ => true`.

Zero-cost subset inclusions (wiring only):
- Constant vector `c : BitVec w`: `bvBits (fun _ => c) ⊆ {constF, constT}`.
- Right shift `v >>> r`: `(v x >>> r).getLsbD i = (v x).getLsbD (r + i)`, which is in `bvBits v` when `r + i < w` and equals `false` otherwise. Thus `bvBits (v >>> r) ⊆ bvBits v ∪ {constF}`.
- Left shift `v <<< r`: for `i < w`, `(v x <<< r).getLsbD i` is `false` if `i < r` and `(v x).getLsbD (i - r)` otherwise. Thus `bvBits (v <<< r) ⊆ bvBits v ∪ {constF}`.
- Rotation `rotl v r = (v <<< r) ||| (v >>> (64 - r))` for `0 < r < 64`: for `i < r`, bit `i` is `(v x).getLsbD (64 - r + i)`; for `r ≤ i < 64`, bit `i` is `(v x).getLsbD (i - r)`. Thus `bvBits (rotl v r) ⊆ bvBits v`.
- Truncation `v.truncate m` (`m ≤ w`): `bvBits (v.truncate m) ⊆ bvBits v`.
- Slice `v.extractLsb' sh r` (`sh + r ≤ w`): `bvBits (v.extractLsb' sh r) ⊆ bvBits v`.
- Concatenation `hi ++ lo`: `bvBits (hi ++ lo) ⊆ bvBits hi ∪ bvBits lo`.
- Force LSB (`v ||| 1#64`): bit `0` is `true`; bits `1..63` equal those of `v`. Thus `bvBits (v ||| 1#64) ⊆ bvBits v ∪ {constT}`.
- Bitwise XOR `u ^^^ v` at width `w`: each bit `i < w` is `u.getLsbD i ^^ v.getLsbD i`, synthesized in `w` XOR gates.

### 1. Ripple-carry addition (`synthesis_bvAdd`)
Define `addCost w := if w = 0 then 0 else if w = 1 then 1 else 5 * w - 6`.
We prove `bvBits u ⊆ s → bvBits v ⊆ s → Synthesis gf2Interp s (bvBits (u + v)) (addCost w)`.
- For `w = 0`, `bvBits (u + v) = ∅`, cost `0`.
- For `w = 1`, bit 0 is `u.getLsbD 0 ^^ v.getLsbD 0`, cost `1`.
- For `w ≥ 2`, use `BitVec.getLsbD_add`: for `i < w`,
  `(u + v).getLsbD i = u.getLsbD i ^^ v.getLsbD i ^^ BitVec.carry i u v false`,
  with `BitVec.carry 0 u v false = false` and
  `BitVec.carry (i + 1) u v false = ((u.getLsbD i && v.getLsbD i) || ((u.getLsbD i || v.getLsbD i) && BitVec.carry i u v false))`.
  - Half adder at `i = 0`: `s_0 = a_0 ^^ b_0` (1 XOR) and `c_1 = a_0 && b_0` (1 AND), total 2 gates.
  - Full adder at `1 ≤ i < w - 1`: given `a = u.getLsbD i`, `b = v.getLsbD i`, `c = BitVec.carry i u v false`:
    1. `t = a ^^ c` (1 XOR)
    2. `p = b ^^ c` (1 XOR)
    3. `s_i = t ^^ b = a ^^ b ^^ c` (1 XOR)
    4. `q = t && p` (1 AND)
    5. `c_{i+1} = c ^^ q = c ^^ ((a ^^ c) && (b ^^ c))` (1 XOR)
    Case analysis on `a, b, c : Bool` verifies `s_i = a ^^ b ^^ c` and `c_{i+1} = ((a && b) || ((a || b) && c))`. Total: 5 gates per bit.
  - Induct on `k` (`1 ≤ k < w`) to synthesize `{ s_j | j < k } ∪ { c_k }` at cost `5 * k - 3`.
    - Base `k = 1`: `5 * 1 - 3 = 2` (half adder).
    - Step `k → k + 1`: `5 * k - 3 + 5 = 5 * (k + 1) - 3` (full adder).
  - Final bit `i = w - 1`: `t = a_{w-1} ^^ c_{w-1}`, `s_{w-1} = t ^^ b_{w-1}` (2 XOR gates, no carry needed).
  - Total cost: `(5 * (w - 1) - 3) + 2 = 5 * w - 6`.

Note: `addCost` is monotone: `a ≤ b → addCost a ≤ addCost b` (checked by `omega` splitting on `a = 0`, `a = 1`, `a ≥ 2`).
Values: `addCost 32 = 154`, `addCost 60 = 294`, `addCost 64 = 314`.

### 2. Shifted addition and radix-8 constant multiplication (`synthesis_bvMulConst`)
Define:
- `mulLoopCost w 0 := 0`
- `mulLoopCost w (k + 1) := mulLoopCost w k + addCost (w - 3 * k)`
- `mulConstCost w := addCost (w - 1) + 2 * addCost (w - 2) + mulLoopCost w ((w + 2) / 3)`

Values: `mulConstCost 64 = 4362`, `mulConstCost 60 = 3887`.

#### Shifted addition
For `acc, term : BitVec w` and `sh : Nat`, `acc + (term <<< sh)` costs `addCost (w - sh)`:
- If `w ≤ sh`, then `term <<< sh = 0#w`, so `acc + (term <<< sh) = acc`, cost `0 = addCost (w - sh)`.
- If `sh < w`, let `r = w - sh`. We prove via `BitVec.eq_of_toNat_eq`:
  `acc + (term <<< sh) = ((acc.extractLsb' sh r + term.truncate r) ++ acc.truncate sh).cast h`.
  Proof of equality:
  `acc.toNat = (acc.toNat / 2^sh) * 2^sh + acc.toNat % 2^sh`, with `acc.toNat / 2^sh < 2^r` and `acc.toNat % 2^sh < 2^sh`.
  `(term <<< sh).toNat = (term.toNat * 2^sh) % 2^(r + sh) = (term.toNat % 2^r) * 2^sh`.
  Hence `(acc + (term <<< sh)).toNat = ((acc.toNat / 2^sh + term.toNat % 2^r) * 2^sh + acc.toNat % 2^sh) % (2^r * 2^sh) = ((acc.toNat / 2^sh + term.toNat % 2^r) % 2^r) * 2^sh + acc.toNat % 2^sh`, which equals `((acc.extractLsb' sh r + term.truncate r) ++ acc.truncate sh).toNat`.
  Synthesizing `acc.extractLsb' sh r + term.truncate r` at width `r` costs `addCost r = addCost (w - sh)`, and `bvBits` of the result is contained in `bvBits acc ∪ bvBits (acc.extractLsb' sh r + term.truncate r)`.

#### Radix-8 precomputation & window loop
Given `bvBits v ⊆ s` and `constF ∈ s`:
1. Precompute `x1 = v`, `x3 = v + (v <<< 1)` (cost `addCost (w - 1)`), `x5 = v + (v <<< 2)` (cost `addCost (w - 2)`), `x7 = x3 + (v <<< 2)` (cost `addCost (w - 2)`).
   Algebraically: `x3 = 3#w * v`, `x5 = 5#w * v`, `x7 = 7#w * v` (by `toNat` arithmetic).
2. One-digit step: for `d < 8` and shift `j`, `acc + BitVec.ofNat w (d * 2^j) * v` costs at most `addCost (w - j)`:
   - `d = 0`: `acc` (cost `0 ≤ addCost (w - j)`)
   - `d = 1`: `acc + (x1 <<< j)` (cost `addCost (w - j)`)
   - `d = 2`: `acc + (x1 <<< (j + 1))` (cost `addCost (w - (j + 1)) ≤ addCost (w - j)`)
   - `d = 3`: `acc + (x3 <<< j)` (cost `addCost (w - j)`)
   - `d = 4`: `acc + (x1 <<< (j + 2))` (cost `addCost (w - (j + 2)) ≤ addCost (w - j)`)
   - `d = 5`: `acc + (x5 <<< j)` (cost `addCost (w - j)`)
   - `d = 6`: `acc + (x3 <<< (j + 1))` (cost `addCost (w - (j + 1)) ≤ addCost (w - j)`)
   - `d = 7`: `acc + (x7 <<< j)` (cost `addCost (w - j)`)
3. Induction on `k`: let `partialC k := BitVec.ofNat w (c.toNat % 2^(3*k))`.
   - `k = 0`: `v * partialC 0 = 0#w`, bits in `{constF} ⊆ s`, cost `0`.
   - `k → k + 1`: `c.toNat % 2^(3*(k+1)) = c.toNat % 2^(3*k) + ((c.toNat / 2^(3*k)) % 8) * 2^(3*k)`, so `v * partialC (k+1) = v * partialC k + BitVec.ofNat w (d * 2^(3*k)) * v` with `d < 8`. One-digit step adds cost `addCost (w - 3*k)`.
   - At `m = (w + 2) / 3`, `w ≤ 3 * m`, so `c.toNat < 2^w ≤ 2^(3*m)`, hence `partialC m = c`.
   Total cost: `mulConstCost w`.

### 3. `xSetSeed` (`synthesis_xSetSeed`)
- `mix64 x`: 3 XOR-with-right-shift stages (`64` gates each) and 2 width-64 constant multiplications (`4362` each) = `3 * 64 + 2 * 4362 = 8916`.
- `xSetSeed w`:
  - `s_var = w ^^^ kSilver`: `64`
  - `lo = mix64 s_var`: `8916`
  - `s_gold = s_var + kGolden`: `314`
  - `hi = mix64 s_gold`: `8916`
  Total: `64 + 8916 + 314 + 8916 = 18210`.

### 4. `nextLongJ` (`synthesis_nextLongJ_step`)
- One `next64 (lo, hi)`:
  - `sum1 = lo + hi` (`314`)
  - `res = rotl sum1 17 + lo` (`314`, rotation free)
  - `h = hi ^^^ lo` (`64`)
  - `newLo = (rotl lo 49 ^^^ h) ^^^ (h <<< 21)` (`64 + 64 = 128`, rotation & shift free)
  - `newHi = rotl h 28` (free)
  Total: `314 + 314 + 64 + 64 + 64 = 820`.
- Two `next64` calls: `820 + 820 = 1640`, producing `out1, out2` and next state `(lo2, hi2)`.
- `hi32 = (out1 >>> 32).truncate 32`, `lo32 = (out2 >>> 32).truncate 32` (both free).
- Sign-extension combine identity:
  Let `signMask : BitVec 32 := if lo32.getLsbD 31 then BitVec.allOnes 32 else 0#32`.
  Every bit `i < 32` of `signMask` equals `lo32.getLsbD 31`, so `bvBits signMask ⊆ bvBits lo32` (cost 0).
  Moreover, `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (hi32 + signMask) ++ lo32`:
  - `(hi32.signExtend 64 <<< 32).toNat = hi32.toNat * 2^32`.
  - If `lo32.getLsbD 31 = false`: `lo32.toNat < 2^31`, `(lo32.signExtend 64).toNat = lo32.toNat`, `signMask = 0`, both sides have `toNat = hi32.toNat * 2^32 + lo32.toNat`.
  - If `lo32.getLsbD 31 = true`: `2^31 ≤ lo32.toNat < 2^32`, `(lo32.signExtend 64).toNat = (2^32 - 1) * 2^32 + lo32.toNat`, `signMask.toNat = 2^32 - 1`, and `((hi32.toNat + (2^32 - 1)) * 2^32 + lo32.toNat) % 2^64 = ((hi32.toNat + (2^32 - 1)) % 2^32) * 2^32 + lo32.toNat = ((hi32 + signMask) ++ lo32).toNat`.
- Computing `hi32 + signMask` costs one 32-bit addition (`154`), and `++ lo32` is free.
- Total for `nextLongJ`: `820 + 820 + 154 = 1794`.

### 5. Full `decorationSeed` composition
Let `wFn (x : Fin 64 → Bool) : u64 := bvOfFn x`. Since `(bvOfFn x).getLsbD i.val = x i`, `bvBits wFn = inputs 64`.
1. Constants `constF, constT`: cost `2`.
2. `xSetSeed wFn` → `(lo0, hi0)`: `18210`.
3. `nextLongJ (lo0, hi0)` → `(x1, (lo1, hi1))`: `1794`.
4. `nextLongJ (lo1, hi1)` → `(x2, (lo2, hi2))`: `1794`.
5. `a = x1 ||| 1`, `b = x2 ||| 1`: free (`constT` available).
6. Coordinate multiplication identity:
   `16 * chunkX * a + 16 * chunkZ * b = (a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4`.
   Proof via `toNat`: both sides equal `16 * ((chunkX.toNat * a.toNat + chunkZ.toNat * b.toNat) % 2^60)`.
   - `p1 = a.truncate 60 * chunkX.truncate 60`: `3887`.
   - `p2 = b.truncate 60 * chunkZ.truncate 60`: `3887`.
   - `s60 = p1 + p2`: `294`.
   - `s60 ++ 0#4`: free (`constF` available).
7. `out = (s60 ++ 0#4) ^^^ wFn`: `64`.
Total cost: `2 + 18210 + 1794 + 1794 + 3887 + 3887 + 294 + 64 = 29932 ≤ 31000`.

### 6. Extraction and Lifting to `LUTCircuit`
From `Synthesis gf2Interp (inputs 64) (bvBits (fun x => decorationSeed (bvOfFn x) chunkX chunkZ)) 29932`:
Apply `Synthesis.exists_circuit_outputs` to obtain `d : Gf2Circuit 64 64` with `d.size ≤ 29932` and
`∀ x j, d.eval gf2Interp x j = (decorationSeed (bvOfFn x) chunkX chunkZ).getLsbD j.val`.
Define `liftGf2Program : Program gf2Sig n g → Program affineLUTSig n g` recursively by replacing each `Line ⟨op, wires⟩` with `Line ⟨.gate op, wires⟩`.
By induction on `p`:
- `(liftGf2Program p).cost affineLUTCost = g` (since `affineLUTCost (.gate op) = 1`),
- `(liftGf2Program p).eval affineLUTInterp x = p.eval gf2Interp x` (since `affineLUTInterp (.gate op) = gf2Interp op`),
- hence `(liftGf2Program p).trace affineLUTInterp x = p.trace gf2Interp x`.
Set `c := ⟨liftGf2Program d.program, d.outputs⟩`.
Then `c.program.cost affineLUTCost = d.size ≤ 29932 ≤ 31000`.
For any `w : u64`, let `x i := w.getLsbD i.val`; then `bvOfFn x = w` (by `BitVec.eq_of_getLsbD_eq` and `getLsbD_bvOfFn`), and
`bvOfFn (c.eval affineLUTInterp x) = bvOfFn (fun j => (decorationSeed w chunkX chunkZ).getLsbD j.val) = decorationSeed w chunkX chunkZ`.

## Fallback if `gf2Interp`/`affineLUTInterp` are opaque under Lean `module`
If `gf2Interp` or `affineLUTInterp` cannot be unfolded outside `Minecraft.Computability.Unranker`, we instead work directly with a predicate `LutSynth s targets cost` (identical to `Synthesis affineLUTInterp`, or directly tracking a `LUTCircuit n m` with `c.program.cost affineLUTCost ≤ cost`) using ONLY the public theorems of `Unranker.lean`:
- `Circuit.wiring` (cost 0), `Circuit.comp` (cost adds), `Circuit.append` (cost adds),
- `eval_xorList` with singleton `[i]` (cost 1 for `dst ^^ src`),
- `eval_xorConstInto` (cost 2 for `b ^^ dst`, used once to get `constTrue`),
- `eval_andParityXorInto` with singleton `[j]` (cost 2 for `dst ^^ (ctrl && j)`).
With this basis:
- `constFalse` costs 1 (copy input 0, XOR with input 0); `constTrue` costs 2 (`xorConstInto true`); total constants = 3.
- XOR gate costs 1.
- Full adder costs `1 + 1 + 1 + 2 = 5` (identical!).
- Half adder costs `1 + 2 = 3` (1 more than GF(2); `addCost' w = if w = 0 then 0 else if w = 1 then 1 else 5 * w - 5`).
- This adds at most 1 gate per adder (total < 150 extra gates across the entire circuit), keeping total cost ~30,080 ≤ 31,000!
Wait: we will probe `gf2Interp` and `affineLUTInterp` first before choosing!
