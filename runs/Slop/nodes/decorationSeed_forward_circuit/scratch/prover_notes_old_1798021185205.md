# Informal Proof Notes: `decorationSeed_forward_circuit`

## Mathematical Idea
Constructive modular synthesis in `Cslib.Circuits.Synthesis gf2Interp`, exploiting wire-sharing via `Synthesis.comp` and `Synthesis.mono`, followed by circuit extraction (`Synthesis.exists_circuit_outputs`) and gate-by-gate embedding `Gf2Op → AffineLUTOp.gate` (which preserves gate count as `affineLUTCost` and preserves wire evaluation).

The circuit computes `decorationSeed w chunkX chunkZ` for fixed `(chunkX, chunkZ : u64)` as a function of `w : u64` in at most `29,932 ≤ 31,000` GF(2) gates:
- Constants `false`, `true`: 2 gates
- `xSetSeed`: 18,210 gates (one 64-bit XOR, one 64-bit add, two `mix64` stages at 8,916 each)
- Two `nextLongJ` steps: 2 × 1,794 = 3,588 gates (each = two `next64` at 820 + one 32-bit sign-extension combine add at 154)
- Coordinate linear combination `(16 * chunkX * a + 16 * chunkZ * b)`: two 60-bit radix-8 constant multiplications (2 × 3,887 = 7,774) + one 60-bit addition (294) + free 4-bit zero concatenation
- Final XOR with `w`: 64 gates
- Total: `2 + 18210 + 3588 + 7774 + 294 + 64 = 29,932 ≤ 31,000`.

## Definitions & Cost Bounds
- `bvBits {n w} (v : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) := Set.range fun i : Fin w => fun x => (v x).getLsbD i.val`.
- `addCost w := if w = 0 then 0 else if w = 1 then 1 else 5 * w - 6`.
  - Monotone in `w`: check `w₁ = 0` (`0 ≤ _`), `w₁ = 1` (`1 ≤ 1` or `1 ≤ 5*w₂ - 6` for `w₂ ≥ 2`), `w₁ ≥ 2` (`5*w₁ - 6 ≤ 5*w₂ - 6`).
  - Values: `addCost 32 = 154`, `addCost 60 = 294`, `addCost 64 = 314`.
- `mulLoopCost w 0 := 0`, `mulLoopCost w (k + 1) := mulLoopCost w k + addCost (w - 3 * k)`.
- `mulConstCost w := addCost (w - 1) + 2 * addCost (w - 2) + mulLoopCost w ((w + 2) / 3)`.
  - Values: `mulConstCost 64 = 4362`, `mulConstCost 60 = 3887`.

## Step-by-Step Closed Proof

### 0. Primitive Gates & Zero-Cost Wiring
1. **Primitives** (via `Synthesis.gate`):
   - `const b`: `Synthesis gf2Interp s {fun _ => b} 1`.
   - `xor f g` for `f, g ∈ s`: `Synthesis gf2Interp s {fun x => f x ^^ g x} 1`.
   - `and f g` for `f, g ∈ s`: `Synthesis gf2Interp s {fun x => f x && g x} 1`.
2. **Vector XOR**: For `bvBits u ⊆ s`, `bvBits v ⊆ s` of width `w`, each bit `i : Fin w` satisfies `(u x ^^^ v x).getLsbD i.val = (u x).getLsbD i.val ^^ (v x).getLsbD i.val`, costing 1 gate; by `Synthesis.family`, `Synthesis gf2Interp s (bvBits fun x => u x ^^^ v x) w`.
3. **Zero-cost subset inclusions** (for `c0 := fun _ => false`, `c1 := fun _ => true`):
   - Constant vector `fun _ => k`: if `c0 ∈ s` and `c1 ∈ s`, then `bvBits (fun _ => k) ⊆ s` (each bit is either `c0` or `c1`).
   - Right shift `v >>> r`: for `i < w`, `(v x >>> r).getLsbD i = (v x).getLsbD (i + r)`; if `i + r < w` this lies in `bvBits v`, otherwise `false = c0 x`. Hence if `bvBits v ⊆ s` and `c0 ∈ s`, `bvBits (fun x => v x >>> r) ⊆ s`.
   - Left shift `v <<< r`: for `i < w`, if `i < r` it is `c0 x`, else `(v x).getLsbD (i - r)` with `i - r < w`. Hence `bvBits (fun x => v x <<< r) ⊆ s`.
   - Rotation `rotl v r` (`0 < r < 64`): `rotl a r = (a <<< r) ||| (a >>> (64 - r))`. For `i < 64`:
     - If `i < r`: `(a <<< r).getLsbD i = false`, `(a >>> (64 - r)).getLsbD i = a.getLsbD (i + (64 - r))` with `i + (64 - r) < 64`. So `(rotl a r).getLsbD i = a.getLsbD (i + (64 - r))`.
     - If `r ≤ i < 64`: `(a <<< r).getLsbD i = a.getLsbD (i - r)` with `i - r < 64`, and `(a >>> (64 - r)).getLsbD i = a.getLsbD (i + (64 - r)) = false` since `i + (64 - r) ≥ 64`. So `(rotl a r).getLsbD i = a.getLsbD (i - r)`.
     Thus `bvBits (fun x => rotl (v x) r) ⊆ bvBits v`.
   - Truncation `truncate k` (`k ≤ w`) and `extractLsb' sh len` (`sh + len ≤ w`): direct bit indexing gives subset of `bvBits v`.
   - Concatenation `hi ++ lo` (`hi : BitVec w₁`, `lo : BitVec w₂`): for `i < w₁ + w₂`, `(hi ++ lo).getLsbD i` is `lo.getLsbD i` if `i < w₂`, else `hi.getLsbD (i - w₂)` with `i - w₂ < w₁`. Thus `bvBits (hi ++ lo) ⊆ bvBits hi ∪ bvBits lo`.
   - Bitwise OR with 1 (`v ||| 1`, `w ≥ 1`): bit 0 is `true = c1`, bits `1..w-1` equal `v`'s bits. Thus if `bvBits v ⊆ s` and `c1 ∈ s`, `bvBits (fun x => v x ||| 1) ⊆ s`.

### 1. Ripple-Carry Adder (`synthesis_bvAdd`)
Claim: For all `n w s u v`, if `bvBits u ⊆ s` and `bvBits v ⊆ s`, then `Synthesis gf2Interp s (bvBits fun x => u x + v x) (addCost w)`.

- **5-gate Full Adder**: For `a, b, c ∈ s'`, define:
  1. `t := a ^^ c` (1)
  2. `p := b ^^ c` (1)
  3. `sum := t ^^ b` (1)
  4. `q := t && p` (1)
  5. `cout := c ^^ q` (1)
  Case analysis over all 8 values of `(a x, b x, c x) : Bool × Bool × Bool` proves:
  - `sum x = a x ^^ b x ^^ c x`
  - `cout x = ((a x && b x) || ((a x || b x) && c x))` (which matches `BitVec.carry_succ` with `false` carry-in, i.e., `atLeastTwo`).
  Chaining via `Synthesis.comp` and restricting with `Synthesis.mono` yields `Synthesis gf2Interp s' {sum, cout} 5`.
- **2-gate Half Adder**: For `a, b ∈ s'`, `a ^^ b` (1) and `a && b` (1) give `Synthesis gf2Interp s' {a ^^ b, a && b} 2`.
- **Cases on `w`**:
  - `w = 0`: `bvBits (u + v) = ∅ ⊆ s`, cost `0 = addCost 0`.
  - `w = 1`: `(u x + v x).getLsbD 0 = (u x).getLsbD 0 ^^ (v x).getLsbD 0` (since `carry 0 = false`), cost `1 = addCost 1`.
  - `w ≥ 2`: For `k ≤ w`, let `sumBelow k := { f | ∃ i : Fin w, i.val < k ∧ f = fun x => (u x + v x).getLsbD i.val }` and `carryFn k := fun x => BitVec.carry k (u x) (v x) false`.
    By induction on `k` for `1 ≤ k ≤ w - 1`, prove `Synthesis gf2Interp s (sumBelow k ∪ {carryFn k}) (5 * k - 3)`:
    - Base `k = 1`: Half adder on bit 0 gives `sumBelow 1 ∪ {carryFn 1}` at cost `2 = 5 * 1 - 3`.
    - Step `k → k + 1` (`1 ≤ k`, `k + 1 ≤ w - 1`): Full adder on `(u ·).getLsbD k`, `(v ·).getLsbD k`, `carryFn k` adds `{sumBit k, carryFn (k + 1)}` at cost 5; by `Synthesis.comp` and `Synthesis.mono`, we obtain `sumBelow (k + 1) ∪ {carryFn (k + 1)}` at cost `(5 * k - 3) + 5 = 5 * (k + 1) - 3`.
    At `k = w - 1`, compute top sum bit `w - 1`: `((u ·).getLsbD (w - 1) ^^ (v ·).getLsbD (w - 1)) ^^ carryFn (w - 1)` in 2 XOR gates.
    By `Synthesis.comp` and `Synthesis.mono`, we retain `sumBelow (w - 1) ∪ {sumBit (w - 1)} = bvBits (u + v)` at cost `(5 * (w - 1) - 3) + 2 = 5 * w - 6 = addCost w`.

### 2. Radix-8 Constant Multiplier (`synthesis_bvMulConst`)
Claim: For all `n w s v (c : BitVec w)`, if `bvBits v ⊆ s` and `c0 ∈ s`, then `Synthesis gf2Interp s (bvBits fun x => v x * c) (mulConstCost w)`.

- **Shifted addition** `acc + (term <<< sh)` at cost `addCost (w - sh)`:
  - If `w ≤ sh`: `term x <<< sh = 0#w`, so `acc x + (term x <<< sh) = acc x`, cost `0 = addCost (w - sh)`.
  - If `sh < w`: set `r = w - sh`. Using `toNat`, write `a.toNat = rem + 2^sh * q` (`rem = a.toNat % 2^sh < 2^sh`, `q = a.toNat / 2^sh < 2^r`). Then `(a.extractLsb' sh r).toNat = q`, `(t.truncate r).toNat = t.toNat % 2^r`, and `(t <<< sh).toNat = (t.toNat % 2^r) * 2^sh`. Hence `(a + (t <<< sh)).toNat = rem + 2^sh * ((q + t.toNat % 2^r) % 2^r) = rem + 2^sh * (a.extractLsb' sh r + t.truncate r).toNat`. By `Nat.testBit_two_pow_mul_add`, for every `i < w`:
    `(a + (t <<< sh)).getLsbD i = if i < sh then a.getLsbD i else (a.extractLsb' sh r + t.truncate r).getLsbD (i - sh)`.
    Synthesizing `a.extractLsb' sh r + t.truncate r` via `synthesis_bvAdd` at width `r` costs `addCost (w - sh)` and yields all bits of `acc + (term <<< sh)`.
- **Precomputation**: From `v` (`= 1#w * v`), compute:
  - `x3 := v + (v <<< 1) = BitVec.ofNat w 3 * v` at cost `addCost (w - 1)`
  - `x5 := v + (v <<< 2) = BitVec.ofNat w 5 * v` at cost `addCost (w - 2)`
  - `x7 := x3 + (v <<< 2) = BitVec.ofNat w 7 * v` at cost `addCost (w - 2)`
  Retaining all four via `Synthesis.comp` costs `addCost (w - 1) + 2 * addCost (w - 2)`.
- **Single digit `d < 8` at shift `j`**: Using `(BitVec.ofNat w m * x) <<< sh = BitVec.ofNat w (m * 2 ^ sh) * x` (proved by `BitVec.eq_of_toNat_eq`), each case `d = 0..7` reduces to either identity (`d = 0`, cost 0) or a shifted add of `x1, x3, x5, x7` shifted by `j, j + 1`, or `j + 2`, costing at most `addCost (w - j)` by monotonicity of `addCost`.
- **Window loop**: Set `partialC k := BitVec.ofNat w (c.toNat % 2 ^ (3 * k))`. By induction on `k`, synthesize `partialC k * v` at cost `mulLoopCost w k`:
  - `k = 0`: `partialC 0 = 0#w`, bits are `c0`, cost 0.
  - `k → k + 1`: `c.toNat % 2^(3(k+1)) = c.toNat % 2^(3k) + ((c.toNat / 2^(3k)) % 8) * 2^(3k)`, so `partialC (k+1) * v = partialC k * v + BitVec.ofNat w (d * 2^(3k)) * v`, adding cost `addCost (w - 3 * k)`.
  At `k = (w + 2) / 3`, `w ≤ 3 * k`, so `c.toNat < 2^w ≤ 2^(3*k)`, hence `partialC k = c` and `partialC k * v = v * c` (by `mul_comm`).

### 3. `xSetSeed` (`synthesis_xSetSeed`)
- `mix64`: three XOR-with-right-shift stages (`>>> 30`, `>>> 27`, `>>> 31`, 64 gates each) and two 64-bit constant multiplications (`kMix1`, `kMix2`, `mulConstCost 64 = 4362` each). Total `3 * 64 + 2 * 4362 = 8916`.
- `xSetSeed`: `s_var = w ^^^ kSilver` (64), `lo = mix64 s_var` (8916), `s_gold = s_var + kGolden` (314), `hi = mix64 s_gold` (8916). Total `64 + 8916 + 314 + 8916 = 18210`, returning `bvBits lo ∪ bvBits hi`.

### 4. `nextLongJ` (`synthesis_nextLongJ_step`)
- One `next64 (lo, hi)`:
  - `s1 = lo + hi` (314)
  - `res = rotl s1 17 + lo` (314)
  - `h = hi ^^^ lo` (64)
  - `t = rotl lo 49 ^^^ h` (64)
  - `lo' = t ^^^ (h <<< 21)` (64)
  - `hi' = rotl h 28` (0)
  Total `820`, returning `bvBits res ∪ bvBits lo' ∪ bvBits hi'`.
- Sign-extension combine identity for `hi32 lo32 : BitVec 32`:
  Let `signMask lo32 := if lo32.getLsbD 31 then BitVec.allOnes 32 else 0#32`.
  - Every bit `i < 32` of `signMask lo32` equals `lo32.getLsbD 31`, so `bvBits (signMask ∘ lo32) ⊆ bvBits lo32` (0 gates).
  - Proof that `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (hi32 + signMask lo32) ++ lo32`:
    By `BitVec.eq_of_toNat_eq`:
    `(hi32.signExtend 64 <<< 32).toNat = hi32.toNat * 2^32`.
    If `lo32.getLsbD 31 = false`: `(lo32.signExtend 64).toNat = lo32.toNat` and `signMask lo32 = 0#32`, both sides have `toNat = hi32.toNat * 2^32 + lo32.toNat`.
    If `lo32.getLsbD 31 = true`: `(lo32.signExtend 64).toNat = (2^32 - 1) * 2^32 + lo32.toNat` and `(signMask lo32).toNat = 2^32 - 1`, both sides have `toNat = ((hi32.toNat + (2^32 - 1)) % 2^32) * 2^32 + lo32.toNat`.
- One `nextLongJ` step = two `next64` steps (2 × 820) + one 32-bit add `hi32 + signMask lo32` (154) + free concatenation with `lo32` = `1794`.

### 5. Full Composition for `decorationSeed`
Take `wFn x := bvOfFn x`, so `bvBits wFn = inputs 64`.
1. Constants `c0, c1`: 2 gates.
2. `xSetSeed (wFn x)`: 18,210 gates.
3. First `nextLongJ` → `(a0, s1)`, set `a = a0 ||| 1` (free): 1,794 gates.
4. Second `nextLongJ` → `(b0, s2)`, set `b = b0 ||| 1` (free): 1,794 gates.
5. Coordinate product identity:
   `16 * chunkX * a + 16 * chunkZ * b = (a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4`,
   proved via `BitVec.eq_of_toNat_eq` using `2^64 = 16 * 2^60` and `Nat.mul_mod_mul_left`.
   Synthesize `pa` (3,887), `pb` (3,887), `pa + pb` (294), concat `++ 0#4` (0).
6. Final XOR with `wFn`: 64 gates.
Total: `2 + 18210 + 1794 + 1794 + 3887 + 3887 + 294 + 64 = 29,932 ≤ 31,000`.

### 6. Extraction & Lifting to `LUTCircuit`
Apply `Cslib.Circuits.Synthesis.exists_circuit_outputs` to obtain `d : Gf2Circuit 64 64` with `d.size ≤ 29932` and `∀ x j, d.eval gf2Interp x j = (decorationSeed (bvOfFn x) chunkX chunkZ).getLsbD j.val`.
Define `liftGf2Program : Program gf2Sig n g → Program affineLUTSig n g` replacing each line `⟨op, wires⟩` by `⟨.gate op, wires⟩`.
By induction on `p`:
- `(liftGf2Program p).cost affineLUTCost = g` (since `affineLUTCost (.gate _) = 1`).
- `(liftGf2Program p).eval affineLUTInterp x = p.eval gf2Interp x` (since `affineLUTInterp (.gate op) = gf2Interp op`).
Set `c := ⟨liftGf2Program d.program, d.outputs⟩ : LUTCircuit 64 64`.
- Cost: `c.program.cost affineLUTCost = d.size ≤ 29932 ≤ 31000`.
- Semantics: for any `w : u64`, let `x i := w.getLsbD i.val`. Then `bvOfFn x = w` (by `BitVec.eq_of_getLsbD_eq` and `getLsbD_bvOfFn`), and for each `j < 64`,
  `(bvOfFn (c.eval affineLUTInterp x)).getLsbD j = c.eval affineLUTInterp x ⟨j, hj⟩ = d.eval gf2Interp x ⟨j, hj⟩ = (decorationSeed (bvOfFn x) chunkX chunkZ).getLsbD j = (decorationSeed w chunkX chunkZ).getLsbD j`.
Hence `bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = decorationSeed w chunkX chunkZ`.
