# Blueprint: decoration_seed_odd_chunk_proof
Revision: 3

## 1. Statement
For every `chunkX, chunkZ : u64`, prove
`DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))`.

Unfolding the cost and inversion wrappers, this asks for `N ≤ 2^58`, a mixed-radix list `rs` with `rs.prod = N`, and a `LUTCircuit (64 + digitWidth rs) 64` of `affineLUTCost ≤ 4096` that reconstructs every `world` from `decorationSeed world chunkX chunkZ` plus a guess `g`. The whole reconstruction is charged against the 4096-gate budget.

This is harder than the two-output xoroshiro pruning in `Minecraft/Xoroshiro/Decomposition.lean`: `decorationSeed` compresses four truncated `nextLongJ` outputs through `xSetSeed`, `| 1`, a linear combination, and `^^^ world`, and only 64 mixed bits are observed.

## 2. Strategy
Use `decorationSeed_xor_mask_setWidth` from `Minecraft/Decoration/SeedSpace.lean`. Let `mask = 16 * chunkX + 16 * chunkZ`. The low 4 bits of `mask` are always 0, and bit 4 is `chunkX[0] ^^ chunkZ[0]`. Reconstructing `world[0..4]` therefore costs 0 gates on equal parity and 2 gates (`xorConstInto true 4`) on opposite parity.

The remaining work is a 59-bit high unranker:
```lean
def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59
```

Even-even is already closed by a 2-gate circuit. The live remaining children are mixed parity at budget 4094 and odd-odd at budget 4096. Do not reopen the parent reductions.

## 3. Closed parent reductions
These are already proved inline in `proof_scaffold.lean`.

### 3.1 Mask low bits
`mask.toNat % 32 = (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32`. Hence bits `0..3` of `mask` are 0, and bit 4 is the parity XOR. Wrap-around mod `2^64` does not disturb bits `0..4`. Also `x.getLsbD 0 = false → 2 ∣ x.toNat`.

### 3.2 Lifting a high unranker
From `decorationSeed_xor_mask_setWidth` at `k = 0`, `(o ^^^ mask).setWidth 5 = world.setWidth 5`. Wire `o[0..4]` with a 0-gate selector, append `cHigh`, and if `mask[4] = true` flip bit 4. Cost is `cost(cHigh)` or `cost(cHigh) + 2`. Bitwise completeness uses `BitVec.eq_of_getLsbD_eq`. This works for every `rs`, including `rs = []`.

### 3.3 Even-even unranker
If both coordinates are even, `k = 1` also fixes bit 5. Take `rs = [2^58]` and witness `world.toNat / 64`. The high circuit reads `o[5]`, XORs `mask[5]` into output bit 0, and copies the 58 guess bits into outputs `1..58`. Cost is 2. Both evenness hypotheses are required: the same circuit fails on `(1, 0)`, `(0, 1)`, and `(1, 1)`.

## 4. Remaining children
```lean
lemma mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094

lemma odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

On mixed parity, bit 5 mixes with `a[1]` or `b[1]`, and lifting spends 2 gates, so the high budget is 4094. The mixed-parity child may still split internally, because odd-even and even-odd use different RNG roles. On odd-odd, bit 5 mixes with `a[1] ⊕ b[1]`, and the high budget is the full 4096.

`(1, 0)` is the diagnostic case for the odd-even half: `chunkZ = 0` drops `b`. Direct Lean checks show that 2-adic extraction of bit 5 fails at `(1, 0)` for `w = 0`, at `(0, 1)` for `w = 2`, and at `(1, 1)` for `w = 1`.

No proof of either child is known. Whitebox tests on `(1, 0)` show full avalanche, noise-level Walsh-Hadamard bias, full 12-bit tuple coverage, and forward `xSetSeed` cost above 4096 gates. Guessing 58 bits of `a[1..59]`, `lo`, or `hi` does not reach `2^58`. See `findings.md` and `context.md` for the measured numbers and the dead-end list.

## 5. Combination
Split on the two low bits of `(chunkX, chunkZ)`:
- `(even, even)`: even-even unranker, budget 4096, no bit-4 flip;
- mixed parity: `mixed_parity_high59_unranker`, budget 4094, bit-4 flip;
- `(odd, odd)`: `odd_odd_high59_unranker`, budget 4096, no bit-4 flip.

Then apply the lifting lemma already proved in the scaffold.

## 6. Open risks
- Either child may be false. Refuting that in Lean currently needs a circuit lower bound far beyond known techniques, because fibers are tiny.
- Spending 2 gates on the mixed-parity bit-4 flip is a sufficient reduction. It would lose generality only if a mixed-parity unranker needed 4095 or 4096 gates and could share a `const true` with that flip.
- When computing `digitWidth [2^58]`, keep `2^58` from being unfolded by `simp` (`-Nat.reducePow`).
- Do not import the `runs/Slop` decoder. That route evaluates `decorationSeed` forward at about `29,932` gates and spends `63,154` gates on two evaluations plus coset selection, which fits in `65536` and exceeds `4096`. The Slop fiber-bound work still matters: `|fiber(o)| ≤ 2^58` is necessary, and it cannot be proved from a black-box model of `mix64` or `nextLongJ`.
