---
name: decoration-rectangle-counterexample
description: >-
  Scan the smallest legal decoration-seed windows for a concrete witness that
  decorationSeedBitMatrix_columnGram_bound fails, then cross-check
  decorationSeedBitMatrix before any Lean disproof. Use when a proof of that
  rectangle bound stalls, when asked to refute it, or when a remaining subgoal
  of runs/SplitStateApproxRankBarrier has no algebraic route left.
---

# Decoration rectangle counterexample

Use this after the proved portion of `decorationSeedBitMatrix_columnGram_bound` is stuck. A failed per-difference bound (`bottomBit_rowEnergy`, `higherBit_rowEnergy`, or `E_Δ ≤ 7mn`) is not a counterexample to the theorem. Test the full rectangle form.

## The inequality

`m = 2^hBits`, `n = 2^lBits`, `A = decorationSeedBitMatrix`, `S = 2A - 1`.

```
T = ∑ l, ∑ l', (∑ h, S h l * S h l')^2
T ≤ 7 * m * n * (m + n)
```

Independent random signs give `T ≈ mn(m+n)`, about `1/7` of the budget. The all-ones matrix gives `T = m²n²`, and `mn / (7(m+n)) ≈ 18` at `256×256`. A constant decoration bit is a counterexample. A balanced bit near the random value is not.

## Legal window

Read the hypotheses in `Minecraft/Decoration/Conjectures.lean`. Every candidate must satisfy all of them:

- `k = min chunkX.ctz.toNat chunkZ.ctz.toNat`. Lean has `ctz 0 = 64`, so `chunkZ = 0` and `chunkX = 2^43` still has `k = 43`.
- `hBits + lBits = 59 - k`
- `8 ≤ hBits` and `8 ≤ lBits`
- `5 + k ≤ j < 64`

Smallest legal window: `hBits = lBits = 8`, so `k = 43`, `j ∈ [48, 64)`, a `256×256` matrix. Next: `8×9` or `9×8` with `k = 42` and `j ∈ [47, 64)`.

## Scan

Port `decorationSeed` and `splitWorldSeed` from the Lean sources. Do not invent a PRNG.

`splitWorldSeed` in `Minecraft/Decoration/SplitStateApproxRankBarrier.lean`:

```
(lowBits &&& ((1 <<< (5+k)) - 1)) ||| (l <<< (5+k)) ||| (h <<< (5+k+lBits))
```

`decorationSeed` in `Minecraft/Reference.lean`: `xSetSeed`, two `nextLongJ`, each `||| 1`, then `(16 * chunkX * a + 16 * chunkZ * b) ^^^ worldSeed`. The matrix entry is `getLsbD j` of that seed. `nextLongJ` draws two `next64` outputs, keeps each high 32 bits, sign-extends to 64, and packs `(hi <<< 32) + lo`.

Cover at least: every legal `j`; low bits `0`, `1`, `0xFF`, and `(1 <<< (5+k)) - 1`; chunk pairs `(2^k, 2^k)`, `(2^k, 2^(k+1))`, `(2^k, 2^(k+1) ||| 2^k)`, `(2^k ||| 1, 2^k)`, and `(2^k, 0)`.

Report `T / (7mn(m+n))`, `T / (mn(m+n))`, and the number of ones.

## Before calling it false

A numerical `T` above the bound is a candidate, not a disproof. Recompute cells with `lake env lean` and `#eval` of

```
(decorationSeed (splitWorldSeed k hBits lBits low ⟨h, _⟩ ⟨l, _⟩) chunkX chunkZ).getLsbD j
```

Check the world seed at `(0,0)`, one cell whose bit is `1`, and one whose bit is `0`.

Reject the candidate when the mismatch is any of these:

- `ctz 0 = 64`, so `k` follows the nonzero chunk
- the low mask is `(1 <<< (5+k)) - 1`, not a wider mask
- sign-extension of the high 32 bits adds `2^64 - 2^32` when that 32-bit top bit is set
- `||| 1` applies to each `nextLongJ` result, not to the generator state
- the world seed is xored after the linear form
- the tested bit is `j` of `decorationSeed`, not `j - k - 4` of an intermediate

## Lean disproof

A Python printout is not a refutation. The disproof is a Lean derivation, at concrete numerals that satisfy the hypotheses, of the negated inequality or of `False`. `native_decide` is acceptable only when the kernel finishes on that one finite matrix. Do not use it for a family indexed by `hBits` and `lBits`.

If every scanned window has `T` near `mn(m+n)`, the final inequality is not refuted on those windows. Leave the bound open.
