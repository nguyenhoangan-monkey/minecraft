# Salvaged Lossless Normalization & Prior Findings: `odd_odd_high59_unranker`

> **Status**: Forked cleanly from frozen backup `runs/Slop` after retiring the lossy Strategy A decomposition (`odd_odd_per_coset_low_weight_shift` / `odd_odd_per_coset_parity_separator`).
> **Directive**: **Do NOT re-derive Strategy A (per-coset low-weight XOR pairing with `rs = [2^58]` and fixed XOR partners `w ⊕ Δ_L`).**

---

## 1. Salvaged Kernel-Verified Lossless Normalization (`hbit5_spec`)

The following definitions and proof were kernel-verified (0 `sorry`) in frozen `runs/Slop/nodes/odd_odd_high59_unranker/proof_scaffold.lean`. Reuse them directly instead of re-proving the low-6-bit odd-odd algebra.

What `hbit5_spec` establishes (100% lossless):
1. Exact 5-bit coset invariance for all odd-odd `(chunkX, chunkZ)`:
   `(decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5`.
2. Exact bit-5 isolation of the chunk-independent Xoroshiro128++ residual `oddOddRngBit1Parity world = r1[33] ^^ r3[33]`:
   `world.getLsbD 5 = (decorationSeed world chunkX chunkZ).getLsbD 5 ^^ !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ oddOddRngBit1Parity world`.

### Verified Lean 4 Definitions
```lean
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
```

### Verified Lean 4 Proof (`hbit5_spec`)
See `runs/Slop/nodes/odd_odd_high59_unranker/proof_scaffold.lean` lines 88–247 for the complete drop-in 0-`sorry` proof of:
```lean
have hbit5_spec : ∀ world : u64,
    (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 ∧
    world.getLsbD 5 =
      ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^
        !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^
        oddOddRngBit1Parity world)
```

---

## 2. Summary of Ruled-Out Routes (From Frozen `runs/Slop`)
Full empirical logs and scripts live in `runs/Slop/nodes/odd_odd_high59_unranker/findings.md` and `scratch/`:
- **Strategy A (per-coset low-weight XOR pairing)**: Retired. Forces `rs = [2^58]` and fixed XOR partner `w ⊕ Δ_L`, locking into two unprovable walls simultaneously.
- **Black-box `mix64` / `nextLongJ` barriers**: Structurally proved that no black-box argument on `mix64` or `nextLongJ` can even prove the fiber bound `max_o |D⁻¹(o)| ≤ 2^58`.
- **Direct evaluation / intermediate cuts / `L30⁻¹` differentials / WHT / cube sums**: Single forward `D(w, 1, 1) ≈ 16,827` gates (`> 4×` budget); every `(a+b)[j]` depends on `≥ 86/128` bits of `(lo0, hi0)`; all tested WHT/differential/cube biases are at noise floor.
- **Refutation (`--action=refute`)**: No fiber-size counterexample (`max_o |D⁻¹(o)| ≈ 15 ≪ 2^58`); proving `¬ High59Unranker 1 1 4096` requires an unconditional `> 33.6n` GF(2) circuit lower bound.
