# Salvaged Lossless Normalization & Prior Findings: `mixed_parity_high59_unranker`

> **Status**: Forked cleanly from frozen backup `runs/Slop` after retiring the lossy Strategy A decomposition (`mixed_parity_exists_low_weight_odd_shift` / `mixed_parity_low_weight_coset_selector`).
> **Directive**: **Do NOT re-derive Strategy A (per-coset low-weight XOR pairing with `rs = [2^58]` and fixed XOR partners `w ⊕ Δ_L`).** Strategy A is a lossy one-way over-commitment that throws away mixed-radix `rs`, non-XOR pairings, and algebraic inversion structure while creating an unprovable 2-collision wall across all `2^119` mixed-parity chunk pairs.

---

## 1. Salvaged Kernel-Verified Lossless Normalization (`hnorm_anf`)

The following definitions and proof were kernel-verified (0 `sorry`) in frozen `runs/Slop/nodes/mixed_parity_high59_unranker/proof_scaffold.lean`. Reuse them directly instead of re-proving `signExtend` removal or `BitVec 60` truncation.

What `hnorm_anf` establishes (100% lossless):
1. Unfolds `StateM` in `decorationSeed` / `nextLongJ` and eliminates `signExtend 64`:
   `((hi32.signExtend 64 <<< 32) + lo32.signExtend 64) = ((hi32 - if lo32[31] then 1 else 0) <<< 32) ||| lo32`.
2. Strips the 4 dead top bits of `chunkX`, `chunkZ`, `a`, `b` into `BitVec 60` (since `16 * 2^60 ≡ 0 mod 2^64`).
3. Establishes the exact mixed-parity 5-bit coset bijection:
   `(mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5`.

### Verified Lean 4 Definitions
```lean
def mixedParityXoroOut (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def mixedParityXoroStep (st : u64 × u64) : u64 × u64 :=
  let h := st.2 ^^^ st.1
  (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

def mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 :=
  let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32
  (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64

def mixedParityNormMultipliers (w : u64) : u64 × u64 :=
  let s0 := xSetSeed w
  let r1 := mixedParityXoroOut s0
  let s1 := mixedParityXoroStep s0
  let r2 := mixedParityXoroOut s1
  let s2 := mixedParityXoroStep s1
  let r3 := mixedParityXoroOut s2
  let s3 := mixedParityXoroStep s2
  let r4 := mixedParityXoroOut s3
  let a := mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1
  let b := mixedParityNextLongJNorm (r3.extractLsb' 32 32) (r4.extractLsb' 32 32) ||| 1
  (a, b)

def mixedParityNormSeed (w : u64) (cX cZ : BitVec 60) : u64 :=
  let (a, b) := mixedParityNormMultipliers w
  ((16 : u64) * cX.setWidth 64 * (a.setWidth 60).setWidth 64 +
    (16 : u64) * cZ.setWidth 64 * (b.setWidth 60).setWidth 64) ^^^ w
```

### Verified Lean 4 Proof (`hnorm_anf`)
See `runs/Slop/nodes/mixed_parity_high59_unranker/proof_scaffold.lean` lines 69–238 for the complete drop-in 0-`sorry` proof of:
```lean
let cX : BitVec 60 := chunkX.setWidth 60
let cZ : BitVec 60 := chunkZ.setWidth 60
have hnorm_anf :
    (∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ) ∧
    (∀ w : u64, (mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5) ∧
    (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true
```

---

## 2. Summary of Ruled-Out Routes (From Frozen `runs/Slop`)
Full empirical logs and scripts live in `runs/Slop/nodes/mixed_parity_high59_unranker/findings.md` and `scratch/`:
- **Strategy A (per-coset low-weight XOR pairing)**: Retired. Forces `rs = [2^58]` and fixed XOR partner `w ⊕ Δ_L`, creating two simultaneous unprovable walls (global 2-collision absence across `2^119` chunks + 3,936-gate 1-bit separator).
- **Direct forward/inverse evaluation of `mix64` / `xSetSeed`**: Single `mix64` costs `~3,600–5,440` gates, `xSetSeed` costs `~7,200–10,880` gates (`> 4094`), and every bit of `a(w)` depends on all 64 bits of both `lo` and `hi`.
- **Black-box counting / `L30⁻¹` differentials / `+ kGolden` differential image / mod-3 / 2-bit tetrahedra / 16-bit ANF sparsity**: All empirically at random noise floor or blocked by `nextLongJ`'s `>>> 32` truncation.
- **Refutation (`--action=refute`)**: No fiber-size counterexample (`max_o |D⁻¹(o)| ≈ 20 ≪ 2^58`); proving `¬ High59Unranker 1 0 4094` requires an unconditional `> 33.5n` GF(2) circuit lower bound.
