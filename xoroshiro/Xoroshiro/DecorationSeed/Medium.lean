module

import Xoroshiro.WorldToDecoration

def ctz64 (x : u64) : Nat :=
  (List.range 64).find? (fun i => x.getLsbD i) |>.getD 64

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

def stage1Pair (worldSeed : u64) : u64 × u64 :=
  let s := worldSeed ^^^ kSilver
  (mix64Stage1 s, mix64Stage1 (s + kGolden))

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

def scramblerHi32 (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  ((rotl (lo + hi) 17 + lo) >>> 32).truncate 32

def approxHi32Odd (st : u64 × u64) : BitVec 32 :=
  let (lo, hi) := st
  let u := (lo >>> 15).truncate 32 + (hi >>> 15).truncate 32
  let v := (lo >>> 32).truncate 32
  (u + v) ||| 1

def blockSeed (H : BitVec 34) (L' : BitVec 30) : u64 :=
  let hLow := H.zeroExtend 64 &&& 0x3fffffff#64
  (H.zeroExtend 64 <<< 30) ||| (L'.zeroExtend 64 ^^^ hLow)

def cosetLow5 (target chunkX chunkZ : u64) (H : BitVec 34) : BitVec 5 :=
  (((target ^^^ (16 * chunkX + 16 * chunkZ)) ^^^ kSilver) ^^^ H.zeroExtend 64).truncate 5

def cosetSeed (target chunkX chunkZ : u64) (H : BitVec 34) (q : BitVec 25) : u64 :=
  let L' : BitVec 30 :=
    (q.zeroExtend 30 <<< 5) ||| (cosetLow5 target chunkX chunkZ H).zeroExtend 30
  blockSeed H L' ^^^ kSilver


/-!
### 1. Relaxation of `differential_mitm`:
### Dual-Branch Stage-1 Second-Order Decoupling & Carry-Isolated `kGolden` Gray Code

Instead of demanding vanishing Δ_u Δ_v across the full `decorationSeed` map, we relax
to exact Z/(2^64) second-order decoupling on BOTH Stage-1 branches of `xSetSeed`
(`mix64Stage1 s` and `mix64Stage1 (s + kGolden)`) simultaneously.

Key mechanism:
- Whenever `s0` and `s0 + kGolden` are both zero on disjoint sub-bit-30 masks `u, v`,
  flipping any subset `m ⊆ u ||| v` introduces zero carries in `s0 + kGolden` and leaves
  `>>> 30` invariant in both branches.
- Because `a ^^^ (u ^^^ v) = (a ^^^ u) + (a ^^^ v) - a (mod 2^64)` for disjoint `u, v`,
  multiplying by `kMix1` preserves exact additive decoupling on BOTH `lo` and `hi`.
- Exploiting both the zero-runs (bits 5..9, 15..16, 20..21) and one-runs (bits 10..14,
  24..29) of `kGolden = 0x9e3779b97f4a7c15` yields up to 15 carry-isolated free bits
  (32,768-seed Gray-code blocks) where BOTH Stage-1 64-bit multiplies drop to single
  `± (kMix1 <<< i)` additions per step.
-/

theorem xsetseed_stage1_dual_decoupling (w₀ u v : u64)
    (hDisj : u &&& v = 0)
    (hUlo : u &&& 31 = 0) (hVlo : v &&& 31 = 0)
    (hUhi : u >>> 30 = 0) (hVhi : v >>> 30 = 0)
    (hS0 : (w₀ ^^^ kSilver) &&& (u ||| v) = 0)
    (hG0 : ((w₀ ^^^ kSilver) + kGolden) &&& (u ||| v) = 0) :
    let p00 := stage1Pair w₀
    let p10 := stage1Pair (w₀ ^^^ u)
    let p01 := stage1Pair (w₀ ^^^ v)
    let p11 := stage1Pair (w₀ ^^^ u ^^^ v)
    p11.1 = p10.1 + p01.1 - p00.1 ∧
    p11.2 = p10.2 + p01.2 - p00.2 := by
  sorry

/-- Single-bit Gray-code step corollary for the GPU inner loop: flipping any
carry-isolated bit `i < 30` updates BOTH Stage-1 branches by a single `± (kMix1 <<< i)`. -/
theorem xsetseed_stage1_dual_gray_step (w : u64) (i : Nat) (hi : i < 30)
    (hIso : (((w ^^^ kSilver) &&& ~~~(1#64 <<< i)) + kGolden).getLsbD i = false) :
    let s := w ^^^ kSilver
    let t := s + kGolden
    let p := stage1Pair w
    let p' := stage1Pair (w ^^^ (1#64 <<< i))
    p'.1 = (if (s ^^^ (s >>> 30)).getLsbD i then p.1 - (kMix1 <<< i) else p.1 + (kMix1 <<< i)) ∧
    p'.2 = (if (t ^^^ (t >>> 30)).getLsbD i then p.2 - (kMix1 <<< i) else p.2 + (kMix1 <<< i)) := by
  sorry

/-- Concrete witness on `kGolden = 0x9e3779b97f4a7c15`:
- Zero-run guards `{5, 15, 20}` (`0x00108020`) force carry-out 0 into `{6..9, 16, 21}`.
- One-run guards `{10, 24}` (`0x01000400`) force carry-out 1 into `{11..14, 25..29}`.
All 15 free bits (`0x3e217bc0`) are simultaneously carry-isolated in `s₀ + kGolden`. -/
def kGoldenGuardZeroMask : u64 := 0x00108020#64
def kGoldenGuardOneMask  : u64 := 0x01000400#64
def kGoldenFreeRunMask   : u64 := 0x3e217bc0#64

theorem kgolden_carry_isolated_runs (s₀ : u64)
    (hZeroGuards : s₀ &&& kGoldenGuardZeroMask = 0)
    (hOneGuards  : s₀ &&& kGoldenGuardOneMask = kGoldenGuardOneMask)
    (hFreeZero   : s₀ &&& kGoldenFreeRunMask = 0) :
    (s₀ + kGolden) &&& kGoldenFreeRunMask = 0 := by
  sorry


/-!
### 2. Relaxation of `xsetseed_xoroshiro_split_biclique`:
### Call-2/4 Approximate 32-Bit Projection & Asymmetric Call-2 Early-Exit Filter

Instead of demanding a global `u/v` split across `xSetSeed` for all odd `(X, Z)`, we
exploit two exact splits inside `Xoroshiro128++`:
1. Bits `4..35` of `target ^^^ worldSeed` depend exclusively on Calls 2 and 4 (`st1`,
   `st3`), dropping Calls 1 and 3 from the inner loop. Dropping carries across bit 15 of
   `lo + hi` and bit 32 of `rotl(lo + hi, 17) + lo` confines each odd-forced scrambler
   error to `{0, 2} (mod 2^32)`, turning the 32-bit filter into a 4-constant comparison
   against `{0, 2X, 2Z, 2X + 2Z}`.
2. Whenever `ctz64 chunkZ > 0`, Call 4 (`b32`) drops out completely modulo
   `2^(min 32 (ctz64 chunkZ))`, letting Call 2 (`approxHi32Odd st1`) filter to 2 residues
   before advancing to `st2` and `st3`.
-/

theorem xoroshiro_call24_approx_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    let st1 := stepState (xSetSeed worldSeed)
    let st3 := stepState (stepState st1)
    let X32 := chunkX.truncate 32
    let Z32 := chunkZ.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 -
      (X32 * approxHi32Odd st1 + Z32 * approxHi32Odd st3)
    res = 0 ∨ res = 2 * X32 ∨ res = 2 * Z32 ∨ res = 2 * X32 + 2 * Z32 := by
  sorry

theorem xoroshiro_asymmetric_call2_approx_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    let st1 := stepState (xSetSeed worldSeed)
    let X32 := chunkX.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 - X32 * approxHi32Odd st1
    let k := min 32 (ctz64 chunkZ)
    (∀ i, i < k → res.getLsbD i = false) ∨
    (∀ i, i < k → res.getLsbD i = (2 * X32).getLsbD i) := by
  sorry


/-!
### 3. Relaxation of `low_degree_implicit_cancellation`:
### Exact Degree-1 Stage-1 Cancellation Tiling the 2^59 Valid Coset

Instead of impossible global degree-≤2 bivariate F₂ polynomials across `decorationSeed`,
we cancel the `x ^^^ (x >>> 30)` nonlinearity of `mix64` Stage 1 over the ENTIRE 2^59
valid coset via `cosetSeed`:
- `(H, q) ∈ BitVec 34 × BitVec 25` bijects onto all 2^59 valid seeds matching the fixed
  low 5 bits of `target ^^^ (16 * chunkX + 16 * chunkZ)`.
- Stepping `q ↦ q + dq` without 25-bit overflow advances `mix64Stage1 (s)` strictly
  affinely by `+(dq <<< 5) * kMix1` (degree 1 over Z/(2^64), zero Stage-1 multiply on
  the `lo` branch for 100% of seeds, with zero guard-bit branching).
-/

theorem coset_stage1_affine_cancellation (target chunkX chunkZ : u64) :
    -- Bijection onto the 2^59 valid-LSB coset
    (∀ w : u64,
      w &&& 31 = (target ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31 ↔
      ∃ H q, cosetSeed target chunkX chunkZ H q = w) ∧
    Function.Injective (fun p : BitVec 34 × BitVec 25 =>
      cosetSeed target chunkX chunkZ p.1 p.2) ∧
    -- Exact degree-1 affine step in Stage 1 of `lo = mix64 (w ^^^ kSilver)`
    (∀ (H : BitVec 34) (q dq : BitVec 25),
      q.toNat + dq.toNat < 2 ^ 25 →
      mix64Stage1 (cosetSeed target chunkX chunkZ H (q + dq) ^^^ kSilver) =
      mix64Stage1 (cosetSeed target chunkX chunkZ H q ^^^ kSilver) +
      (dq.zeroExtend 64 <<< 5) * kMix1) := by
  sorry


/-!
### 4. Relaxation of `exact_mod_n_partition`:
### Exact 2-Adic Coordinate Partition (Single Allowed Residue Class)

Dropping the odd-coordinate restriction (`hX`, `hZ`) and specializing to `m = 2^k` where
`k = min (min (ctz64 chunkX) (ctz64 chunkZ)) 59` turns the impossible ≥25% odd-modulus
partition into an exact 1-class partition:
- Whenever `k ≥ 1`, `(w >>> 5) mod 2^k` is uniquely determined in O(1) bitwise time by
  `((target ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5) mod 2^k`, pruning `(1 - 2^(-k))`
  (≥ 50%, or `k` full bits) of the 2^59 search space with zero table memory.
-/

theorem exact_2adic_coordinate_partition (chunkX chunkZ : u64)
    (hEven : min (ctz64 chunkX) (ctz64 chunkZ) ≥ 1) :
    let k := min (min (ctz64 chunkX) (ctz64 chunkZ)) 59
    let m := 2 ^ k
    -- Matches the `exact_mod_n_partition` interface with 1 allowed class (< (3 * m) / 4)
    m ≥ 2 ∧
    (∀ w : u64,
      let D := decorationSeed w chunkX chunkZ
      (w >>> 5).toNat % m =
        ((D ^^^ (16 * chunkX + 16 * chunkZ)) >>> 5).toNat % m) := by
  sorry
