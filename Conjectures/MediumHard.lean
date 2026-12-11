module

import Minecraft.Reference


/-!
### 1. Refinement of `xoroshiro_call24_approx_filter` & Relaxation of `xoroshiro_guess_and_determine`:
### Exact Call-2/4 32-Bit Low-Half Projection, Sharpened Asymmetric Call-2 Exit & Fused `L²` Jump

Instead of solving the underdetermined 128-bit `(lo₀, hi₀)` state space (where `≈ 2^64` states
match `target` and only `≈ 1` lies on the `xSetSeed` manifold) or dropping carries inside the
`++` scrambler (which widens the filter to 4 residues `{0, 2X, 2Z, 2X + 2Z}`), we exploit three
exact identities inside `nextLongJ` and `From2NextLongs`:
1. `lo32.signExtend 64` leaves bits `0..31` untouched, so bits `4..35` of `target ^^^ worldSeed`
   match `X32 * exactHi32Odd st1 + Z32 * exactHi32Odd st3` identically over `BitVec 32`—a single
   exact residue that skips Calls 1 and 3 (`r0`, `r2`), sign extension, and 64-bit multiplies
   for `1 - 2^(-27)` (99.99999925%) of candidates.
2. Because `exactHi32Odd st3` is forced odd (`exactHi32Odd st3 - 1` is even), subtracting `Z32`
   makes `Z32 * (exactHi32Odd st3 - 1)` vanish modulo `2^(min 32 (ctz64 chunkZ + 1))`, yielding
   an exact 1-residue filter on `st1` alone (1 bit sharper than `ctz64 chunkZ`) before stepping
   to `st2` and `st3`.
3. Because `stepState` is `GF(2)`-linear, `st3 = stepState (stepState st1)` fuses directly into
   a single 2-step linear map `stepState2` without materializing Call 3's output `r2`.
-/

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

def stepState2 (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let t1 := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let t2 := rotl h 28
  let h2 := t2 ^^^ t1
  (rotl t1 49 ^^^ h2 ^^^ (h2 <<< 21), rotl h2 28)

def next64Val (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def exactHi32Odd (st : u64 × u64) : BitVec 32 :=
  ((next64Val st >>> 32).truncate 32) ||| 1

theorem xoroshiro_call24_exact_mod32_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    let st1 := stepState (xSetSeed worldSeed)
    let st3 := stepState2 st1
    let X32 := chunkX.truncate 32
    let Z32 := chunkZ.truncate 32
    ((target ^^^ worldSeed) >>> 4).truncate 32 =
      X32 * exactHi32Odd st1 + Z32 * exactHi32Odd st3 := by
  sorry

theorem xoroshiro_asymmetric_call2_exact_filter (worldSeed chunkX chunkZ target : u64)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    let st1 := stepState (xSetSeed worldSeed)
    let X32 := chunkX.truncate 32
    let Z32 := chunkZ.truncate 32
    let res := ((target ^^^ worldSeed) >>> 4).truncate 32 - Z32 - X32 * exactHi32Odd st1
    let k := min 32 (chunkZ.ctz.toNat + 1)
    ∀ i, i < k → res.getLsbD i = false := by
  sorry

theorem xoroshiro_step2_gf2_linear (st a b : u64 × u64) :
    stepState (stepState st) = stepState2 st ∧
    stepState2 (a.1 ^^^ b.1, a.2 ^^^ b.2) =
      ((stepState2 a).1 ^^^ (stepState2 b).1, (stepState2 a).2 ^^^ (stepState2 b).2) := by
  sorry


/-!
### 2. Relaxation of `splice_and_cut_mitm`:
### Exact Disjoint-Support Neutral-Bit Split Across the Davies-Meyer Loop

In symmetric preimage cryptanalysis (Bao et al. / Schrottenloher–Stevens), Splice-and-Cut MITM
splits a Davies-Meyer loop `D = F(w) ^^^ w` using two independent neutral-bit spaces `U, V`.
Because `x ^^^ (u ^^^ v) = (x ^^^ u) + (x ^^^ v) - x (mod 2^64)` holds identically for all `x`
whenever `u &&& v = 0`, setting `x := target ^^^ w₀` decouples `decorationSeed (w₀ ^^^ u ^^^ v)`
into a pure `u`-term and a pure `v`-term whenever `u` is neutral for `b` and `v` is neutral
for `a`—reducing verification over `U × V` to `O(|U| + |V|)` meet-in-the-middle matching.
(The cryptanalytic barrier is constructing large `(U, V)` surviving the `s ↦ (mix64 s, mix64 (s + kGolden))`
fork before `lo₀ + hi₀`.)
-/

def evalAB (w : u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)).run' (xSetSeed w)

theorem davies_meyer_disjoint_mitm_split (w₀ u v chunkX chunkZ target : u64)
    (hDisj : u &&& v = 0)
    (hNeutA : (evalAB (w₀ ^^^ u ^^^ v)).1 = (evalAB (w₀ ^^^ u)).1)
    (hNeutB : (evalAB (w₀ ^^^ u ^^^ v)).2 = (evalAB (w₀ ^^^ v)).2) :
    decorationSeed (w₀ ^^^ u ^^^ v) chunkX chunkZ = target ↔
      (16 * chunkX * (evalAB (w₀ ^^^ u)).1 - (target ^^^ (w₀ ^^^ u))) +
      (16 * chunkZ * (evalAB (w₀ ^^^ v)).2 - (target ^^^ (w₀ ^^^ v))) +
      (target ^^^ w₀) = 0 := by
  sorry


/-!
### 3. Relaxation of `xoroshiro_state_inversion`:
### Bijective `mix64⁻¹` Root Re-Anchoring & Exact `xSetSeed` Manifold Characterization

Because `mix64` (Stafford Mix13) composes three exact bijections on `u64`, `mix64Inv` inverts
it in 3 shift-XOR chains and 2 odd modular multiplications:
- Re-anchoring the search at `lo₀` eliminates both multiplications on the `lo` branch and lets
  structured bit-masks sweep `lo₀` directly inside the `From2NextLongs` state.
- Any 128-bit `From2NextLongs` state `(lo, hi)` recovered by an output solver originates from a
  valid 64-bit `worldSeed` if and only if it lies on the 1-parameter manifold
  `mix64Inv hi = mix64Inv lo + kGolden`.
-/

def kMix1Inv : u64 := 0x96de1b173f119089#64
def kMix2Inv : u64 := 0x319642b2d24d8ec3#64

def mix64Inv (y : u64) : u64 :=
  let y := y ^^^ (y >>> 31) ^^^ (y >>> 62)
  let y := y * kMix2Inv
  let y := y ^^^ (y >>> 27) ^^^ (y >>> 54)
  let y := y * kMix1Inv
  y ^^^ (y >>> 30) ^^^ (y >>> 60)

theorem mix64_bijective_reanchor (s lo hi : u64) :
    mix64Inv (mix64 s) = s ∧
    mix64 (mix64Inv lo) = lo ∧
    (xSetSeed (mix64Inv lo ^^^ kSilver) = (lo, hi) ↔
      mix64Inv hi = mix64Inv lo + kGolden) := by
  sorry


/-!
### 4. Relaxation of `lattice_2d_coord_recovery`:
### Odd-Coordinate Affine Elimination Between `st1` and `st3` Over `BitVec 32`

Standard 2D lattice reduction (Gauss/LLL) solves `aX + bZ ≡ D ^^^ w (mod 2^64)` for *small
unknown* `(X, Z)`, whereas here `(X, Z)` are known and `(a, b, w)` are full 64-bit unknowns.
In the known-coordinate regime, whenever `chunkX` is odd, `X32` is a unit in `Z/(2^32)` with
precomputed inverse `X32Inv`, collapsing the bivariate `(a_lo, b_lo)` target relation into an
explicit affine expression for `exactHi32Odd st1` in terms of `exactHi32Odd st3` (and
symmetrically when `chunkZ` is odd).
-/

theorem odd_coord_affine_elimination (worldSeed chunkX chunkZ target : u64)
    (X32Inv : BitVec 32)
    (hInv : chunkX.truncate 32 * X32Inv = 1)
    (h : decorationSeed worldSeed chunkX chunkZ = target) :
    let st1 := stepState (xSetSeed worldSeed)
    let st3 := stepState2 st1
    exactHi32Odd st1 =
      X32Inv * (((target ^^^ worldSeed) >>> 4).truncate 32 -
        chunkZ.truncate 32 * exactHi32Odd st3) := by
  sorry


/-!
### 5. Obstruction Theorem for `higher_order_2adic_partition`:
### Mod-`2^6` Tightness Beyond `k = 5 + min(v₂(X), v₂(Z))`

`exact_2adic_coordinate_partition` is 2-adically tight: whenever `chunkX` or `chunkZ` is odd
(`min (ctz64 chunkX) (ctz64 chunkZ) = 0`), no mod-`2^6` function of `decorationSeed` can
uniquely recover bit 5 of `worldSeed`. Right shifts in `mix64` (`>>> 30`, `>>> 27`, `>>> 31`)
and wrap-around rotation in `rotl (lo + hi) 17` inject MSB entropy into bit 1 of `a(w)` and
`b(w)`, breaking 2-adic 1-Lipschitzness (T-function / S-function structure) at bit 5.
-/

theorem two_adic_mod64_tightness_obstruction (chunkX chunkZ : u64)
    (hOdd : min (chunkX.ctz.toNat) (chunkZ.ctz.toNat) = 0) :
    ¬ ∃ (f : BitVec 6 → BitVec 1),
      ∀ w : u64,
        f ((decorationSeed w chunkX chunkZ).truncate 6) = (w >>> 5).truncate 1 := by
  sorry


/-!
### 6. Asymptotic Hypothesis & Resource Barrier (`sub_2_59_preimage` / `hellman_tmto`):
### Scaled `n`-Bit CDCL/MILP Exponent Test & Multi-Coordinate Function-Family Cardinality

1. Under the competition's bounded coordinate domain `|chunkX|, |chunkZ| ≤ 1_875_000`, the
   target spans `(2 * 1_875_000 + 1)^2 = 14_062_507_500_001` distinct 59-bit-effective functions,
   defeating per-coordinate Hellman/Rainbow TMTO precomputation under the 24 GB storage cap
   (and TMTO only offers probabilistic coverage rather than guaranteed all-solutions recovery).
2. To test whether bit-level CDCL/SAT guessing orders or MILP neutral-bit models beat brute
   force asymptotically despite `xSetSeed`'s four 64-bit multiplications, we scale the cipher
   to word size `n ∈ {16, 20, 24, 28, 32}` (`decorationSeedN n`) and test whether worst-case
   exact-preimage runtime scales as `O(2^(α * n))` with `α < 1`.
-/

def maxCoordAbs : Nat := 1_875_000
def coordFamilySize : Nat := (2 * maxCoordAbs + 1) ^ 2

axiom decorationSeedN (n : Nat) (w X Z : BitVec n) : BitVec n

def SubExponentialPreimageHypothesis : Prop :=
  ∃ (α : Rat) (solve : (n : Nat) → BitVec n → BitVec n → BitVec n → List (BitVec n)),
    α < 1 ∧
    ∀ (n : Nat) (D X Z : BitVec n),
      ∀ w, w ∈ solve n D X Z ↔ decorationSeedN n w X Z = D
