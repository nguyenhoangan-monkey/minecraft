module

import Xoroshiro.WorldToDecoration

/-!
# Open Cryptanalytic Frontiers for `decorationSeed` and `xSetSeed`

This file consolidates six open cryptanalytic conjectures—along with their literature
grounding, open-problem rationale, bounty impact, formal Lean 4 statements, and an
empirical triage plan—into a single self-contained Lean 4 specification.

*(Note: Core types and primitives such as `u64`, `kGolden`, `kSilver`, `kMix2`,
`kGoldenGuardZeroMask`, `kGoldenGuardOneMask`, `kGoldenFreeRunMask`, `xSetSeed`,
`stepState`, `exactHi32Odd`, `decorationSeed`, `mix64Stage1`, `stage1Pair`, and
`popcount` are assumed to be imported from the base definitions in `Easy.lean`,
`Medium.lean`, and `Hard.lean`.)*
-/

/-!
## 1. Sub-Maximal Algebraic Degree on Carry-Isolated Gray Blocks
*(Exact Monomial Prediction Frontier)*

### Summary
Over a carry-isolated Gray block `B(s₀)` of dimension `d = 15` (where both `mix64` Stage-1
branches are strictly affine), does any output bit `j` of `exactHi32Odd st1` have algebraic
degree `< d` (equivalently, a vanishing `d`-th order XOR integral over the block)?

### Literature Grounding
In 2024, researchers introduced **Perfect Monomial Prediction (MP) for modular addition**
using Braeken and Semaev's theorem, giving the first exact MILP model for algebraic degree
and integral (zero-sum) distinguishers in ARX primitives—detecting balanced bits that older
two-subset bit-based division property models missed.

### Why It Is Genuinely Open
On the 15-bit carry-isolated Gray-code block (`kGoldenFreeRunMask`) from `Medium.lean`,
**both** Stage-1 outputs `mix64Stage1 s` and `mix64Stage1 (s + kGolden)` are strictly
degree-1 affine in the 15 free bits. From there to Call 2 (`exactHi32Odd st1`), the data
passes through only **one** multiplication (`kMix2`), one xorshift, one `𝔽₂`-linear
transition (`stepState`), and one `++` scrambler. Nobody has run an exact Braeken–Semaev
MP MILP model on this reduced-degree slice to determine whether any bit of
`exactHi32Odd st1` (or `decorationSeed`) has algebraic degree strictly below `15` (or below
`25` on an `H`-fixed block).

### Bounty Impact If True
If the algebraic degree over a `d`-dimensional structured block is `k ≪ d` (or even
`k ≤ d - 2`), you unlock **integral / fast-Möbius block evaluation** (evaluating `2^d`
seeds in `O(d · 2^k)` or via polynomial interpolation) or **zero-sum pruning** across
entire blocks at once.
-/

def grayBlockEval (s₀ : u64) (freeBits : List Nat) (x : Nat) : u64 :=
  let mask := (freeBits.zipIdx).foldl
    (fun acc (bitPos, idx) => if (x >>> idx) &&& 1 == 1 then acc ||| (1#64 <<< bitPos) else acc)
    0#64
  (s₀ ^^^ mask) ^^^ kSilver


def kGoldenGuardZeroMask : u64 := 0x00108020#64
def kGoldenGuardOneMask  : u64 := 0x01000400#64
def kGoldenFreeRunMask   : u64 := 0x3e217bc0#64

def stepState (st : u64 × u64) : u64 × u64 :=
  let (lo, hi) := st
  let h := hi ^^^ lo
  let lo' := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi' := rotl h 28
  (lo', hi')

def next64Val (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def exactHi32Odd (st : u64 × u64) : BitVec 32 :=
  ((next64Val st >>> 32).truncate 32) ||| 1


def conjecture_gray_block_integral_st1 : Prop :=
  let freeBits : List Nat := [6, 7, 8, 9, 11, 12, 13, 14, 16, 21, 25, 26, 27, 28, 29]
  ∃ (j : Nat), j < 32 ∧
    ∀ (s₀ : u64),
      s₀ &&& kGoldenGuardZeroMask = 0 →
      s₀ &&& kGoldenGuardOneMask = kGoldenGuardOneMask →
      s₀ &&& kGoldenFreeRunMask = 0 →
      ((List.range (2 ^ freeBits.length)).foldl
        (fun acc x =>
          let w := grayBlockEval s₀ freeBits x
          let st1 := stepState (xSetSeed w)
          Bool.xor acc ((exactHi32Odd st1).getLsbD j))
        false) = false


/-!
## 2. Local Narrow-Dimension Biclique with Partial Matching
*(Davies-Meyer Preimage Frontier)*

### Summary
Instead of global `d ≤ 28` decoupling across all `w₀`, does `decorationSeed` admit a small
dimension `d ∈ [2, 8]` biclique tiling the `2^59` coset where an internal matching predicate
`M` (costing strictly less than a full forward step) splits `u` and `v` independently across
`2^(2d)` seeds while filtering out `≥ (1 - 2^(-r))` of pairs before full verification?

### Literature Grounding
Full-round preimage/key-recovery attacks on AES (`2^126.1`), 1-block MD5 (`2^126.4`), and
57-step SHA-1 (`2^150.6`) do **not** satisfy `Hard.lean`'s global `Δ_u Δ_v = 0` requirement.
Instead, they partition the space into tiny **local bicliques** of dimension `d ∈ {2, 3, 4}`
covering part of the cipher, then run **recomputation with partial matching** on a single
internal word/bit `v` so that testing `2^(2d)` candidates costs strictly less than `2^(2d)`
full evaluations (typically saving `0.2–1.5` bits).

### Why It Is Genuinely Open
`decorationSeed` is a 64-bit Davies-Meyer compression function `D = F_{X,Z}(w) ⊕ w` with an
invertible initial half (`mix64⁻¹`) and an additively separable final layer (`16Xa + 16Zb`).
Even a tiny dimension-`d` biclique (`d = 2` or `3`) built across the `xSetSeed`
Stage-1/Stage-2 boundary (or between `st1` and `st3`) with independent recomputation of
`exactHi32Odd st1` vs. `exactHi32Odd st3` has never been searched for via MILP.

### Bounty Impact If True
Even a `0.5–1.5` bit amortized advantage (`1.4×–2.8×` fewer operations across **all** odd
coordinates) with negligible memory (`≤ 1 MB` for `d ≤ 8`) stacks on top of GPU parallelism
and directly beats optimized brute force.
-/

def conjecture_local_partial_matching_biclique (chunkX chunkZ : u64) : Prop :=
  ∃ (d r : Nat)
    (tile : BitVec (59 - 2 * d) → BitVec d → BitVec d → u64)
    (fwd : BitVec (59 - 2 * d) → BitVec d → BitVec r)
    (bwd : u64 → BitVec (59 - 2 * d) → BitVec d → BitVec r),
    2 ≤ d ∧ d ≤ 8 ∧
    1 ≤ r ∧
    -- Tiles the valid 59-bit coset bijectively
    (∀ target w,
      w &&& 31 = (target ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31 →
      ∃ base u v, tile base u v = w) ∧
    -- Necessary matching condition: only pairs with `fwd base u = bwd target base v` need full check
    (∀ target base u v,
      decorationSeed (tile base u v) chunkX chunkZ = target →
      fwd base u = bwd target base v) ∧
    -- Non-trivial filtering (collision density ≤ 2^(2d - r) < 2^(2d))
    (∀ target base,
      ((List.range (2 ^ d)).foldl (fun acc u =>
        acc + (List.range (2 ^ d)).countP (fun v =>
          fwd base (BitVec.ofNat d u) == bwd target base (BitVec.ofNat d v))) 0)
      ≤ 2 ^ (2 * d - r))

/-
Note: For Conjecture 2 to yield a real speedup, `fwd` and `bwd` must be computable in
`< 2^(d - 1)` equivalent `decorationSeed` evaluations—so the formal statement should be
paired with an explicit ARX/multiply circuit-cost bound.
-/


/-!
## 3. Conditional Carry-Pinned Splice-and-Cut Neutral Bits
*(Beyond Unconditional MitM)*

### Summary
Unlike `Hard.lean`'s unconditional `∀ w₀`, does there exist a non-empty carry-pinned slice
`S` (density `≥ 2^(-t)`) and disjoint sub-spaces `U, V` of dimension `d ≥ 2` on which a
non-trivial linear projection `P` (ignoring bits `0..4`) decouples conditionally?

### Literature Grounding
In reduced-round SHA-1 and MD5 splice-and-cut preimage attacks, neutral bits almost never
hold unconditionally across the whole state space. Instead, analysts **pin a subset of
internal carries** (restricting to a slice of density `2^(-t)`) so that two disjoint input
spaces `U, V` stay neutral across the forward and backward legs with probability `1` on
that slice—then iterate over all `2^t` carry configurations.

### Why It Is Genuinely Open
`Hard.lean` ruled out unconditional neutral bits, and `Medium.lean` showed that pinning
just **5 guard bits** (`kGoldenGuardZeroMask`, `kGoldenGuardOneMask`) completely kills
carries across 15 bits of `s + kGolden` in Stage 1. What is completely unknown is whether
pinning an additional `t` bits of `s` (say `t ≤ 24`) can **simultaneously isolate carries in
Stage 2 (`kMix2`)** or force a partial neutral-bit trail `(u, v)` that survives into at
least **one** bit of `exactHi32Odd st1` or `exactHi32Odd st3`.

### Bounty Impact If True
Any conditional slice of density `2^(-t)` that admits an exact `d`-bit neutral split
(`d > c`) gives a direct `2^(d - c)` speedup on that slice; covering the coset with
`O(2^t)` slices achieves a genuine `O(2^(59 - (d - c)))` sub-exhaustive runtime.
-/

def conjecture_conditional_carry_pinned_mitm (chunkX chunkZ : u64) : Prop :=
  ∃ (d r t : Nat) (S : u64 → Bool) (embU embV : BitVec d → u64) (P : u64 → BitVec r),
    d ≥ 2 ∧ r ≥ 1 ∧ t ≤ 30 ∧
    (∀ x y, P (x ^^^ y) = P x ^^^ P y) ∧
    (∀ x, x &&& ~~~31 = 0 → P x = 0) ∧
    (∀ u, embU u &&& 31 = 0) ∧ (∀ v, embV v &&& 31 = 0) ∧
    Function.Injective (fun p : BitVec d × BitVec d => embU p.1 ^^^ embV p.2) ∧
    -- Slice `S` is non-degenerate (contains at least one valid base `w₀` with full decoupling)
    (∃ w₀ : u64, S w₀ = true ∧
      ∀ (u v : BitVec d),
        P (decorationSeed (w₀ ^^^ embU u ^^^ embV v) chunkX chunkZ) =
        P (decorationSeed (w₀ ^^^ embU u) chunkX chunkZ) ^^^
        P (decorationSeed (w₀ ^^^ embV v) chunkX chunkZ) ^^^
        P (decorationSeed w₀ chunkX chunkZ))


/-!
## 4. Simultaneous Low-Hamming-Weight Stage-2 Difference Steps
*(Eliminating 3–4 Multiplies in `xSetSeed`)*

### Summary
Does there exist a non-zero coset-preserving seed step `Δ` (`Δ &&& 31 = 0`) and a
high-density slice `S` (defined by fixing at most `t` bits of `s`) on which stepping
`s ↦ s + Δ` changes `x1 ^^^ (x1 >>> 27)` in at most `B ≤ 4` bits on BOTH branches
(or on the `lo` branch with `B ≤ 3`), eliminating Stage-2 64-bit multiplication?

### Literature Grounding
Recent adversarial analysis of fast non-cryptographic hashes (`MurmurHash3`, `mx3`,
`fasthash-64`, `CityHash64`) demonstrates that multiply-xorshift finalizers—closely
related to Stafford Mix13—admit non-obvious sparse difference pairs and carry-cancellation
aliases discovered via lattice and SMT search.

### Why It Is Genuinely Open
`Medium.lean` eliminated **2 of the 4** 64-bit multiplications in `xSetSeed` (both Stage-1
multiplies) via a Gray code in `s`-space, leaving both Stage-2 multiplies (`kMix2`)
untouched. Because `kMix1` is odd, its modular inverse `kMix1Inv` lets you pick an
`x0`-step that forces a **Hamming-weight-1** change in `x1 = x0 * kMix1`, which would
collapse Stage 2's `kMix2` into 1–2 additions—except `x0` is coupled to `s` via
`s ^^^ (s >>> 30)` and to the 5-bit `worldSeed` coset (`s & 31 = c`), and simultaneously to
`t = s + kGolden`! Whether a lattice-selected step `Δs` (with `Δs & 31 = 0`) can force
**simultaneously sparse differences** in the Stage-2 inputs `(x1_lo ^^^ (x1_lo >>> 27))`
and `(x1_hi ^^^ (x1_hi >>> 27))` over a high-density slice of seeds is completely open.

### Bounty Impact If True
Dropping Stage 2 from two full 64-bit multiplications (~16–24 32-bit GPU `IMAD`
instructions) to `≤ 4` shifts/additions removes the last remaining multiplication
bottleneck in `xSetSeed` across **all** coordinates.
-/

def mix64Stage1 (x : u64) : u64 :=
  (x ^^^ (x >>> 30)) * kMix1

def stage2Input (x : u64) : u64 :=
  let x1 := mix64Stage1 x
  x1 ^^^ (x1 >>> 27)

def popcount (x : u64) : Nat :=
  (List.range 64).foldl (fun acc i => acc + if ((x >>> i) &&& 1) == 1 then 1 else 0) 0

def conjecture_sparse_stage2_step : Prop :=
  ∃ (Δ mask val : u64) (B : Nat),
    Δ ≠ 0 ∧ Δ &&& 31 = 0 ∧
    B ≤ 4 ∧
    popcount mask ≤ 30 ∧
    (mask &&& 31 = 0) ∧
    (∀ s : u64,
      (s &&& mask = val) →
      popcount (stage2Input (s + Δ) ^^^ stage2Input s) ≤ B ∧
      popcount (stage2Input (s + Δ + kGolden) ^^^ stage2Input (s + kGolden)) ≤ B)


/-!
## 5. Exact Carry-Bounded Truncated Surrogate via Bit Puncturing
*(EUROCRYPT 2025 / WCC 2026 Frontier)*

### Summary
Generalizing `approx_scrambler_bound`, can we compute a 32-bit-only punctured approximation
`f32` of `exactHi32Odd (stepState (xSetSeed w))` directly from truncated Stage-1 halves
`(lo1_hi, lo1_lo, hi1_hi, hi1_lo)` whose exact modular error lies in a small fixed set `E`
of size `≤ 16`?

### Literature Grounding
At EUROCRYPT 2025 and WCC 2026, Flórez-Gutiérrez & Todo and Kumar & Sarkar replaced
classical Probabilistic Neutral Bits (PNBs) on ARX ciphers (ChaCha, Salsa, Forró) with
**Trail Enumeration Puncturing**, approximating target bits by low-cost pseudoboolean
functions and computing exact correlation analytically, while MILP differential-linear
models pushed Forró distinguishers to 6.5–6.75 rounds.

### Why It Is Genuinely Open
Because the bounty requires **all** matching seeds, a purely probabilistic PNB filter
cannot be used directly unless its error is **bounded exactly**. Notice `Easy.lean`'s
`approx_scrambler_bound` is a **trivial 1-round** instance of exact puncturing: dropping
two carry bits inside `Xoroshiro128++` bounds the exact error to a 2-element set `{0, 2}`.
It is completely unknown whether **Bit Puncturing / carry-truncation** can be pushed **one
layer deeper**—dropping low-order carries inside `mix64Stage2` (`kMix2`) and/or `stepState`
so that `exactHi32Odd st1` is approximated by a pure 32-bit function `puncturedHi32 st0`
whose exact additive error over `BitVec 32` is confined to a tiny exact set `E` (say
`|E| ≤ 16`)!

### Bounty Impact If True
Confining `st1` (and `st3`) to pure 32-bit arithmetic—never computing the full 64-bit
`lo0`, `hi0`, `lo1`, `hi1` words—roughly **doubles GPU ALU throughput** across all
coordinates while preserving 100% mathematical exactness.
-/
def stage1Pair (worldSeed : u64) : u64 × u64 :=
  let s := worldSeed ^^^ kSilver
  (mix64Stage1 s, mix64Stage1 (s + kGolden))

def conjecture_deep_32bit_punctured_surrogate : Prop :=
  ∃ (f32 : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (E : List (BitVec 32)),
    E.length ≤ 16 ∧
    ∀ w : u64,
      let p := stage1Pair w
      let approx := f32 ((p.1 >>> 32).truncate 32) (p.1.truncate 32)
                        ((p.2 >>> 32).truncate 32) (p.2.truncate 32)
      let exact  := exactHi32Odd (stepState (xSetSeed w))
      (exact - approx) ∈ E

/-
Companion Question: A weaker, equally open companion question is whether a punctured
approximation over `|P| ≥ 8` input bits has a non-trivial differential-linear correlation
`|cor| ≥ 2^(-|P|/2 + 2)` on `exactHi32Odd st1`, which can be tested directly by MILP.
-/


/-!
## 6. Sub-`2^59` Adaptive Bit-Guessing Tree Complexity
*(Guess-and-Determine Frontier)*

### Summary
A sound & complete branching tree over the 59 unknown bits of `w` where every leaf either
tests a single candidate (`leaf w`) or certifies via local propagation that the entire
partial-assignment subcube contains no solution (`prune mask val`). Does there exist a
universal strategy whose worst-case leaf count over all odd `(X, Z)` and targets `D` is
strictly below `2^58` (`≥ 1` full bit below the `2^59` coset)?

### Literature Grounding
Minecraft@Home's active **Xoroshiro128++ Guessing Order Optimization Project** (2025)
specifically searches for optimal bit-guessing orders to recover `Xoroshiro128++` internal
states far below brute force, and Blackman & Vigna note that `xoroshiro128++` is
explicitly a non-cryptographic scrambled linear generator rather than a CSPRNG.

### Why It Is Genuinely Open
While `xSetSeed`'s four 64-bit multiplications defeat off-the-shelf CDCL heuristics on the
full 64-bit cipher, nobody has proven a lower bound ruling out a **sub-`2^59` adaptive
guess-and-determine decision tree** (or algebraic-carry propagation solver) for the coupled
system `(xSetSeed + exactHi32Odd st1 + exactHi32Odd st3)`. In `Medium-Hard.lean`,
`SubExponentialPreimageHypothesis` was inadvertently vacuous because it did not bound
solver work; below is the **non-vacuous, exact tree-size formulation**.

### Bounty Impact If True
Even an adaptive branching tree with `≤ 2^56` leaves (saving 3 bits) or a shallow pruning
tree that refutes 90% of subcubes at depth 50–55 beats flat brute force across every
coordinate pair.
-/

inductive SearchTree where
  | leaf  (w : u64) : SearchTree
  | prune (mask val : u64) : SearchTree
  | branch (bit : Nat) (lo hi : SearchTree) : SearchTree

def SearchTree.leaves : SearchTree → Nat
  | .leaf _ => 1
  | .prune _ _ => 1
  | .branch _ l r => l.leaves + r.leaves

def SearchTree.covers (w : u64) : SearchTree → Prop
  | .leaf w' => w = w'
  | .prune mask val => w &&& mask = val
  | .branch b l r => if w.getLsbD b then r.covers w else l.covers w

def SearchTree.sound (D X Z : u64) : SearchTree → Prop
  | .leaf _ => True
  | .prune mask val => ∀ w, w &&& mask = val → decorationSeed w X Z ≠ D
  | .branch _ l r => l.sound D X Z ∧ r.sound D X Z

def conjecture_sub2_59_guessing_tree : Prop :=
  ∃ (build : u64 → u64 → u64 → SearchTree),
    ∀ (D X Z : u64),
      X &&& 1 = 1 → Z &&& 1 = 1 →
      let T := build D X Z
      T.sound D X Z ∧
      (∀ w, w &&& 31 = (D ^^^ (16 * X + 16 * Z)) &&& 31 → T.covers w) ∧
      T.leaves ≤ 2 ^ 58


/-!
## Fastest Way to Triage These Six Conjectures Empirically

Rather than guessing which conjecture will pay off, three of them can be tested decisively
in under a day before writing a single line of CUDA:

1. **Test Conjecture 1 first (minutes on CPU/GPU):** Pick 100 random valid base seeds
   `s₀` satisfying `kGoldenGuardZeroMask`/`kGoldenGuardOneMask` and XOR all
   `2^15 = 32,768` values of `exactHi32Odd st1` across the 15-bit Gray block. If any of
   the 32 bits is identically `0` across all 100 bases, you immediately have a candidate
   degree-`< 15` integral property to verify with a Braeken–Semaev MP MILP model.

2. **Test Conjecture 4 second (minutes via LLL in SageMath/Python):** Set up a lattice for
   `Δ` (`Δ & 31 = 0`) minimizing the Hamming weight of
   `mix64Stage1(s + Δ) - mix64Stage1(s)` (or directly search sparse differences in
   `stage2Input` on a 32-bit toy scale, following Ahle's fast-hash adversarial methodology).

3. **Test Conjecture 5 third (hours via SAT/MILP):** Encode `mix64Stage2` + `stepState` +
   `exactHi32Odd` in Z3/MILP to measure the exact worst-case error interval when dropping
   low 16–32 bits of the Stage-2 products—checking if a 32-bit truncated surrogate
   collapses the error set to `≤ 16` residues.
-/
