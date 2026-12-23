# Prover Notes: `decoration_seed_whitebox_proof`

## 1. Target Statement
```lean
theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ))
```
Unfolding `DecorationSeedTheorem`, `JohnSeedTheorem`, `DecorationCostClass`, `RecoveryBound`, `HaveToGuessXTimes`, and `ConcreteUFast`, for fixed `chunkX, chunkZ : u64` we must exhibit `N : ℕ` with `0 < N`, `(N : ℝ) ≤ (2 : ℝ) ^ (58 : ℕ)`, a `GuessInversion (decorationObs chunkX chunkZ) (Fin N)`, and a circuit `spec : AffineLUTSpec u64 rs 64` (`rs.prod = N`, `spec.gateCost ≤ 65536`) evaluating `R.reconstruct`.

## 2. Core Mathematical Idea & Proof Architecture
We combine four classical ideas:
1. **2-adic linearization (`Minecraft/Decoration/SeedSpace.lean`)**: Because both multipliers `a, b` produced by `nextLongJ ||| 1` are odd, whenever `2 ^ k ∣ chunkX.toNat` and `2 ^ k ∣ chunkZ.toNat`, multiplying `16 * chunkX` and `16 * chunkZ` by odd `a, b` preserves their bottom `k + 5` bits. Hence
   `((decorationSeed w chunkX chunkZ ^^^ (16 * chunkX + 16 * chunkZ)).toNat) % 2 ^ (k + 5) = w.toNat % 2 ^ (k + 5)`.
   - When `chunkX.getLsbD 0 = false ∧ chunkZ.getLsbD 0 = false`, `k = 1` recovers the bottom **6 bits** of `w` directly, yielding an `N = 2 ^ 58` decoder in `≤ 2` gates (proved completely inline, eliminating the even-even case with zero child subgoals).
   - For arbitrary `(chunkX, chunkZ)`, `k = 0` recovers the bottom **5 bits** of `w`: for `j < 5`, `(decorationSeed w chunkX chunkZ).getLsbD j ^^ (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)) = w.getLsbD j`.
2. **Whitebox GF(2) forward circuit synthesis (`decorationSeed_forward_circuit`)**: The full 64-bit forward function `w ↦ decorationSeed w chunkX chunkZ` fits in `≤ 29,812 ≤ 31,000` GF(2) gates (pure ripple-carry adders + radix-8 constant multiplication), uniformly for all `chunkX, chunkZ`. Thus two forward evaluations fit inside `65,536` gates.
3. **2-evaluation coset-of-4 decoding (`johnSeedTheorem_of_low5_forward_coset`)**: For any `f : u64 → u64` satisfying the low-5-bit recovery identity (parameterized by `flip4 : Bool`), admitting a `≤ 31,000`-gate forward `LUTCircuit 64 64`, and admitting an RREF subspace `(u1, u2) : BitVec 57 × BitVec 57` where every 4-element coset `rrefCoset a u1 u2 = {a, a ^^^ D1, a ^^^ D2, a ^^^ (D1 ^^^ D2)}` has at most 2 preimages of any `o : u64`, a 2-evaluation decoder with `N = 2 ^ 58` guesses (`1` selector bit `sel` + `57` high bits `g'`) recovers 100% of seeds in `≤ 62,685 ≤ 65,536` gates.
4. **RREF 2-dimensional subspace Pigeonhole (proved completely inline)**:
   Define `bvUniv (n : Nat) : Finset (BitVec n) := (Finset.univ : Finset (Fin (2 ^ n))).image BitVec.ofFin`, avoiding any missing `Fintype (BitVec n)` instance.
   - `|bvUniv n| = 2 ^ n` (by injectivity of `BitVec.ofFin`), and every `x : BitVec n` satisfies `x ∈ bvUniv n`.
   - Let `U := bvUniv 57 ×ˢ bvUniv 57`, so `U.card = 2 ^ 57 * 2 ^ 57 = 2 ^ 114`.
   - Let `T := (bvUniv 64).biUnion (fun o => ((bvUniv 64).filter (fun w => f w = o)).powersetCard 3)`.
     By `Finset.card_biUnion_le` and `Finset.card_powersetCard`,
     `T.card ≤ ∑ o ∈ bvUniv 64, ((bvUniv 64).filter (fun w => f w = o)).card.choose 3 < 2 ^ 114 = U.card`.
   - Let `Bad := U.filter (fun p => ∃ a o : u64, 3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card)`.
   - **Key Uniqueness Lemma**: Let `tag (x : u64) : Bool × Bool := (x.getLsbD 5, x.getLsbD 6)`.
     For `rrefD1 u1 = (BitVec.ofNat 64 (1 + 4 * u1.toNat)) <<< 5` and `rrefD2 u2 = (BitVec.ofNat 64 (2 + 4 * u2.toNat)) <<< 5`:
     - `tag 0 = (false, false)`, `tag (rrefD1 u1) = (true, false)`, `tag (rrefD2 u2) = (false, true)`, `tag (rrefD1 u1 ^^^ rrefD2 u2) = (true, true)`.
     - For `j < 57`, `(rrefD1 u1).getLsbD (j + 7) = u1.getLsbD j` and `(rrefD2 u2).getLsbD (j + 7) = u2.getLsbD j`, so both `rrefD1` and `rrefD2` are injective.
     - Suppose `t ⊆ rrefCoset a u1 u2` with `t.card = 3`. Let `e0 = a`, `e1 = a ^^^ D1`, `e2 = a ^^^ D2`, `e3 = a ^^^ (D1 ^^^ D2)`.
       - Because `t ⊆ {e0, e1, e2, e3}` and `t.card = 3`, we must have `(e0 ∈ t ∧ e1 ∈ t) ∨ (e2 ∈ t ∧ e3 ∈ t)` (otherwise `t` misses at least one element of `{e0, e1}` and at least one of `{e2, e3}`, so `t` is contained in a 2-element set, contradicting `t.card = 3`). In either case there exist `x, y ∈ t` with `tag (x ^^^ y) = (true, false)`.
       - For ANY `x, y ∈ rrefCoset a u1 u2`, `x ^^^ y ∈ {0, D1, D2, D1 ^^^ D2}`. Since `tag` takes the 4 distinct values of `Bool × Bool` on these 4 vectors, `tag (x ^^^ y) = (true, false)` forces `x ^^^ y = D1`.
       - Similarly, `(e0 ∈ t ∧ e2 ∈ t) ∨ (e1 ∈ t ∧ e3 ∈ t)` gives `x', y' ∈ t` with `tag (x' ^^^ y') = (false, true)`, and for ANY `x', y' ∈ rrefCoset a u1 u2` with `tag (x' ^^^ y') = (false, true)` we must have `x' ^^^ y' = D2`.
       - Therefore, if `t ⊆ rrefCoset a u1 u2` and `t ⊆ rrefCoset a' u1' u2'` with `t.card = 3`, then `rrefD1 u1 = rrefD1 u1'` and `rrefD2 u2 = rrefD2 u2'`, so `(u1, u2) = (u1', u2')`.
   - For each `p ∈ Bad`, choose `a, o` with `3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card` and choose a 3-element subset `t(p)` via `Finset.exists_subset_card_eq`. Then `t(p) ∈ T` and `p ↦ t(p)` is injective on `Bad` by the Key Uniqueness Lemma.
   - Hence `Bad.card ≤ T.card < U.card`. By `Finset.exists_mem_notMem_of_card_lt_card`, there exists `p ∈ U \ Bad`, yielding `(u1, u2)` with `∀ a o, ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2`.
5. **Isolated Cryptanalytic Crux (`decorationSeed_triple_collision_bound`)**:
   When `chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true`,
   `∑ o ∈ bvUniv 64, ((bvUniv 64).filter (fun w : u64 => decorationSeed w chunkX chunkZ = o)).card.choose 3 < 2 ^ 114`.

## 3. Complete Verification of Inline Even-Even Proof (`[s1]`)
Suppose `hx0 : chunkX.getLsbD 0 = false` and `hz0 : chunkZ.getLsbD 0 = false`.
- Since `x.getLsbD 0 = x.toNat.testBit 0 = decide (x.toNat % 2 = 1)`, `2 ^ 1 ∣ chunkX.toNat` and `2 ^ 1 ∣ chunkZ.toNat`.
- Applying `decorationSeed_xor_mask_toNat_mod` with `k = 1` gives:
  `(decorationSeed w chunkX chunkZ ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 64 = w.toNat % 64`.
- Writing `chunkX.toNat = 2 * x` and `chunkZ.toNat = 2 * z`:
  `(16 * chunkX + 16 * chunkZ).toNat % 64 = (32 * (x + z)) % 64 = 32 * ((x + z) % 2)`.
  Since `x % 2 = 1 ↔ chunkX.getLsbD 1 = true` and `z % 2 = 1 ↔ chunkZ.getLsbD 1 = true`, for every `j < 6`:
  `(16 * chunkX + 16 * chunkZ).getLsbD j = (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1))`.
- Defining `candidate6 o g := ((o ^^^ (16 * chunkX + 16 * chunkZ)) &&& 63#64) ||| (BitVec.ofNat 64 g <<< 6)`:
  - `candidate6 (decorationSeed w chunkX chunkZ) (w.toNat / 64) = w` (exact analog of `decorationCandidate_world` in `Naive.lean`).
  - `(candidate6 o g).getLsbD j = if j < 6 then o.getLsbD j ^^ (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)) else g.testBit (j - 6)` for all `j < 64`.
  - Using `rs = [2 ^ 58]` (`digitWidth [2 ^ 58] = 58`), `wiring6` (cost `0`) composed with `notInto (5 : Fin 64)` when `chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1 = true` (cost `2 ≤ 65536`) or `wiring6` directly otherwise (cost `0 ≤ 65536`) implements `fun o (g : Fin (2 ^ 58)) => candidate6 o g.val`.
  - This yields `ConcreteUFast u64 65536 (2 ^ 58) 64`, `HaveToGuessXTimes`, `RecoveryBound` with `N = 2 ^ 58`, and `DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ))`.

## 4. Exact Subgoal List (3 Independent Subgoals, Zero Chaining)
1. `decorationSeed_forward_circuit` (`[s2]`)
2. `johnSeedTheorem_of_low5_forward_coset` (`[s3]`, generalized cleanly over `f : u64 → u64` and `flip4 : Bool`)
3. `decorationSeed_triple_collision_bound` (`[s5]`, `[CRUX]`)
