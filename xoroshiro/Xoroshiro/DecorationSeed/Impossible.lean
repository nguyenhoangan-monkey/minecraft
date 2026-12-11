module

import Xoroshiro.WorldToDecoration

def abPair (worldSeed : u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' (xSetSeed worldSeed)

def popcount (x : u64) : Nat :=
  (List.range 64).foldl (fun acc i => acc + if ((x >>> i) &&& 1) == 1 then 1 else 0) 0

def evalMonomial (mask x : u64) : Bool :=
  (x &&& mask) == mask


theorem differential_mitm (chunkX chunkZ : u64)
    (hX : chunkX &&& 1 = 1) (hZ : chunkZ &&& 1 = 1) :
    ∃ (d c r : Nat) (embU embV : BitVec d → u64) (P : u64 → BitVec r)
      (disambig : u64 → BitVec d → BitVec c),
      -- Fits in RTX 4090 24 GB VRAM (d ≤ 28) and guarantees a ≥ (d - c) ≥ 1 bit speedup
      d ≥ 2 ∧ d ≤ 28 ∧ c < d ∧ r ≥ d - c ∧
      -- P is F₂-linear (cheap bitmask matrix, no oracle) and ignores the trivially leaked low 5 bits
      (∀ x y, P (x ^^^ y) = P x ^^^ P y) ∧
      (∀ x, x &&& ~~~31 = 0 → P x = 0) ∧
      -- embU and embV are F₂-linear subspaces so their 2^(2d) cosets tile the 2^59 search space
      (∀ u₁ u₂, embU (u₁ ^^^ u₂) = embU u₁ ^^^ embU u₂) ∧
      (∀ v₁ v₂, embV (v₁ ^^^ v₂) = embV v₁ ^^^ embV v₂) ∧
      (∀ u, embU u &&& 31 = 0) ∧
      (∀ v, embV v &&& 31 = 0) ∧
      Function.Injective (fun p : BitVec d × BitVec d => embU p.1 ^^^ embV p.2) ∧
      -- Bounded collisions: at most 2^c values of u share any table key P(f(w₀ ⊕ u))
      (∀ w₀, Function.Injective (fun u =>
        (P (decorationSeed (w₀ ^^^ embU u) chunkX chunkZ), disambig w₀ u))) ∧
      -- Global second-order decoupling (Δ_u Δ_v P = 0)
      (∀ (w₀ : u64) (u v : BitVec d),
        P (decorationSeed (w₀ ^^^ embU u ^^^ embV v) chunkX chunkZ) =
        P (decorationSeed (w₀ ^^^ embU u) chunkX chunkZ) ^^^
        P (decorationSeed (w₀ ^^^ embV v) chunkX chunkZ) ^^^
        P (decorationSeed w₀ chunkX chunkZ)) := by
  sorry


theorem xsetseed_xoroshiro_split_biclique :
    ∃ (d c k : Nat) (embU embV : BitVec d → u64)
      (disambig : u64 → u64 → u64 → BitVec d → BitVec c),
      -- VRAM-feasible (d ≤ 28), strict ≥ (d - c) bit speedup, safe bit window (4 + k ≤ 62)
      d ≥ 2 ∧ d ≤ 28 ∧ c < d ∧ k ≥ 1 ∧ k + d ≤ 60 ∧
      -- embU and embV are F₂-linear subspaces tiling the 2^59 search space
      (∀ u₁ u₂, embU (u₁ ^^^ u₂) = embU u₁ ^^^ embU u₂) ∧
      (∀ v₁ v₂, embV (v₁ ^^^ v₂) = embV v₁ ^^^ embV v₂) ∧
      (∀ u, embU u &&& 31 = 0) ∧
      -- v does not alter bits 0 .. (4 + k - 1) of w, so (D ^^^ w) mod 2^(4+k) depends only on u
      (∀ v, embV v &&& (((1 : u64) <<< (4 + k)) - 1) = 0) ∧
      Function.Injective (fun p : BitVec d × BitVec d => embU p.1 ^^^ embV p.2) ∧
      let maskK : u64 := ((1 : u64) <<< k) - 1
      -- Bounded collisions (≤ 2^c matching v per u) for every odd (chunkX, chunkZ) simultaneously
      (∀ (chunkX chunkZ w₀ : u64), chunkX &&& 1 = 1 → chunkZ &&& 1 = 1 →
        Function.Injective (fun v =>
          ((chunkX * ((abPair (w₀ ^^^ embV v)).1 - (abPair w₀).1) +
            chunkZ * ((abPair (w₀ ^^^ embV v)).2 - (abPair w₀).2)) &&& maskK,
           disambig chunkX chunkZ w₀ v))) ∧
      -- Generalized additive decoupling: Δ_u Δ_v a ≡ 0 and Δ_u Δ_v b ≡ 0 (mod 2^k)
      (∀ (w₀ : u64) (u v : BitVec d),
        (((abPair (w₀ ^^^ embU u ^^^ embV v)).1 -
          (abPair (w₀ ^^^ embU u)).1 -
          (abPair (w₀ ^^^ embV v)).1 +
          (abPair w₀).1) &&& maskK = 0) ∧
        (((abPair (w₀ ^^^ embU u ^^^ embV v)).2 -
          (abPair (w₀ ^^^ embU u)).2 -
          (abPair (w₀ ^^^ embV v)).2 +
          (abPair w₀).2) &&& maskK = 0)) := by
  sorry


def evalBiANF (p : List (u64 × u64)) (w D : u64) : Bool :=
  p.foldl (fun acc (mw, mD) => xor acc (evalMonomial mw w && evalMonomial mD D)) false

theorem low_degree_implicit_cancellation (chunkX chunkZ : u64)
    (hX : chunkX &&& 1 = 1) (hZ : chunkZ &&& 1 = 1) :
    ∃ (s : Nat) (ps : List (List (u64 × u64))) (idx : u64 → u64 → BitVec (59 - s)),
      -- At least 1-bit pruning (≤ 2^(59 - s) survivors) from a compact system (≤ 1 GB total,
      -- any degree in D allowed since D is known at solve time)
      s ≥ 1 ∧ s ≤ 59 ∧
      ps.length ≥ 1 ∧ ps.length ≤ 64 ∧
      (∀ p ∈ ps, p.length ≤ 1048576) ∧
      -- Degree ≤ 2 in the upper 59 bits of w (Gaussian elimination / Dickson / Dinur regime)
      (∀ p ∈ ps, ∀ mw mD, (mw, mD) ∈ p →
        mw &&& 31 = 0 ∧ popcount mw ≤ 2) ∧
      -- Universal exact cancellation across the final `^^^ worldSeed`
      (∀ p ∈ ps, ∀ w : u64,
        evalBiANF p w (decorationSeed w chunkX chunkZ) = false) ∧
      -- For every target D, the common zero set in the 59-bit valid coset has size ≤ 2^(59 - s)
      (∀ (D w₁ w₂ : u64),
        (w₁ &&& 31 = (D ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31) →
        (w₂ &&& 31 = (D ^^^ (16 * chunkX + 16 * chunkZ)) &&& 31) →
        (∀ p ∈ ps, evalBiANF p w₁ D = false) →
        (∀ p ∈ ps, evalBiANF p w₂ D = false) →
        idx D w₁ = idx D w₂ → w₁ = w₂) := by
  sorry


theorem exact_mod_n_partition (chunkX chunkZ : u64)
    (hX : chunkX &&& 1 = 1) (hZ : chunkZ &&& 1 = 1) :
    ∃ (m : Nat) (compress : Nat → Nat → Nat),
      -- Any small modulus (covers BOTH 2-adic leakage on bits 5..20 and odd moduli ≤ 65537)
      m ≥ 2 ∧ m ≤ 65537 ∧
      -- Every residue of D mod (32 * m) restricts (w >>> 5) mod m to ≤ (3 * m) / 4 classes
      -- (prunes ≥ 25% of the 59-bit space -> ≥ 0.415 bit score drop with O(1) lookup)
      (∀ rD r, compress rD r < (3 * m) / 4) ∧
      (∀ w₁ w₂ : u64,
        (decorationSeed w₁ chunkX chunkZ).toNat % (32 * m) =
        (decorationSeed w₂ chunkX chunkZ).toNat % (32 * m) →
        compress ((decorationSeed w₁ chunkX chunkZ).toNat % (32 * m)) ((w₁ >>> 5).toNat % m) =
        compress ((decorationSeed w₂ chunkX chunkZ).toNat % (32 * m)) ((w₂ >>> 5).toNat % m) →
        (w₁ >>> 5).toNat % m = (w₂ >>> 5).toNat % m) := by
  sorry
