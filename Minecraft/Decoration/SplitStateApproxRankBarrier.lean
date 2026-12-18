module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
public import Minecraft.Reference

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Approximate-rank lower bounds from rectangle counts

The world seed is split into a fixed low part, a row index `h` and a column index `l`, and
`decorationSeedBitMatrix` records bit `j` of the decoration seed in each cell. This file reduces
a lower bound on the `1/3`-approximate rank of such a 0/1 matrix to a single explicit inequality:
the number of signed rectangles `T = Σ_{l,l'} (Σ_h S h l * S h l')²` of the sign matrix
`S = 2A - 1` is at most `7 m n (m + n)`, about seven times its value for a random matrix.

The argument is the trace-norm duality of Lee–Shraibman (*An approximation algorithm for
approximation rank*, arXiv:0809.2093), written with plain finite sums instead of
singular values. If `B` is a `1/3`-approximant of `A`, then `C = 2B - 1` correlates strongly with
`S`, but the rows of `C` lie in a space of dimension at most `rank B + 1`. Two Cauchy–Schwarz
steps through an orthonormal frame of that space bound the correlation by `T`, so a small `T`
forces `rank B` to be large.
-/

@[expose] public def splitWorldSeed (k hBits lBits : Nat) (lowBits : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : u64 :=
  (lowBits &&& ((1#64 <<< (5 + k)) - 1#64)) |||
  (BitVec.ofNat 64 l.val <<< (5 + k)) |||
  (BitVec.ofNat 64 h.val <<< (5 + k + lBits))

@[expose] public def decorationSeedBitMatrix (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64) :
    Matrix (Fin (2 ^ hBits)) (Fin (2 ^ lBits)) ℝ :=
  fun h l =>
    if (decorationSeed (splitWorldSeed k hBits lBits lowBits h l) chunkX chunkZ).getLsbD j
    then 1 else 0

public noncomputable def approxRank {M N : Nat} (A : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ) : Nat :=
  sInf { r : Nat | ∃ B : Matrix (Fin M) (Fin N) ℝ, B.rank ≤ r ∧ ∀ i j, |A i j - B i j| ≤ ε }

open Module

public theorem decorationSeedBitMatrix_eq_zero_or_one (k hBits lBits j : Nat)
    (lowBits chunkX chunkZ : u64) (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l = 0 ∨
      decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l = 1 := by
  unfold decorationSeedBitMatrix
  split_ifs <;> simp

/-- The infimum defining `approxRank` is attained: `A` itself is an `ε`-approximant, so the set
of admissible ranks is nonempty and contains its least element. -/
theorem exists_rank_le_approxRank {M N : Nat} (A : Matrix (Fin M) (Fin N) ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ B : Matrix (Fin M) (Fin N) ℝ, B.rank ≤ approxRank A ε ∧ ∀ i j, |A i j - B i j| ≤ ε :=
  Nat.sInf_mem (s := { r : Nat | ∃ B : Matrix (Fin M) (Fin N) ℝ,
    B.rank ≤ r ∧ ∀ i j, |A i j - B i j| ≤ ε }) ⟨A.rank, A, le_rfl, fun i j => by simpa using hε⟩

/-! ### An orthonormal frame for the rows of `2B - 1` -/

/-- Every subspace `W` of `Fin n → ℝ` has a family of `finrank W` vectors, orthonormal for the dot
product, in which every vector of `W` expands. This is Mathlib's orthonormal basis of `W`, read
through the identification of `Fin n → ℝ` with Euclidean space. -/
theorem exists_dotProduct_orthonormal_expansion {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ v : Fin (finrank ℝ W) → Fin n → ℝ,
      (∀ t t', v t ⬝ᵥ v t' = if t = t' then 1 else 0) ∧
      ∀ x ∈ W, x = ∑ t, (x ⬝ᵥ v t) • v t := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.symm.toLinearMap
  let b := (stdOrthonormalBasis ℝ W').reindex (finCongr (e.symm.finrank_map_eq W))
  have hinner : ∀ x y : W', inner ℝ x y = (y : EuclideanSpace ℝ (Fin n)).ofLp ⬝ᵥ
      (x : EuclideanSpace ℝ (Fin n)).ofLp := by
    intro x y
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  refine ⟨fun t => (b t : EuclideanSpace ℝ (Fin n)).ofLp, fun t t' => ?_, fun x hx => ?_⟩
  · rw [← hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : t = t' <;> simp [h, Ne.symm]
  · let x' : W' := ⟨e.symm x, Submodule.mem_map_of_mem hx⟩
    have h := congrArg (fun y : W' => (y : EuclideanSpace ℝ (Fin n)).ofLp) (b.sum_repr' x')
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      hinner] at h
    exact h.symm

/-- The rows of `2B - 1` lie in `span(rows of B) ⊔ span{1}`, so they expand in an orthonormal
frame of at most `rank B + 1` vectors. The `+ 1` pays for the all-ones vector. -/
theorem exists_orthonormal_frame_two_mul_sub_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ d : ℕ, d ≤ B.rank + 1 ∧ ∃ v : Fin d → Fin n → ℝ,
      (∀ t t', ∑ l, v t l * v t' l = if t = t' then 1 else 0) ∧
      ∀ i l, 2 * B i l - 1 = ∑ t, (∑ l', (2 * B i l' - 1) * v t l') * v t l := by
  let W : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (Set.range B.row) ⊔ Submodule.span ℝ {fun _ => (1 : ℝ)}
  have hW : finrank ℝ W ≤ B.rank + 1 := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    rw [Matrix.finrank_span_range_row]
    gcongr
    refine (finrank_span_le_card _).trans ?_
    simp
  have hrow : ∀ i, (fun l => 2 * B i l - 1) ∈ W := by
    intro i
    have h1 : (2 : ℝ) • B.row i ∈ W :=
      Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h2 : (fun _ => (1 : ℝ)) ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span rfl)
    convert Submodule.sub_mem _ h1 h2 using 1
    funext l
    simp [Matrix.row]
  obtain ⟨v, hv, hexp⟩ := exists_dotProduct_orthonormal_expansion W
  refine ⟨_, hW, v, hv, fun i l => ?_⟩
  have h := congrFun (hexp _ (hrow i)) l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct] at h
  exact h

/-! ### Two Cauchy–Schwarz steps through the frame -/

/-- Reordering four nested finite sums. -/
theorem sum_comm₄ {a b c e : ℕ} (F : Fin a → Fin b → Fin c → Fin e → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ z, ∑ w, ∑ x, ∑ y, F x y z w := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ x, ∑ z, ∑ y, ∑ w, F x y z w :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ w, ∑ y, F x y z w :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, F x y z w := Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ y, F x y z w :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm

/-- If `c` expands in the frame `v`, its dot product with any `s` can be computed from frame
coordinates alone: `⟨s, c⟩ = Σ_t ⟨c, v_t⟩ ⟨s, v_t⟩`. -/
theorem dotProduct_eq_sum_frame_coords {n d : ℕ} (v : Fin d → Fin n → ℝ) (s c : Fin n → ℝ)
    (hc : ∀ l, c l = ∑ t, (∑ l', c l' * v t l') * v t l) :
    ∑ l, s l * c l = ∑ t, (∑ l, c l * v t l) * (∑ l, s l * v t l) := by
  calc ∑ l, s l * c l = ∑ l, ∑ t, (∑ l', c l' * v t l') * (s l * v t l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hc l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ t, ∑ l, (∑ l', c l' * v t l') * (s l * v t l) := Finset.sum_comm
    _ = ∑ t, (∑ l, c l * v t l) * (∑ l, s l * v t l) :=
        Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

/-- The squared frame coordinates of the rows of `S` pair the column Gram matrix of `S` with the
frame projector `P l l' = Σ_t v_t l v_t l'`. -/
theorem sum_sq_frame_coords {m n d : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin d → Fin n → ℝ) :
    ∑ i, ∑ t, (∑ l, S i l * v t l) ^ 2 =
      ∑ l, ∑ l', (∑ i, S i l * S i l') * (∑ t, v t l * v t l') := by
  calc ∑ i, ∑ t, (∑ l, S i l * v t l) ^ 2
      = ∑ i, ∑ t, ∑ l, ∑ l', (S i l * S i l') * (v t l * v t l') := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        ring
    _ = ∑ l, ∑ l', ∑ i, ∑ t, (S i l * S i l') * (v t l * v t l') := sum_comm₄ _
    _ = ∑ l, ∑ l', (∑ i, S i l * S i l') * (∑ t, v t l * v t l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_mul_sum]

/-- The projector onto the span of an orthonormal family of `d` vectors has squared Frobenius
norm `d`. -/
theorem sum_sq_frame_projector {n d : ℕ} (v : Fin d → Fin n → ℝ)
    (hv : ∀ t t', ∑ l, v t l * v t' l = if t = t' then 1 else 0) :
    ∑ l, ∑ l', (∑ t, v t l * v t l') ^ 2 = (d : ℝ) := by
  calc ∑ l, ∑ l', (∑ t, v t l * v t l') ^ 2
      = ∑ l, ∑ l', ∑ t, ∑ t', (v t l * v t' l) * (v t l' * v t' l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
        ring
    _ = ∑ t, ∑ t', ∑ l, ∑ l', (v t l * v t' l) * (v t l' * v t' l') := sum_comm₄ _
    _ = ∑ t, ∑ t', (∑ l, v t l * v t' l) * (∑ l', v t l' * v t' l') := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.sum_mul_sum]
    _ = (d : ℝ) := by
        simp only [hv]
        simp

/-- If every row of `C` expands in an orthonormal frame of `d` vectors, then the correlation
`X = ⟨S, C⟩` satisfies `X⁴ ≤ d · T · ‖C‖_F⁴`, where `T` counts the signed rectangles of `S`.
The first Cauchy–Schwarz step passes to frame coordinates, `X² ≤ ‖C‖_F² · R` with `R` the energy
of `S` in the frame; the second bounds `R² ≤ T · d` by pairing the column Gram matrix of `S` with
the frame projector. -/
theorem correlation_pow_four_le_of_frame {m n d : ℕ} (S C : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin d → Fin n → ℝ) (hv : ∀ t t', ∑ l, v t l * v t' l = if t = t' then 1 else 0)
    (hC : ∀ i l, C i l = ∑ t, (∑ l', C i l' * v t l') * v t l) :
    (∑ i, ∑ l, S i l * C i l) ^ 4 ≤
      (d : ℝ) * (∑ l, ∑ l', (∑ i, S i l * S i l') ^ 2) * (∑ i, ∑ l, C i l ^ 2) ^ 2 := by
  set p : Fin m → Fin d → ℝ := fun i t => ∑ l, C i l * v t l
  set q : Fin m → Fin d → ℝ := fun i t => ∑ l, S i l * v t l
  set X := ∑ i, ∑ l, S i l * C i l
  set Q := ∑ i, ∑ l, C i l ^ 2
  set T := ∑ l, ∑ l', (∑ i, S i l * S i l') ^ 2
  set R := ∑ i, ∑ t, q i t ^ 2
  have hX : X = ∑ i, ∑ t, p i t * q i t :=
    Finset.sum_congr rfl fun i _ => dotProduct_eq_sum_frame_coords v (S i) (C i) (hC i)
  have hQ : Q = ∑ i, ∑ t, p i t ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sq]
    exact dotProduct_eq_sum_frame_coords v (C i) (C i) (hC i)
  -- Cauchy–Schwarz over `Fin m × Fin d`
  have hcs1 : X ^ 2 ≤ Q * R := by
    rw [hX, hQ]
    simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin m × Fin d => p x.1 x.2) (fun x => q x.1 x.2)
  -- Cauchy–Schwarz over `Fin n × Fin n`
  have hcs2 : R ^ 2 ≤ T * d := by
    have hR : R = ∑ l, ∑ l', (∑ i, S i l * S i l') * (∑ t, v t l * v t l') :=
      sum_sq_frame_coords S v
    rw [hR, ← sum_sq_frame_projector v hv]
    simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin n × Fin n => ∑ i, S i x.1 * S i x.2)
      (fun x => ∑ t, v t x.1 * v t x.2)
  calc X ^ 4 = (X ^ 2) ^ 2 := by ring
    _ ≤ (Q * R) ^ 2 := pow_le_pow_left₀ (sq_nonneg X) hcs1 2
    _ = Q ^ 2 * R ^ 2 := by ring
    _ ≤ Q ^ 2 * (T * d) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg Q)
    _ = (d : ℝ) * T * Q ^ 2 := by ring

/-! ### Correlation of a sign matrix with a `1/3`-approximant -/

/-- Entrywise, if `a ∈ {0, 1}` and `|a - b| ≤ 1/3`, then the product `c = (2a-1)(2b-1)` lies in
`[1/3, 5/3]` and `c² = (2b-1)²`. Both bounds follow: `(2b-1)² ≤ 2c - 5/9` because
`(c - 1/3)(c - 5/3) ≤ 0`, and `(2b-1)² ≥ 1/9` because `c ≥ 1/3`. -/
theorem sign_entry_bounds {a b : ℝ} (ha : a = 0 ∨ a = 1) (hab : |a - b| ≤ 1 / 3) :
    (2 * b - 1) ^ 2 ≤ 2 * ((2 * a - 1) * (2 * b - 1)) - 5 / 9 ∧ 1 / 9 ≤ (2 * b - 1) ^ 2 := by
  rw [abs_le] at hab
  rcases ha with rfl | rfl <;> constructor <;> nlinarith

/-- A `1/3`-approximant `B` of a 0/1 matrix `A` on `N = m n` entries correlates strongly with
the sign matrix of `A`: `(5/9) N ‖2B-1‖_F² ≤ ⟨2A-1, 2B-1⟩²`, and `‖2B-1‖_F² ≥ N/9`.
Summing the entry bounds gives `Q ≤ 2X - (5/9) N`, and then
`X² - (5/9) N Q ≥ X² - (5/9) N (2X - (5/9) N) = (X - (5/9) N)² ≥ 0`. -/
theorem sign_correlation_bounds {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i l, A i l = 0 ∨ A i l = 1) (hB : ∀ i l, |A i l - B i l| ≤ 1 / 3) :
    (5 / 9) * ((m : ℝ) * n) * (∑ i, ∑ l, (2 * B i l - 1) ^ 2) ≤
        (∑ i, ∑ l, (2 * A i l - 1) * (2 * B i l - 1)) ^ 2 ∧
      ((m : ℝ) * n) / 9 ≤ ∑ i, ∑ l, (2 * B i l - 1) ^ 2 := by
  have hpt i l := sign_entry_bounds (hA i l) (hB i l)
  set X := ∑ i, ∑ l, (2 * A i l - 1) * (2 * B i l - 1) with hX
  set Q := ∑ i, ∑ l, (2 * B i l - 1) ^ 2 with hQ
  have hN : (∑ _i : Fin m, ∑ _l : Fin n, (1 : ℝ)) = (m : ℝ) * n := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hup : Q ≤ 2 * X - (5 / 9) * ((m : ℝ) * n) := by
    have : Q ≤ ∑ i, ∑ l, (2 * ((2 * A i l - 1) * (2 * B i l - 1)) - 5 / 9 * 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => by linarith [(hpt i l).1]
    rw [← hN]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    rw [hX]
    linarith
  have hlo : ((m : ℝ) * n) / 9 ≤ Q := by
    have : ∑ i : Fin m, ∑ l : Fin n, (1 / 9 * (1 : ℝ)) ≤ Q :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => by linarith [(hpt i l).2]
    simp only [← Finset.mul_sum] at this
    rw [hN] at this
    linarith
  refine ⟨?_, hlo⟩
  have hN0 : (0 : ℝ) ≤ (m : ℝ) * n := by positivity
  nlinarith [sq_nonneg (X - 5 / 9 * ((m : ℝ) * n)), mul_le_mul_of_nonneg_left hup hN0]

/-! ### The final arithmetic -/

/-- If `(25/81) x y ≤ 7 (R + 1)(x + y)` with `x, y ≥ 256`, then `min(x, y)^(1/4) ≤ R`.
Since `x + y ≤ 2 max(x, y)`, cancelling `max(x, y)` leaves `(25/1134) μ ≤ R + 1` for
`μ = min(x, y)`. With `t = μ^(1/4) ≥ 4` we have `64 t ≤ t⁴ = μ`, so
`t + 1 ≤ μ/64 + μ/256 = 5μ/256 < 25μ/1134 ≤ R + 1`. The tightest case `x = y = 256` leaves a
margin factor of about `1.129`. -/
theorem min_rpow_quarter_le_of_rectangle_bound {x y R : ℝ} (hx : 256 ≤ x) (hy : 256 ≤ y)
    (hR : (25 / 81) * (x * y) ≤ 7 * (R + 1) * (x + y)) :
    (min x y) ^ ((1 : ℝ) / 4) ≤ R := by
  set μ := min x y with hμ
  set ν := max x y with hν
  have hμν : μ * ν = x * y := min_mul_max x y
  have hsum : x + y = μ + ν := (min_add_max x y).symm
  have hμ256 : (256 : ℝ) ≤ μ := le_min hx hy
  have hμleν : μ ≤ ν := min_le_max
  have key : (25 / 1134) * μ ≤ R + 1 := by
    rw [← hμν, hsum] at hR
    by_contra hc
    have hc' : R + 1 < (25 / 1134) * μ := lt_of_not_ge hc
    rcases le_or_gt 0 (R + 1) with h | h
    · have h1 : 7 * (R + 1) * (μ + ν) ≤ 7 * (R + 1) * (2 * ν) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · nlinarith
  set t := μ ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht4 : t ^ 4 = μ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h4t : 4 ≤ t := by
    by_contra hc
    have : t ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hc) ht0 (by norm_num)
    rw [ht4] at this
    norm_num at this
    linarith
  have h64 : 64 * t ≤ μ := by
    rw [← ht4]
    have : (64 : ℝ) ≤ t ^ 3 := by
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h4t 3
    nlinarith
  linarith

/-! ### The reduction -/

/-- **Rectangle counts bound approximate rank.** Let `A` be an `m × n` 0/1 matrix with
`m, n ≥ 256`, and suppose its sign matrix `S = 2A - 1` has at most `7 m n (m + n)` signed
rectangles. Then every matrix within `1/3` of `A` has rank at least `min(m, n)^(1/4)`.

Take a `1/3`-approximant `B` of least rank `r` and put `C = 2B - 1`. The correlation bounds
give `(5/9) N Q ≤ X²` with `Q = ‖C‖_F² > 0`, and the frame of size `d ≤ r + 1` gives
`X⁴ ≤ d T Q²`. Squaring the first and cancelling `Q²` yields `(25/81) N² ≤ (r + 1) T`, and the
rectangle bound turns this into `(25/81) m n ≤ 7 (r + 1)(m + n)`. -/
public theorem min_rpow_quarter_le_approxRank_of_rectangle_bound {m n : ℕ}
    (hm : 256 ≤ m) (hn : 256 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i l, A i l = 0 ∨ A i l = 1)
    (hT : ∑ l, ∑ l', (∑ i, (2 * A i l - 1) * (2 * A i l' - 1)) ^ 2 ≤
      7 * (m : ℝ) * n * ((m : ℝ) + n)) :
    (min (m : ℝ) n) ^ ((1 : ℝ) / 4) ≤ (approxRank A (1 / 3) : ℝ) := by
  obtain ⟨B, hBr, hB⟩ := exists_rank_le_approxRank A (by norm_num : (0 : ℝ) ≤ 1 / 3)
  set r := approxRank A (1 / 3)
  obtain ⟨d, hd, v, hv, hexp⟩ := exists_orthonormal_frame_two_mul_sub_one B
  have h4 := correlation_pow_four_le_of_frame (fun i l => 2 * A i l - 1)
    (fun i l => 2 * B i l - 1) v hv hexp
  obtain ⟨h5a, h5b⟩ := sign_correlation_bounds A B hA hB
  set X := ∑ i, ∑ l, (2 * A i l - 1) * (2 * B i l - 1)
  set Q := ∑ i, ∑ l, (2 * B i l - 1) ^ 2
  set T := ∑ l, ∑ l', (∑ i, (2 * A i l - 1) * (2 * A i l' - 1)) ^ 2
  have hx : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have hy : (256 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (m : ℝ)
  set y : ℝ := (n : ℝ)
  have hN0 : 0 < x * y := by positivity
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdr : (d : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hd.trans (Nat.add_le_add_right hBr 1)
  -- square the correlation bound and cancel `Q²`
  have hsq : (25 / 81) * (x * y) ^ 2 * Q ^ 2 ≤ (d : ℝ) * T * Q ^ 2 := by
    calc (25 / 81) * (x * y) ^ 2 * Q ^ 2 = (5 / 9 * (x * y) * Q) ^ 2 := by ring
      _ ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h5a 2
      _ = X ^ 4 := by ring
      _ ≤ (d : ℝ) * T * Q ^ 2 := h4
  have hdT : (25 / 81) * (x * y) ^ 2 ≤ ((r : ℝ) + 1) * (7 * x * y * (x + y)) :=
    calc (25 / 81) * (x * y) ^ 2 ≤ (d : ℝ) * T := le_of_mul_le_mul_right hsq (by positivity)
      _ ≤ ((r : ℝ) + 1) * T := mul_le_mul_of_nonneg_right hdr hT0
      _ ≤ ((r : ℝ) + 1) * (7 * x * y * (x + y)) := mul_le_mul_of_nonneg_left hT (by positivity)
  refine min_rpow_quarter_le_of_rectangle_bound hx hy (le_of_mul_le_mul_right ?_ hN0)
  nlinarith
