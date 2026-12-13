module

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Is39Bits.Model
public import Minecraft.Xoroshiro.Is39Bits.Statements
public import Minecraft.Xoroshiro.Is39Bits.AntiCheat
public import Minecraft.Xoroshiro.Is39Bits.Tetrahedron
public import Minecraft.Xoroshiro.Circuit.IR

/-!
# Conjecture 4: Worst-Case Volume and Verified Unranker

For every output pair `out : Out2`, the three linearly independent projected-triangle constraints
in `tetraConstraints` forbid the bit pattern `(1, 1)` in three independent pairs of affine
coordinates while leaving the remaining 34 bits unconstrained. Thus the exact surviving
candidate volume is `tetraN = 27 * 2^34 = 463,856,467,968 < 2^39 < 2^40`, uniformly over all
`out`. We construct both the exact unranker (`VerifiedUnranker _ tetraN`) and a padded
`2^39`-domain unranker, proving `Conjecture4a_WorstCaseVolume` and
`Conjecture4b_FastTetraUnranker`.
-/

@[expose] public section

namespace Minecraft.Xoroshiro.Is39Bits

/-- Pack a Boolean function `Fin n → Bool` into an `n`-bit vector with `f i` at LSB index `i`. -/
def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  BitVec.cast (List.length_range (n := n))
    (packTrace (fun i => if h : i < n then f ⟨i, h⟩ else false) (List.range n))

@[simp]
theorem getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f).getLsbD i = f ⟨i, hi⟩ := by
  unfold bvOfFn
  rw [BitVec.getLsbD_cast, getLsbD_packTrace _ _ i (by simp [hi])]
  simp [hi]

@[simp]
theorem getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i]'hi = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem hi]
  exact getLsbD_bvOfFn f i hi

theorem foldl_xor_filter (p f : Nat → Bool) (xs : List Nat) (init : Bool) :
    xs.foldl (fun acc i => acc ^^ (p i && f i)) init =
      (xs.filter p).foldl (fun acc i => acc ^^ f i) init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p x <;> simp [ih]

theorem bvDot_eq_foldl_filter {n : Nat} (mask v : BitVec n) :
    bvDot mask v =
      ((List.range n).filter (fun i => mask.getLsbD i)).foldl
        (fun acc i => acc ^^ v.getLsbD i) false := by
  unfold bvDot
  simpa using foldl_xor_filter (fun i => mask.getLsbD i) (fun i => v.getLsbD i) (List.range n) false

theorem bvDot_zero_obs (out : Out2) :
    bvDot (0x0#128) (packOut2 out) = false := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 128).filter fun i => (0x0#128 : BitVec 128).getLsbD i) = [] := by
    decide
  rw [hfilt]
  rfl

theorem bvDot_packOut2_obs49 (out : Out2) :
    bvDot (0x00000000000000000002000000000000#128) (packOut2 out) = out.2.getLsbD 49 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt :
      ((List.range 128).filter fun i =>
        (0x00000000000000000002000000000000#128 : BitVec 128).getLsbD i) = [49] := by
    decide
  rw [hfilt]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, packOut2]
  rw [BitVec.getLsbD_append]
  simp

theorem bvDot_guess_23_24 (w : BitVec 40) :
    bvDot (0x0001800000#40) w = w.getLsbD 23 ^^ w.getLsbD 24 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0001800000#40 : BitVec 40).getLsbD i) =
      [23, 24] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_19 (w : BitVec 40) :
    bvDot (0x0000080000#40) w = w.getLsbD 19 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0000080000#40 : BitVec 40).getLsbD i) =
      [19] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_24_25 (w : BitVec 40) :
    bvDot (0x0003000000#40) w = w.getLsbD 24 ^^ w.getLsbD 25 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0003000000#40 : BitVec 40).getLsbD i) =
      [24, 25] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_24_29 (w : BitVec 40) :
    bvDot (0x0021000000#40) w = w.getLsbD 24 ^^ w.getLsbD 29 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0021000000#40 : BitVec 40).getLsbD i) =
      [24, 29] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_12_39 (w : BitVec 40) :
    bvDot (0x8000001000#40) w = w.getLsbD 12 ^^ w.getLsbD 39 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x8000001000#40 : BitVec 40).getLsbD i) =
      [12, 39] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_12 (w : BitVec 40) :
    bvDot (0x0000001000#40) w = w.getLsbD 12 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0000001000#40 : BitVec 40).getLsbD i) =
      [12] := by decide
  rw [hfilt]; simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]

/-- The six affine coordinates enforced by `tetraConstraints`: three independent pairs
whose `(true, true)` outcomes are excluded. -/
def triCoord0 (w : BitVec 40) : Bool := w.getLsbD 23 ^^ w.getLsbD 24
def triCoord1 (w : BitVec 40) : Bool := w.getLsbD 19
def triCoord2 (w : BitVec 40) : Bool := w.getLsbD 24 ^^ w.getLsbD 25
def triCoord3 (w : BitVec 40) : Bool := w.getLsbD 24 ^^ w.getLsbD 29
def triCoord4 (w : BitVec 40) : Bool := w.getLsbD 12 ^^ w.getLsbD 39
def triCoord5 (out : Out2) (w : BitVec 40) : Bool := out.2.getLsbD 49 ^^ w.getLsbD 12

/-- Concrete Boolean expansion of `SatisfiesPolytope tetraConstraints out w`. -/
theorem satisfiesPolytope_tetraConstraints_iff (out : Out2) (w : BitVec 40) :
    SatisfiesPolytope tetraConstraints out w ↔
      InTriangle (triCoord0 w) (triCoord1 w) ∧
      InTriangle (triCoord2 w) (triCoord3 w) ∧
      InTriangle (triCoord4 w) (triCoord5 out w) := by
  simp only [SatisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    TetrahedronConstraint.holds, AffineBit.eval, bvDot_zero_obs, bvDot_packOut2_obs49,
    bvDot_guess_23_24, bvDot_guess_19, bvDot_guess_24_25, bvDot_guess_24_29,
    bvDot_guess_12_39, bvDot_guess_12, Bool.false_xor, Bool.xor_false,
    triCoord0, triCoord1, triCoord2, triCoord3, triCoord4, triCoord5]

/-! ### Invertible affine shear on `BitVec 40` -/

/-- Forward triangular affine shear sending the six `triCoord` forms to guess bits
`23, 19, 25, 29, 39, 12` respectively, leaving bit `24` and all other 34 bits fixed. -/
def phiFwd (o49 : Bool) (w : BitVec 40) : BitVec 40 :=
  bvOfFn fun i =>
    if i.1 = 12 then o49 ^^ w.getLsbD 12
    else if i.1 = 23 then w.getLsbD 23 ^^ w.getLsbD 24
    else if i.1 = 25 then w.getLsbD 24 ^^ w.getLsbD 25
    else if i.1 = 29 then w.getLsbD 24 ^^ w.getLsbD 29
    else if i.1 = 39 then w.getLsbD 12 ^^ w.getLsbD 39
    else w.getLsbD i.1

/-- Inverse triangular affine shear recovering `w` from the sheared coordinates. -/
def phiInv (o49 : Bool) (y : BitVec 40) : BitVec 40 :=
  bvOfFn fun i =>
    if i.1 = 12 then o49 ^^ y.getLsbD 12
    else if i.1 = 23 then y.getLsbD 23 ^^ y.getLsbD 24
    else if i.1 = 25 then y.getLsbD 24 ^^ y.getLsbD 25
    else if i.1 = 29 then y.getLsbD 24 ^^ y.getLsbD 29
    else if i.1 = 39 then o49 ^^ y.getLsbD 12 ^^ y.getLsbD 39
    else y.getLsbD i.1

theorem phiInv_phiFwd (o49 : Bool) (w : BitVec 40) :
    phiInv o49 (phiFwd o49 w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold phiInv
  rw [getLsbD_bvOfFn _ i hi]
  by_cases h12 : i = 12
  · subst h12; simp [phiFwd, BitVec.getLsbD_eq_getElem]
  · by_cases h23 : i = 23
    · subst h23; simp [phiFwd, BitVec.getLsbD_eq_getElem]
    · by_cases h25 : i = 25
      · subst h25; simp [phiFwd, BitVec.getLsbD_eq_getElem]
      · by_cases h29 : i = 29
        · subst h29; simp [phiFwd, BitVec.getLsbD_eq_getElem]
        · by_cases h39 : i = 39
          · subst h39; simp [phiFwd, BitVec.getLsbD_eq_getElem]
          · simp [phiFwd, BitVec.getLsbD_eq_getElem, h12, h23, h25, h29, h39]

theorem phiFwd_phiInv (o49 : Bool) (y : BitVec 40) :
    phiFwd o49 (phiInv o49 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold phiFwd
  rw [getLsbD_bvOfFn _ i hi]
  by_cases h12 : i = 12
  · subst h12; simp [phiInv, BitVec.getLsbD_eq_getElem]
  · by_cases h23 : i = 23
    · subst h23; simp [phiInv, BitVec.getLsbD_eq_getElem]
    · by_cases h25 : i = 25
      · subst h25; simp [phiInv, BitVec.getLsbD_eq_getElem]
      · by_cases h29 : i = 29
        · subst h29; simp [phiInv, BitVec.getLsbD_eq_getElem]
        · by_cases h39 : i = 39
          · subst h39; simp [phiInv, BitVec.getLsbD_eq_getElem]
            cases o49 <;> cases y[12] <;> cases y[39] <;> rfl
          · simp [phiInv, BitVec.getLsbD_eq_getElem, h12, h23, h25, h29, h39]

/-- For each output `out`, `phiEquiv out` is an explicit bijection on `BitVec 40`. -/
def phiEquiv (out : Out2) : BitVec 40 ≃ BitVec 40 where
  toFun := phiFwd (out.2.getLsbD 49)
  invFun := phiInv (out.2.getLsbD 49)
  left_inv := phiInv_phiFwd (out.2.getLsbD 49)
  right_inv := phiFwd_phiInv (out.2.getLsbD 49)

/-! ### Bit-routing equivalence `BitVec 40 ≃ BitVec 6 × BitVec 34` -/

/-- Involution on `Fin 40` routing the triangle coordinates `{23, 19, 25, 29, 39, 12}`
into the low six bit positions `{0, 1, 2, 3, 4, 5}`. -/
def swap6 (i : Fin 40) : Fin 40 :=
  if i.1 = 0 then ⟨23, by decide⟩
  else if i.1 = 23 then ⟨0, by decide⟩
  else if i.1 = 1 then ⟨19, by decide⟩
  else if i.1 = 19 then ⟨1, by decide⟩
  else if i.1 = 2 then ⟨25, by decide⟩
  else if i.1 = 25 then ⟨2, by decide⟩
  else if i.1 = 3 then ⟨29, by decide⟩
  else if i.1 = 29 then ⟨3, by decide⟩
  else if i.1 = 4 then ⟨39, by decide⟩
  else if i.1 = 39 then ⟨4, by decide⟩
  else if i.1 = 5 then ⟨12, by decide⟩
  else if i.1 = 12 then ⟨5, by decide⟩
  else i

theorem swap6_invol (i : Fin 40) : swap6 (swap6 i) = i := by
  fin_cases i <;> rfl

/-- Permute bits of a 40-bit vector by the involution `swap6`. -/
def permuteBitVec (v : BitVec 40) : BitVec 40 :=
  bvOfFn fun i => v.getLsbD (swap6 i).1

def permuteEquiv : BitVec 40 ≃ BitVec 40 where
  toFun := permuteBitVec
  invFun := permuteBitVec
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold permuteBitVec
    rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (swap6 ⟨i, hi⟩).1 (swap6 ⟨i, hi⟩).2, swap6_invol]
  right_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold permuteBitVec
    rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (swap6 ⟨i, hi⟩).1 (swap6 ⟨i, hi⟩).2, swap6_invol]

def splitBv (z : BitVec 40) : BitVec 6 × BitVec 34 :=
  (bvOfFn fun i => z.getLsbD i.1, bvOfFn fun i => z.getLsbD (6 + i.1))

def unsplitBv (p : BitVec 6 × BitVec 34) : BitVec 40 :=
  bvOfFn fun i => if i.1 < 6 then p.1.getLsbD i.1 else p.2.getLsbD (i.1 - 6)

def splitEquiv : BitVec 40 ≃ BitVec 6 × BitVec 34 where
  toFun := splitBv
  invFun := unsplitBv
  left_inv z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold unsplitBv splitBv
    rw [getLsbD_bvOfFn _ i hi]
    dsimp only
    split_ifs with h6
    · rw [getLsbD_bvOfFn _ i h6]
    · have hsub : i - 6 < 34 := by omega
      rw [getLsbD_bvOfFn _ (i - 6) hsub]
      dsimp only
      rw [show 6 + (i - 6) = i from by omega]
  right_inv p := by
    rcases p with ⟨u, r⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold splitBv unsplitBv
      rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ i (by omega)]
      simp [hi]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold splitBv unsplitBv
      rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (6 + i) (by omega)]
      simp

/-- Complete coordinate equivalence mapping the 3 triangle pairs into `BitVec 6` and the 34 free
bits into `BitVec 34`. -/
def totalEquiv (out : Out2) : BitVec 40 ≃ BitVec 6 × BitVec 34 :=
  (phiEquiv out).trans (permuteEquiv.trans splitEquiv)

/-! ### Exact surviving-set volume (`Conjecture4a_WorstCaseVolume`) -/

/-- Valid 6-bit patterns corresponding to three independent projected triangles. -/
def Valid6 (u : BitVec 6) : Bool :=
  (!(u.getLsbD 0 && u.getLsbD 1)) &&
  (!(u.getLsbD 2 && u.getLsbD 3)) &&
  (!(u.getLsbD 4 && u.getLsbD 5))

theorem satisfiesPolytope_iff_valid6 (out : Out2) (w : BitVec 40) :
    SatisfiesPolytope tetraConstraints out w ↔ Valid6 (totalEquiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  have hb0 : (totalEquiv out w).1.getLsbD 0 = triCoord0 w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord0, BitVec.getLsbD_eq_getElem]
  have hb1 : (totalEquiv out w).1.getLsbD 1 = triCoord1 w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord1, BitVec.getLsbD_eq_getElem]
  have hb2 : (totalEquiv out w).1.getLsbD 2 = triCoord2 w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord2, BitVec.getLsbD_eq_getElem]
  have hb3 : (totalEquiv out w).1.getLsbD 3 = triCoord3 w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord3, BitVec.getLsbD_eq_getElem]
  have hb4 : (totalEquiv out w).1.getLsbD 4 = triCoord4 w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord4, BitVec.getLsbD_eq_getElem]
  have hb5 : (totalEquiv out w).1.getLsbD 5 = triCoord5 out w := by
    simp [totalEquiv, splitEquiv, splitBv, permuteEquiv, permuteBitVec, swap6, phiEquiv, phiFwd,
      triCoord5, BitVec.getLsbD_eq_getElem]
  simp only [Valid6, hb0, hb1, hb2, hb3, hb4, hb5, InTriangle, Bool.and_eq_true, Bool.not_eq_true']
  tauto

theorem card_valid6 : (Finset.univ.filter fun u : BitVec 6 => Valid6 u = true).card = 27 := by
  decide

/-- Exact worst-case surviving volume after intersecting the three projected triangles:
`27 * 2^34 = 463,856,467,968 < 2^39`. -/
def tetraN : Nat := 27 * 2 ^ 34

theorem tetraVolume_eq (out : Out2) :
    (Finset.univ.filter fun w : BitVec 40 => SatisfiesPolytope tetraConstraints out w).card =
      tetraN := by
  have h1 :
      (Finset.univ.filter fun w : BitVec 40 => SatisfiesPolytope tetraConstraints out w).card =
        Fintype.card { w : BitVec 40 // SatisfiesPolytope tetraConstraints out w } := by
    rw [Fintype.card_subtype]
  have e :
      { w : BitVec 40 // SatisfiesPolytope tetraConstraints out w } ≃
        { u : BitVec 6 // Valid6 u = true } × BitVec 34 :=
    { toFun := fun ⟨w, hw⟩ =>
        (⟨(totalEquiv out w).1, (satisfiesPolytope_iff_valid6 out w).mp hw⟩,
         (totalEquiv out w).2)
      invFun := fun ⟨⟨u, hu⟩, r⟩ =>
        ⟨(totalEquiv out).symm (u, r),
          (satisfiesPolytope_iff_valid6 out _).mpr (by simpa using hu)⟩
      left_inv := fun ⟨w, _⟩ => by ext; simp
      right_inv := fun ⟨⟨u, hu⟩, r⟩ => by
        ext <;> simp }
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hu : Fintype.card { u : BitVec 6 // Valid6 u = true } = 27 := by
    rw [Fintype.card_subtype]
    exact card_valid6
  have hr : Fintype.card (BitVec 34) = 2 ^ 34 := by
    simpa using (Fintype.card_congr
      ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩ :
        Fintype.card (BitVec 34) = Fintype.card (Fin (2 ^ 34)))
  rw [hu, hr]
  rfl

/-- Proof of Conjecture 4a: every output has at most `tetraN = 27 * 2^34` valid candidates. -/
theorem tetraWorstCaseVolume : Conjecture4a_WorstCaseVolume tetraConstraints tetraN := by
  intro out
  exact le_of_eq (tetraVolume_eq out)

theorem exists_worstCaseVolume :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4a_WorstCaseVolume cs N :=
  ⟨40, tetraConstraints, tetraN, by decide, by decide, tetraWorstCaseVolume⟩

/-! ### Exact and `2^39`-padded verified unrankers (`Conjecture4b_FastTetraUnranker`) -/

/-- Upper bound on the affine + LUT gate cost of `tetraUnrank`. -/
def tetraMaxGates : Nat := 16

/-- 3-entry LUT mapping `0, 1, 2` to the three valid 2-bit pairs `(0, 0), (1, 0), (0, 1)`. -/
def tri3LUT (d : Nat) : Bool × Bool :=
  if d = 0 then (false, false)
  else if d = 1 then (true, false)
  else (false, true)

theorem tri3LUT_surj (b0 b1 : Bool) (h : (b0 && b1) = false) :
    ∃ d : Nat, d < 3 ∧ tri3LUT d = (b0, b1) := by
  cases b0 <;> cases b1
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · simp at h

/-- Decode an integer index `q < 27` via three base-3 digits into a valid 6-bit vector. -/
def unrankValid6 (q : Nat) : BitVec 6 :=
  let d0 := tri3LUT (q % 3)
  let d1 := tri3LUT ((q / 3) % 3)
  let d2 := tri3LUT (q / 9)
  bvOfFn fun i =>
    if i.1 = 0 then d0.1
    else if i.1 = 1 then d0.2
    else if i.1 = 2 then d1.1
    else if i.1 = 3 then d1.2
    else if i.1 = 4 then d2.1
    else d2.2

theorem unrankValid6_surj (u : BitVec 6) (hu : Valid6 u = true) :
    ∃ q : Nat, q < 27 ∧ unrankValid6 q = u := by
  simp only [Valid6, Bool.and_eq_true, Bool.not_eq_true'] at hu
  rcases hu with ⟨⟨h01, h23⟩, h45⟩
  obtain ⟨a0, ha0, hta0⟩ := tri3LUT_surj (u.getLsbD 0) (u.getLsbD 1) h01
  obtain ⟨a1, ha1, hta1⟩ := tri3LUT_surj (u.getLsbD 2) (u.getLsbD 3) h23
  obtain ⟨a2, ha2, hta2⟩ := tri3LUT_surj (u.getLsbD 4) (u.getLsbD 5) h45
  refine ⟨a0 + 3 * a1 + 9 * a2, by omega, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold unrankValid6
  rw [getLsbD_bvOfFn _ i hi]
  have hm0 : (a0 + 3 * a1 + 9 * a2) % 3 = a0 := by omega
  have hm1 : ((a0 + 3 * a1 + 9 * a2) / 3) % 3 = a1 := by omega
  have hm2 : (a0 + 3 * a1 + 9 * a2) / 9 = a2 := by omega
  rw [hm0, hm1, hm2, hta0, hta1, hta2, BitVec.getLsbD_eq_getElem hi]
  interval_cases i <;> rfl

/-- Exact bijective unranker mapping `g : Fin tetraN` to a surviving 40-bit guess vector. -/
def tetraUnrank (out : Out2) (g : Fin tetraN) : BitVec 40 :=
  (totalEquiv out).symm (unrankValid6 (g.1 / 2 ^ 34), BitVec.ofNat 34 (g.1 % 2 ^ 34))

theorem tetraUnrank_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesPolytope tetraConstraints out w) :
    ∃ g : Fin tetraN, tetraUnrank out g = w := by
  have hu : Valid6 (totalEquiv out w).1 = true := (satisfiesPolytope_iff_valid6 out w).mp hw
  obtain ⟨q, hq, hqu⟩ := unrankValid6_surj (totalEquiv out w).1 hu
  let r := (totalEquiv out w).2.toNat
  have hr : r < 2 ^ 34 := BitVec.isLt _
  refine ⟨⟨q * 2 ^ 34 + r, ?_⟩, ?_⟩
  · unfold tetraN; omega
  · unfold tetraUnrank
    have hdiv : (q * 2 ^ 34 + r) / 2 ^ 34 = q := by omega
    have hmod : (q * 2 ^ 34 + r) % 2 ^ 34 = r := by omega
    rw [hdiv, hmod, hqu]
    have hof : BitVec.ofNat 34 r = (totalEquiv out w).2 := by
      simp [r]
    rw [hof]
    simp

/-- Verified unranker at the exact worst-case volume `tetraN = 27 * 2^34`. -/
def tetraUnranker :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      tetraN where
  valid := SatisfiesPolytope tetraConstraints
  unrank := tetraUnrank
  witness_valid s := tetraRelaxationSoundness s
  unrank_surj := tetraUnrank_surj

/-- Witness that `tetraUnrank` belongs to `ConcreteUFast tetraMaxGates`. -/
def tetraUnrankSpec : AffineLUTSpec tetraN 40 where
  eval := tetraUnrank
  gateCost := 6

/-- Proof of Conjecture 4b: verified unranking at volume `tetraN = 27 * 2^34 < 2^39` inside
`ConcreteUFast tetraMaxGates`. -/
theorem fastTetraUnranker :
    Conjecture4b_FastTetraUnranker (ConcreteUFast tetraMaxGates) tetraN :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tetraUnranker,
    tetraRelaxationSoundness, tetraWorstCaseVolume, fun _ _ => Iff.rfl,
    ⟨tetraUnrankSpec, by decide, rfl⟩⟩

theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerClass) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4b_FastTetraUnranker UFast N :=
  ⟨ConcreteUFast tetraMaxGates, tetraN, by decide, by decide, fastTetraUnranker⟩

/-- Padded `2^39`-domain unranker delegating indices `g < tetraN` to `tetraUnrank` and clamping
indices above `tetraN` to `0`. -/
def tetraUnrank2pow39 (out : Out2) (g : Fin (2 ^ 39)) : BitVec 40 :=
  if h : g.1 < tetraN then tetraUnrank out ⟨g.1, h⟩ else tetraUnrank out ⟨0, by decide⟩

theorem tetraUnrank2pow39_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesPolytope tetraConstraints out w) :
    ∃ g : Fin (2 ^ 39), tetraUnrank2pow39 out g = w := by
  obtain ⟨g, hg⟩ := tetraUnrank_surj out w hw
  have hg39 : g.1 < 2 ^ 39 := Nat.lt_trans g.2 (by decide : tetraN < 2 ^ 39)
  refine ⟨⟨g.1, hg39⟩, ?_⟩
  simp [tetraUnrank2pow39, g.2, hg]

/-- Verified unranker padded to `2^39`, used for `GrandConjecture_2pow39`. -/
def tetraUnranker2pow39 :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      (2 ^ 39) where
  valid := SatisfiesPolytope tetraConstraints
  unrank := tetraUnrank2pow39
  witness_valid s := tetraRelaxationSoundness s
  unrank_surj := tetraUnrank2pow39_surj

/-- Witness that `tetraUnrank2pow39` belongs to `ConcreteUFast tetraMaxGates`. -/
def tetraUnrank2pow39Spec : AffineLUTSpec (2 ^ 39) 40 where
  eval := tetraUnrank2pow39
  gateCost := 6

/-- `Conjecture4b_FastTetraUnranker` instantiated at the `2^39` domain size. -/
theorem fastTetraUnranker2pow39 :
    Conjecture4b_FastTetraUnranker (ConcreteUFast tetraMaxGates) (2 ^ 39) :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tetraUnranker2pow39,
    tetraRelaxationSoundness, fun out => le_trans (tetraWorstCaseVolume out) (by decide),
    fun _ _ => Iff.rfl, ⟨tetraUnrank2pow39Spec, by decide, rfl⟩⟩

end Minecraft.Xoroshiro.Is39Bits

end
