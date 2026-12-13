module

public import Minecraft.Xoroshiro.Is39Bits.Statements
import Minecraft.Xoroshiro.Is39Bits.AntiCheat
import all Minecraft.Xoroshiro.Is39Bits.Tetrahedron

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
    bvDot (0x0001800000#40) w = (w.getLsbD 23 ^^ w.getLsbD 24) := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0001800000#40 : BitVec 40).getLsbD i) =
      [23, 24] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_19 (w : BitVec 40) :
    bvDot (0x0000080000#40) w = w.getLsbD 19 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0000080000#40 : BitVec 40).getLsbD i) =
      [19] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_24_25 (w : BitVec 40) :
    bvDot (0x0003000000#40) w = (w.getLsbD 24 ^^ w.getLsbD 25) := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0003000000#40 : BitVec 40).getLsbD i) =
      [24, 25] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_24_29 (w : BitVec 40) :
    bvDot (0x0021000000#40) w = (w.getLsbD 24 ^^ w.getLsbD 29) := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0021000000#40 : BitVec 40).getLsbD i) =
      [24, 29] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_12_39 (w : BitVec 40) :
    bvDot (0x8000001000#40) w = (w.getLsbD 12 ^^ w.getLsbD 39) := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x8000001000#40 : BitVec 40).getLsbD i) =
      [12, 39] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_cons, List.foldl_nil, Bool.false_xor]

theorem bvDot_guess_12 (w : BitVec 40) :
    bvDot (0x0000001000#40) w = w.getLsbD 12 := by
  rw [bvDot_eq_foldl_filter]
  have hfilt : ((List.range 40).filter fun i => (0x0000001000#40 : BitVec 40).getLsbD i) =
      [12] := by decide
  rw [hfilt, List.foldl_cons, List.foldl_nil, Bool.false_xor]

/-- The six affine coordinates enforced by `tetraConstraints`: three independent pairs
whose `(true, true)` outcomes are excluded. -/
def triCoord0 (w : BitVec 40) : Bool := w.getLsbD 23 ^^ w.getLsbD 24
def triCoord1 (w : BitVec 40) : Bool := w.getLsbD 19
def triCoord2 (w : BitVec 40) : Bool := w.getLsbD 24 ^^ w.getLsbD 25
def triCoord3 (w : BitVec 40) : Bool := w.getLsbD 24 ^^ w.getLsbD 29
def triCoord4 (w : BitVec 40) : Bool := w.getLsbD 12 ^^ w.getLsbD 39
def triCoord5 (out : Out2) (w : BitVec 40) : Bool := out.2.getLsbD 49 ^^ w.getLsbD 12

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
          · simp [phiFwd, BitVec.getLsbD_eq_getElem, hi, h12, h23, h25, h29, h39]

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
          · simp [phiInv, BitVec.getLsbD_eq_getElem, hi, h12, h23, h25, h29, h39]

def phiEquiv (out : Out2) : BitVec 40 ≃ BitVec 40 where
  toFun := phiFwd (out.2.getLsbD 49)
  invFun := phiInv (out.2.getLsbD 49)
  left_inv := phiInv_phiFwd (out.2.getLsbD 49)
  right_inv := phiFwd_phiInv (out.2.getLsbD 49)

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

def totalEquiv (out : Out2) : BitVec 40 ≃ BitVec 6 × BitVec 34 :=
  (phiEquiv out).trans (permuteEquiv.trans splitEquiv)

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

@[expose] public def tetraN : Nat := 27 * 2 ^ 34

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

theorem tetraWorstCaseVolume : Conjecture4a_WorstCaseVolume tetraConstraints tetraN := by
  intro out
  exact le_of_eq (tetraVolume_eq out)

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4a_WorstCaseVolume cs N :=
  ⟨40, tetraConstraints, tetraN, by decide, by decide, tetraWorstCaseVolume⟩

@[expose] public def tetraMaxGates : Nat := 16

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

def tetraUnranker :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      tetraN where
  valid := SatisfiesPolytope tetraConstraints
  unrank := tetraUnrank
  witness_valid s := tetraRelaxationSoundness s
  unrank_surj := tetraUnrank_surj

def tetraUnrankSpec : AffineLUTSpec tetraN 40 where
  eval := tetraUnrank
  gateCost := 6

theorem fastTetraUnranker :
    Conjecture4b_FastTetraUnranker (ConcreteUFast tetraMaxGates) tetraN :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tetraUnranker,
    tetraRelaxationSoundness, tetraWorstCaseVolume, fun _ _ => Iff.rfl,
    ⟨tetraUnrankSpec, by decide, rfl⟩⟩

public theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerClass) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4b_FastTetraUnranker UFast N :=
  ⟨ConcreteUFast tetraMaxGates, tetraN, by decide, by decide, fastTetraUnranker⟩

def tetraUnrank2pow39 (out : Out2) (g : Fin (2 ^ 39)) : BitVec 40 :=
  if h : g.1 < tetraN then tetraUnrank out ⟨g.1, h⟩ else tetraUnrank out ⟨0, by decide⟩

theorem tetraUnrank2pow39_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesPolytope tetraConstraints out w) :
    ∃ g : Fin (2 ^ 39), tetraUnrank2pow39 out g = w := by
  obtain ⟨g, hg⟩ := tetraUnrank_surj out w hw
  have hg39 : g.1 < 2 ^ 39 := Nat.lt_trans g.2 (by decide : tetraN < 2 ^ 39)
  refine ⟨⟨g.1, hg39⟩, ?_⟩
  simp [tetraUnrank2pow39, g.2, hg]

def tetraUnranker2pow39 :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      (2 ^ 39) where
  valid := SatisfiesPolytope tetraConstraints
  unrank := tetraUnrank2pow39
  witness_valid s := tetraRelaxationSoundness s
  unrank_surj := tetraUnrank2pow39_surj

def tetraUnrank2pow39Spec : AffineLUTSpec (2 ^ 39) 40 where
  eval := tetraUnrank2pow39
  gateCost := 6

/-! ### Coupled-tetrahedron `2^38` decomposition (`tetraN38 = 3969 * 2^26 < 2^38`) -/

/-- The 2-gate coupled law used by cluster `[80, 192]`: excluding `(1,1,1)` in both adders forces
a projected triangle between `u1 ^^ v1 ^^ ((v0 ^^ v1) && (v1 ^^ v2))` and `!(u0 ^^ u1 ^^ u2)`. -/
theorem coupledTriLaw (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    InTriangle ((u1 ^^ v1) ^^ ((v0 ^^ v1) && (v1 ^^ v2))) (!(u0 ^^ u1 ^^ u2)) := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron, InTriangle]

/-- The 2-gate coupled law used by clusters `[12, 93]` and `[29, 110]`: one surviving tuple out
of eight `(u0 ^^ u1, u2 ^^ v0, u2 ^^ v1 ^^ v2)` is excluded. -/
theorem pairedTetraLaw (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    ((u0 ^^ u1) && (u2 ^^ v0) && (u2 ^^ v1 ^^ v2)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

def rel9a : CarryRel := .carry3 400 383 16 399
def rel9b : CarryRel := .carry2 640 623 128
def rel3a : CarryRel := .carry3 268 12 76 267
def rel3b : CarryRel := .carry3 413 332 29 412
def rel5a : CarryRel := .carry3 285 29 93 284
def rel5b : CarryRel := .carry3 430 349 46 429

def c9e0 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000001#128
    guessMask := 0x0000000000#40
    const := false }

def c9e1 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x0010000002#40
    const := false }

def c9e2 : AffineBit 40 :=
  { obsMask := 0x00000000000200000000000000000002#128
    guessMask := 0x1000000027#40
    const := false }

def c9e3 : AffineBit 40 :=
  { obsMask := 0x00000000000300000000000000000000#128
    guessMask := 0x0010000004#40
    const := false }

def c3a : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x0000040000#40
    const := false }

def c3b : AffineBit 40 :=
  { obsMask := 0x00000000400000000000000000000000#128
    guessMask := 0x00001c0100#40
    const := false }

def c3c : AffineBit 40 :=
  { obsMask := 0x00000000200000000000000000000000#128
    guessMask := 0x0000840000#40
    const := false }

def c5a : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x000000a001#40
    const := false }

def c5b : AffineBit 40 :=
  { obsMask := 0x00008000000000000000000000000000#128
    guessMask := 0x008820a081#40
    const := false }

def c5c : AffineBit 40 :=
  { obsMask := 0x00004000000000000000000000000000#128
    guessMask := 0x000400a001#40
    const := false }

def checkCoupledDecomp38 (gs : List Nat) : Bool :=
  hasCarry xoroshiroSystem.carries rel9a &&
  hasCarry xoroshiroSystem.carries rel9b &&
  hasCarry xoroshiroSystem.carries rel3a &&
  hasCarry xoroshiroSystem.carries rel3b &&
  hasCarry xoroshiroSystem.carries rel5a &&
  hasCarry xoroshiroSystem.carries rel5b &&
  (affineToRowVec gs c9e0 == ((carryShiftedRows rel9b).1 ^^^ (carryShiftedRows rel9b).2.1)) &&
  (affineToRowVec gs c9e1 == ((carryShiftedRows rel9b).2.1 ^^^ (carryShiftedRows rel9b).2.2)) &&
  (affineToRowVec gs c9e2 == ((carryShiftedRows rel9a).2.1 ^^^ (carryShiftedRows rel9b).2.1)) &&
  (affineToRowVec gs c9e3 == ((carryShiftedRows rel9a).1 ^^^ (carryShiftedRows rel9a).2.1 ^^^ (carryShiftedRows rel9a).2.2)) &&
  (affineToRowVec gs c3a == ((carryShiftedRows rel3a).1 ^^^ (carryShiftedRows rel3a).2.1)) &&
  (affineToRowVec gs c3b == ((carryShiftedRows rel3a).2.2 ^^^ (carryShiftedRows rel3b).1)) &&
  (affineToRowVec gs c3c == ((carryShiftedRows rel3a).2.2 ^^^ (carryShiftedRows rel3b).2.1 ^^^ (carryShiftedRows rel3b).2.2)) &&
  (affineToRowVec gs c5a == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel5a).2.1)) &&
  (affineToRowVec gs c5b == ((carryShiftedRows rel5a).2.2 ^^^ (carryShiftedRows rel5b).1)) &&
  (affineToRowVec gs c5c == ((carryShiftedRows rel5a).2.2 ^^^ (carryShiftedRows rel5b).2.1 ^^^ (carryShiftedRows rel5b).2.2))

theorem tetraCircOpt_coupled38_valid :
    (tetraCircOpt.any fun c => checkCoupledDecomp38 c.guesses) = true := by
  native_decide

theorem tetraCirc_coupled38_valid : checkCoupledDecomp38 tetraCirc.guesses = true := by
  have hopt : tetraCircOpt = some tetraCirc := (Option.some_get tetraCircOpt_isSome).symm
  have h := tetraCircOpt_coupled38_valid
  rw [hopt] at h
  simpa using h

/-- Coupled tetrahedral relaxation combining the three single-gate triangles in
`tetraConstraints` with the three 2-gate coupled clusters `[80, 192]`, `[12, 93]`, and
`[29, 110]`. -/
def SatisfiesDecomp38 (out : Out2) (w : BitVec 40) : Prop :=
  SatisfiesPolytope tetraConstraints out w ∧
  InTriangle (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) (!(c9e3.eval out w)) ∧
  ((c3a.eval out w && c3b.eval out w && c3c.eval out w) = false) ∧
  ((c5a.eval out w && c5b.eval out w && c5c.eval out w) = false)

theorem carryShiftedRows_inTetrahedron_proj (s : In2) (rel : CarryRel)
    (hmem : rel ∈ xoroshiroSystem.carries) :
    InTetrahedron
      (gf2Dot (carryShiftedRows rel).1 (xoroshiroModel.basisOf s))
      (gf2Dot (carryShiftedRows rel).2.1 (xoroshiroModel.basisOf s))
      (gf2Dot (carryShiftedRows rel).2.2 (xoroshiroModel.basisOf s)) := by
  have h := carryShiftedRows_inTetrahedron s rel hmem
  rcases hcs : carryShiftedRows rel with ⟨r0, r1, r2⟩
  simpa [hcs] using h

theorem decomp38_sound (s : In2) :
    SatisfiesDecomp38 (Xoroshiro s)
      ((tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness s) := by
  have hchk := tetraCirc_coupled38_valid
  simp only [checkCoupledDecomp38, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h9a, h9b⟩, h3a⟩, h3b⟩, h5a⟩, h5b⟩,
    he90⟩, he91⟩, he92⟩, he93⟩, he3a⟩, he3b⟩, he3c⟩, he5a⟩, he5b⟩, he5c⟩
  have ht9a := carryShiftedRows_inTetrahedron_proj s rel9a (mem_of_hasCarry_local h9a)
  have ht9b := carryShiftedRows_inTetrahedron_proj s rel9b (mem_of_hasCarry_local h9b)
  have ht3a := carryShiftedRows_inTetrahedron_proj s rel3a (mem_of_hasCarry_local h3a)
  have ht3b := carryShiftedRows_inTetrahedron_proj s rel3b (mem_of_hasCarry_local h3b)
  have ht5a := carryShiftedRows_inTetrahedron_proj s rel5a (mem_of_hasCarry_local h5a)
  have ht5b := carryShiftedRows_inTetrahedron_proj s rel5b (mem_of_hasCarry_local h5b)
  have hlaw9 := coupledTriLaw _ _ _ _ _ _ ht9a ht9b
  have hlaw3 := pairedTetraLaw _ _ _ _ _ _ ht3a ht3b
  have hlaw5 := pairedTetraLaw _ _ _ _ _ _ ht5a ht5b
  refine ⟨tetraRelaxationSoundness s, ?_, ?_, ?_⟩
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c9e0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c9e1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c9e2 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c9e3 rfl,
      he90, he91, he92, he93]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact hlaw9
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c3a rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c3b rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c3c rfl,
      he3a, he3b, he3c]
    simp only [gf2Dot_xor]
    exact hlaw3
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5a rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5b rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5c rfl,
      he5a, he5b, he5c]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact hlaw5

/-! ### Elementary 1-bit affine shear involutions -/

theorem foldl_xor_congr (xs : List Nat) (f g : Nat → Bool) (init : Bool)
    (h : ∀ i ∈ xs, f i = g i) :
    xs.foldl (fun acc i => acc ^^ f i) init =
      xs.foldl (fun acc i => acc ^^ g i) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : f x = g x := h x (by simp)
    rw [hx]
    exact ih (init ^^ g x) (fun i hi => h i (by simp [hi]))

/-- XOR `bvDot mask w ^^ c` into bit `p` while leaving all other bits unchanged. -/
def shearBitFun (p : Fin 40) (mask : BitVec 40) (c : Bool) (w : BitVec 40) : BitVec 40 :=
  bvOfFn fun i =>
    if i.1 = p.1 then w.getLsbD p.1 ^^ bvDot mask w ^^ c else w.getLsbD i.1

theorem bvDot_shearBitFun (p : Fin 40) (mask : BitVec 40) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) (w : BitVec 40) :
    bvDot mask (shearBitFun p mask c w) = bvDot mask w := by
  rw [bvDot_eq_foldl_filter, bvDot_eq_foldl_filter]
  apply foldl_xor_congr
  intro i hi
  simp only [List.mem_filter, List.mem_range] at hi
  have hne : i ≠ p.1 := by
    intro hpeq
    have hp : mask.getLsbD p.1 = true := hpeq ▸ (by simpa [BitVec.getLsbD_eq_getElem hi.1] using hi.2)
    rw [hzero] at hp
    cases hp
  unfold shearBitFun
  rw [getLsbD_bvOfFn _ i hi.1]
  simp [hne]

/-- Self-inverse 1-bit affine shear when pivot `p` is absent from `mask`. -/
def shearBit (p : Fin 40) (mask : BitVec 40) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) : BitVec 40 ≃ BitVec 40 where
  toFun := shearBitFun p mask c
  invFun := shearBitFun p mask c
  left_inv w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let y := shearBitFun p mask c w
    have hy_dot : bvDot mask y = bvDot mask w := bvDot_shearBitFun p mask c hzero w
    change (shearBitFun p mask c y).getLsbD i = w.getLsbD i
    rw [shearBitFun, getLsbD_bvOfFn _ i hi, hy_dot]
    split_ifs with hp
    · rw [show y = shearBitFun p mask c w from rfl, shearBitFun, getLsbD_bvOfFn _ p.1 p.2]
      simp only [ite_true]
      have hpeq : i = p.1 := hp
      rw [hpeq]
      cases w.getLsbD ↑p <;> cases bvDot mask w <;> cases c <;> rfl
    · rw [show y = shearBitFun p mask c w from rfl, shearBitFun, getLsbD_bvOfFn _ i hi]
      simp [hp]
  right_inv w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let y := shearBitFun p mask c w
    have hy_dot : bvDot mask y = bvDot mask w := bvDot_shearBitFun p mask c hzero w
    change (shearBitFun p mask c y).getLsbD i = w.getLsbD i
    rw [shearBitFun, getLsbD_bvOfFn _ i hi, hy_dot]
    split_ifs with hp
    · rw [show y = shearBitFun p mask c w from rfl, shearBitFun, getLsbD_bvOfFn _ p.1 p.2]
      simp only [ite_true]
      have hpeq : i = p.1 := hp
      rw [hpeq]
      cases w.getLsbD ↑p <;> cases bvDot mask w <;> cases c <;> rfl
    · rw [show y = shearBitFun p mask c w from rfl, shearBitFun, getLsbD_bvOfFn _ i hi]
      simp [hp]

theorem getLsbD_shearBit_eq (p : Fin 40) (mask : BitVec 40) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) (w : BitVec 40) :
    (shearBit p mask c hzero w).getLsbD p.1 = (w.getLsbD p.1 ^^ bvDot mask w ^^ c) := by
  simp [shearBit, shearBitFun]

theorem getLsbD_shearBit_ne (p : Fin 40) (mask : BitVec 40) (c : Bool)
    (hzero : mask.getLsbD p.1 = false) (w : BitVec 40)
    (i : Nat) (hi : i < 40) (hne : i ≠ p.1) :
    (shearBit p mask c hzero w).getLsbD i = w.getLsbD i := by
  simp [shearBit, shearBitFun, hi, hne]

/-! ### Component-wise triangular shear equivalence on 14 pivots -/

/-- Cluster `[29, 110]` shear on pivots `{31, 26, 13}`. -/
def phi5 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  (shearBit ⟨31, by decide⟩ (0x000820a081#40) (bvDot c5b.obsMask (packOut2 out)) (by decide)).trans
    ((shearBit ⟨26, by decide⟩ (0x000000a001#40) (bvDot c5c.obsMask (packOut2 out)) (by decide)).trans
      (shearBit ⟨13, by decide⟩ (0x0000008001#40) false (by decide)))

/-- Cluster `[80, 192]` shear on pivots `{36, 28}` (branched on `c9e0.eval out 0`). -/
def phi9 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  let m36 := if c9e0.eval out 0 then (0x0010000025#40 : BitVec 40) else (0x0000000027#40 : BitVec 40)
  have hz36 : m36.getLsbD 36 = false := by dsimp [m36]; split_ifs <;> decide
  (shearBit ⟨36, by decide⟩ m36 (bvDot c9e2.obsMask (packOut2 out)) hz36).trans
    (shearBit ⟨28, by decide⟩ (0x0000000004#40) (!(bvDot c9e3.obsMask (packOut2 out))) (by decide))

/-- Coupled shear on `[12, 93]` and `[13, 14]` pivots `{8, 29, 25, 24, 23}`. -/
def phi3 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  (shearBit ⟨8, by decide⟩ (0x00001c0000#40) (bvDot c3b.obsMask (packOut2 out)) (by decide)).trans
    ((shearBit ⟨29, by decide⟩ (0x0001000000#40) false (by decide)).trans
      ((shearBit ⟨25, by decide⟩ (0x0001000000#40) false (by decide)).trans
        ((shearBit ⟨24, by decide⟩ (0x0000800000#40) false (by decide)).trans
          (shearBit ⟨23, by decide⟩ (0x0000040000#40) (bvDot c3c.obsMask (packOut2 out)) (by decide)))))

/-- Gate `241` shear on pivots `{39, 12}`. -/
def phi241 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  (shearBit ⟨39, by decide⟩ (0x0000001000#40) false (by decide)).trans
    (shearBit ⟨12, by decide⟩ (0x0#40) (out.2.getLsbD 49) (by decide))

/-- Full 14-pivot invertible affine shear on `BitVec 40` combining all six independent
tetrahedral components. -/
def phiEquiv38 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  (phi5 out).trans ((phi9 out).trans ((phi3 out).trans (phi241 out)))

theorem bvDot_filter_eq {mask w : BitVec 40} {xs : List Nat}
    (hfilt : ((List.range 40).filter fun i => mask.getLsbD i) = xs) :
    bvDot mask w = xs.foldl (fun acc i => acc ^^ w.getLsbD i) false := by
  rw [bvDot_eq_foldl_filter, hfilt]

theorem phi5_preserves (out : Out2) (w : BitVec 40) (i : Nat) (hi : i < 40)
    (h1 : i ≠ 31) (h2 : i ≠ 26) (h3 : i ≠ 13) :
    (phi5 out w).getLsbD i = w.getLsbD i := by
  simp only [phi5, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ i hi h3, getLsbD_shearBit_ne _ _ _ _ _ i hi h2,
    getLsbD_shearBit_ne _ _ _ _ _ i hi h1]

theorem phi9_preserves (out : Out2) (w : BitVec 40) (i : Nat) (hi : i < 40)
    (h1 : i ≠ 36) (h2 : i ≠ 28) :
    (phi9 out w).getLsbD i = w.getLsbD i := by
  simp only [phi9, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ i hi h2, getLsbD_shearBit_ne _ _ _ _ _ i hi h1]

theorem phi3_preserves (out : Out2) (w : BitVec 40) (i : Nat) (hi : i < 40)
    (h1 : i ≠ 8) (h2 : i ≠ 29) (h3 : i ≠ 25) (h4 : i ≠ 24) (h5 : i ≠ 23) :
    (phi3 out w).getLsbD i = w.getLsbD i := by
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ i hi h5, getLsbD_shearBit_ne _ _ _ _ _ i hi h4,
    getLsbD_shearBit_ne _ _ _ _ _ i hi h3, getLsbD_shearBit_ne _ _ _ _ _ i hi h2,
    getLsbD_shearBit_ne _ _ _ _ _ i hi h1]

theorem phi241_preserves (out : Out2) (w : BitVec 40) (i : Nat) (hi : i < 40)
    (h1 : i ≠ 39) (h2 : i ≠ 12) :
    (phi241 out w).getLsbD i = w.getLsbD i := by
  simp only [phi241, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ i hi h2, getLsbD_shearBit_ne _ _ _ _ _ i hi h1]

theorem c9e0_eval_eq (out : Out2) (w : BitVec 40) :
    c9e0.eval out w = c9e0.eval out 0 := by
  simp [c9e0, AffineBit.eval, bvDot_eq_foldl_filter]

theorem phiEquiv38_bit24 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 24 = triCoord0 w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 24 (by decide) (by decide) (by decide)]
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨24, by decide⟩]
  rw [bvDot_filter_eq (xs := [23]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    phi9_preserves _ _ 24 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 23 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 24 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 23 (by decide) (by decide) (by decide) (by decide)]
  unfold triCoord0
  cases w.getLsbD 23 <;> cases w.getLsbD 24 <;> rfl

theorem phiEquiv38_bit19 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 19 = triCoord1 w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 19 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 19 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 19 (by decide) (by decide) (by decide) (by decide)]
  rfl

theorem phiEquiv38_bit25 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 25 = triCoord2 w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 25 (by decide) (by decide) (by decide)]
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 25 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 25 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨25, by decide⟩]
  rw [bvDot_filter_eq (xs := [24]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 25 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 25 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    phi9_preserves _ _ 25 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 24 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 25 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 24 (by decide) (by decide) (by decide) (by decide)]
  unfold triCoord2
  cases w.getLsbD 24 <;> cases w.getLsbD 25 <;> rfl

theorem phiEquiv38_bit29 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 29 = triCoord3 w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 29 (by decide) (by decide) (by decide)]
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 29 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 29 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 29 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨29, by decide⟩]
  rw [bvDot_filter_eq (xs := [24]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 29 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 24 (by decide) (by decide),
    phi9_preserves _ _ 29 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 24 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 29 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 24 (by decide) (by decide) (by decide) (by decide)]
  unfold triCoord3
  cases w.getLsbD 24 <;> cases w.getLsbD 29 <;> rfl

theorem phiEquiv38_bit39 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 39 = triCoord4 w := by
  simp only [phiEquiv38, Equiv.trans_apply, phi241]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 39 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨39, by decide⟩]
  rw [bvDot_filter_eq (xs := [12]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [phi3_preserves _ _ 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi3_preserves _ _ 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 39 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 12 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 39 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 12 (by decide) (by decide) (by decide) (by decide)]
  unfold triCoord4
  cases w.getLsbD 12 <;> cases w.getLsbD 39 <;> rfl

theorem phiEquiv38_bit12 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 12 = triCoord5 out w := by
  simp only [phiEquiv38, Equiv.trans_apply, phi241]
  rw [getLsbD_shearBit_eq ⟨12, by decide⟩]
  rw [bvDot_filter_eq (xs := []) (by decide)]
  simp only [List.foldl_nil, Bool.xor_false]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 12 (by decide) (by decide),
    phi3_preserves _ _ 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 12 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 12 (by decide) (by decide) (by decide) (by decide)]
  unfold triCoord5
  cases out.2.getLsbD 49 <;> cases w.getLsbD 12 <;> rfl

local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

theorem phiEquiv38_bit36 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 36 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 36 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [phi9, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 36 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨36, by decide⟩, c9e0_eval_eq out w]
  rw [AffineBit.eval, AffineBit.eval, AffineBit.eval]
  generalize bvDot c9e2.obsMask (packOut2 out) = obs2
  rw [show c9e1.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor]
  rw [show c9e1.const = false from rfl, show c9e2.const = false from rfl,
    Bool.xor_false, Bool.xor_false]
  rw [bvDot_filter_eq (mask := c9e1.guessMask) (xs := [1, 28]) (by decide)]
  rw [bvDot_filter_eq (mask := c9e2.guessMask) (xs := [0, 1, 2, 5, 36]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  cases hc0 : bvDot c9e0.obsMask (packOut2 out) ^^ bvDot c9e0.guessMask 0 ^^ c9e0.const
  · simp only [Bool.false_and, Bool.xor_false]
    rw [bvDot_filter_eq (xs := [0, 1, 2, 5]) (by decide)]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
    rw [phi5_preserves _ _ 36 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 0 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 1 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 2 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 5 (by decide) (by decide) (by decide) (by decide)]
    ac_rfl
  · simp only [Bool.true_and, ite_true]
    rw [bvDot_filter_eq (xs := [0, 2, 5, 28]) (by decide)]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
    rw [phi5_preserves _ _ 36 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 0 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 2 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 5 (by decide) (by decide) (by decide) (by decide),
      phi5_preserves _ _ 28 (by decide) (by decide) (by decide) (by decide)]
    cases obs2 <;> cases w.getLsbD 0 <;> cases w.getLsbD 1 <;>
      cases w.getLsbD 2 <;> cases w.getLsbD 5 <;> cases w.getLsbD 28 <;>
      cases w.getLsbD 36 <;> rfl

theorem phiEquiv38_bit28 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 28 = !(c9e3.eval out w) := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 28 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [phi9, Equiv.trans_apply]
  rw [getLsbD_shearBit_eq ⟨28, by decide⟩]
  rw [bvDot_filter_eq (xs := [2]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 28 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 2 (by decide) (by decide),
    phi5_preserves _ _ 28 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 2 (by decide) (by decide) (by decide) (by decide)]
  rw [AffineBit.eval, show c9e3.const = false from rfl, Bool.xor_false]
  generalize bvDot c9e3.obsMask (packOut2 out) = obs3
  rw [bvDot_filter_eq (xs := [2, 28]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  cases obs3 <;> cases w.getLsbD 2 <;> cases w.getLsbD 28 <;> rfl

theorem phiEquiv38_bit18 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 18 = c3a.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 18 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 18 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 18 (by decide) (by decide) (by decide) (by decide)]
  rw [AffineBit.eval, show c3a.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor,
    show c3a.const = false from rfl, Bool.xor_false]
  rw [bvDot_filter_eq (xs := [18]) (by decide)]
  simp [List.foldl_cons, List.foldl_nil]

theorem phiEquiv38_bit8 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 8 = c3b.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 8 (by decide) (by decide) (by decide)]
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 8 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 8 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 8 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 8 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨8, by decide⟩]
  rw [bvDot_filter_eq (xs := [18, 19, 20]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [phi9_preserves _ _ 8 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 18 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 19 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 20 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 8 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 18 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 19 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 20 (by decide) (by decide) (by decide) (by decide)]
  rw [AffineBit.eval, show c3b.const = false from rfl, Bool.xor_false]
  generalize bvDot c3b.obsMask (packOut2 out) = obs3b
  rw [bvDot_filter_eq (xs := [8, 18, 19, 20]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  ac_rfl

theorem phiEquiv38_bit23 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 23 = c3c.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 23 (by decide) (by decide) (by decide)]
  simp only [phi3, Equiv.trans_apply]
  rw [getLsbD_shearBit_eq ⟨23, by decide⟩]
  rw [bvDot_filter_eq (xs := [18]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 23 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 18 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 18 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 18 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 18 (by decide) (by decide),
    phi9_preserves _ _ 23 (by decide) (by decide) (by decide),
    phi9_preserves _ _ 18 (by decide) (by decide) (by decide),
    phi5_preserves _ _ 23 (by decide) (by decide) (by decide) (by decide),
    phi5_preserves _ _ 18 (by decide) (by decide) (by decide) (by decide)]
  rw [AffineBit.eval, show c3c.const = false from rfl, Bool.xor_false]
  generalize bvDot c3c.obsMask (packOut2 out) = obs3c
  rw [bvDot_filter_eq (xs := [18, 23]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  ac_rfl

theorem phiEquiv38_bit13 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 13 = c5a.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 13 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 13 (by decide) (by decide) (by decide)]
  simp only [phi5, Equiv.trans_apply]
  rw [getLsbD_shearBit_eq ⟨13, by decide⟩]
  rw [bvDot_filter_eq (xs := [0, 15]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 13 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 13 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 0 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 0 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 15 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 15 (by decide) (by decide)]
  rw [AffineBit.eval, show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor,
    show c5a.const = false from rfl, Bool.xor_false]
  rw [bvDot_filter_eq (xs := [0, 13, 15]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  ac_rfl

theorem phiEquiv38_bit31 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 31 = c5b.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 31 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 31 (by decide) (by decide) (by decide)]
  simp only [phi5, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 31 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 31 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨31, by decide⟩]
  rw [bvDot_filter_eq (xs := [0, 7, 13, 15, 21, 27]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [AffineBit.eval, show c5b.const = false from rfl, Bool.xor_false]
  generalize bvDot c5b.obsMask (packOut2 out) = obs5b
  rw [bvDot_filter_eq (xs := [0, 7, 13, 15, 21, 27, 31]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  ac_rfl

theorem phiEquiv38_bit26 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 26 = c5c.eval out w := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ 26 (by decide) (by decide) (by decide),
    phi3_preserves _ _ 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    phi9_preserves _ _ 26 (by decide) (by decide) (by decide)]
  simp only [phi5, Equiv.trans_apply]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 26 (by decide) (by decide),
    getLsbD_shearBit_eq ⟨26, by decide⟩]
  rw [bvDot_filter_eq (xs := [0, 13, 15]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  rw [getLsbD_shearBit_ne _ _ _ _ _ 26 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 0 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 13 (by decide) (by decide),
    getLsbD_shearBit_ne _ _ _ _ _ 15 (by decide) (by decide)]
  rw [AffineBit.eval, show c5c.const = false from rfl, Bool.xor_false]
  generalize bvDot c5c.obsMask (packOut2 out) = obs5c
  rw [bvDot_filter_eq (xs := [0, 13, 15, 26]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
  ac_rfl

/-! ### Bit-routing `BitVec 40 ≃ BitVec 14 × BitVec 26` and mixed-radix unranker -/

def perm14Order : List Nat :=
  [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26,
    0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 27, 30, 32, 33, 34, 35, 37, 38]

def perm14 (i : Fin 40) : Fin 40 :=
  ⟨perm14Order.getD i.1 0, by fin_cases i <;> decide⟩

def perm14Inv (j : Fin 40) : Fin 40 :=
  ⟨perm14Order.idxOf j.1, by fin_cases j <;> decide⟩

theorem perm14_inv_left (i : Fin 40) : perm14Inv (perm14 i) = i := by
  fin_cases i <;> rfl

theorem perm14_inv_right (j : Fin 40) : perm14 (perm14Inv j) = j := by
  fin_cases j <;> rfl

def permuteEquiv38 : BitVec 40 ≃ BitVec 40 where
  toFun v := bvOfFn fun i => v.getLsbD (perm14 i).1
  invFun v := bvOfFn fun j => v.getLsbD (perm14Inv j).1
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_bvOfFn _ j hj, getLsbD_bvOfFn _ (perm14Inv ⟨j, hj⟩).1 (perm14Inv ⟨j, hj⟩).2]
    congr 1
    exact congrArg Fin.val (perm14_inv_right ⟨j, hj⟩)
  right_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (perm14 ⟨i, hi⟩).1 (perm14 ⟨i, hi⟩).2]
    congr 1
    exact congrArg Fin.val (perm14_inv_left ⟨i, hi⟩)

def splitBv14 (z : BitVec 40) : BitVec 14 × BitVec 26 :=
  (bvOfFn fun i => z.getLsbD i.1, bvOfFn fun i => z.getLsbD (14 + i.1))

def unsplitBv14 (p : BitVec 14 × BitVec 26) : BitVec 40 :=
  bvOfFn fun i => if i.1 < 14 then p.1.getLsbD i.1 else p.2.getLsbD (i.1 - 14)

def splitEquiv14 : BitVec 40 ≃ BitVec 14 × BitVec 26 where
  toFun := splitBv14
  invFun := unsplitBv14
  left_inv z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold unsplitBv14 splitBv14
    rw [getLsbD_bvOfFn _ i hi]
    dsimp only
    split_ifs with h14
    · rw [getLsbD_bvOfFn _ i h14]
    · have hsub : i - 14 < 26 := by omega
      rw [getLsbD_bvOfFn _ (i - 14) hsub]
      dsimp only
      rw [show 14 + (i - 14) = i from by omega]
  right_inv p := by
    rcases p with ⟨u, r⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold splitBv14 unsplitBv14
      rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ i (by omega)]
      simp [hi]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold splitBv14 unsplitBv14
      rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (14 + i) (by omega)]
      simp

/-- Complete coordinate equivalence routing all 14 tetrahedral constraint coordinates into
`BitVec 14` and the 26 remaining unconstrained bits into `BitVec 26`. -/
def totalEquiv38 (out : Out2) : BitVec 40 ≃ BitVec 14 × BitVec 26 :=
  (phiEquiv38 out).trans (permuteEquiv38.trans splitEquiv14)

def Valid14 (u : BitVec 14) : Bool :=
  (!(u.getLsbD 0 && u.getLsbD 1)) &&
  (!(u.getLsbD 2 && u.getLsbD 3)) &&
  (!(u.getLsbD 4 && u.getLsbD 5)) &&
  (!(u.getLsbD 6 && u.getLsbD 7)) &&
  (!(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10)) &&
  (!(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13))

theorem totalEquiv38_coord (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 14) :
    (totalEquiv38 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm14 ⟨j, by omega⟩).1 := by
  simp only [totalEquiv38, Equiv.trans_apply, splitEquiv14, permuteEquiv38]
  dsimp only [Equiv.coe_fn_mk, splitBv14]
  rw [getLsbD_bvOfFn _ j hj, getLsbD_bvOfFn _ j (by omega)]

theorem satisfiesDecomp38_iff_valid14 (out : Out2) (w : BitVec 40) :
    SatisfiesDecomp38 out w ↔ Valid14 (totalEquiv38 out w).1 = true := by
  rw [SatisfiesDecomp38, satisfiesPolytope_tetraConstraints_iff]
  have h0 : (totalEquiv38 out w).1.getLsbD 0 = triCoord0 w := by
    rw [totalEquiv38_coord _ _ 0 (by decide)]; exact phiEquiv38_bit24 out w
  have h1 : (totalEquiv38 out w).1.getLsbD 1 = triCoord1 w := by
    rw [totalEquiv38_coord _ _ 1 (by decide)]; exact phiEquiv38_bit19 out w
  have h2 : (totalEquiv38 out w).1.getLsbD 2 = triCoord2 w := by
    rw [totalEquiv38_coord _ _ 2 (by decide)]; exact phiEquiv38_bit25 out w
  have h3 : (totalEquiv38 out w).1.getLsbD 3 = triCoord3 w := by
    rw [totalEquiv38_coord _ _ 3 (by decide)]; exact phiEquiv38_bit29 out w
  have h4 : (totalEquiv38 out w).1.getLsbD 4 = triCoord4 w := by
    rw [totalEquiv38_coord _ _ 4 (by decide)]; exact phiEquiv38_bit39 out w
  have h5 : (totalEquiv38 out w).1.getLsbD 5 = triCoord5 out w := by
    rw [totalEquiv38_coord _ _ 5 (by decide)]; exact phiEquiv38_bit12 out w
  have h6 : (totalEquiv38 out w).1.getLsbD 6 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
    rw [totalEquiv38_coord _ _ 6 (by decide)]; exact phiEquiv38_bit36 out w
  have h7 : (totalEquiv38 out w).1.getLsbD 7 = !(c9e3.eval out w) := by
    rw [totalEquiv38_coord _ _ 7 (by decide)]; exact phiEquiv38_bit28 out w
  have h8 : (totalEquiv38 out w).1.getLsbD 8 = c3a.eval out w := by
    rw [totalEquiv38_coord _ _ 8 (by decide)]; exact phiEquiv38_bit18 out w
  have h9 : (totalEquiv38 out w).1.getLsbD 9 = c3b.eval out w := by
    rw [totalEquiv38_coord _ _ 9 (by decide)]; exact phiEquiv38_bit8 out w
  have h10 : (totalEquiv38 out w).1.getLsbD 10 = c3c.eval out w := by
    rw [totalEquiv38_coord _ _ 10 (by decide)]; exact phiEquiv38_bit23 out w
  have h11 : (totalEquiv38 out w).1.getLsbD 11 = c5a.eval out w := by
    rw [totalEquiv38_coord _ _ 11 (by decide)]; exact phiEquiv38_bit13 out w
  have h12 : (totalEquiv38 out w).1.getLsbD 12 = c5b.eval out w := by
    rw [totalEquiv38_coord _ _ 12 (by decide)]; exact phiEquiv38_bit31 out w
  have h13 : (totalEquiv38 out w).1.getLsbD 13 = c5c.eval out w := by
    rw [totalEquiv38_coord _ _ 13 (by decide)]; exact phiEquiv38_bit26 out w
  simp only [Valid14, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    InTriangle, Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- Tight worst-case candidate volume from intersecting the six independent components:
`3^4 * 7^2 * 2^26 = 3969 * 2^26 = 266,355,081,216 < 2^38`. -/
public def tetraN38 : Nat := 3969 * 2 ^ 26

/-- Upper bound on the affine + LUT gate cost of `tetraUnrank38` and `tetraUnrank2pow38`. -/
public def tetraMaxGates38 : Nat := 32

/-- 7-entry LUT enumerating all 3-bit triples other than `(true, true, true)`. -/
def tri7LUT (d : Nat) : Bool × Bool × Bool :=
  (d % 2 == 1, (d / 2) % 2 == 1, d / 4 == 1)

theorem tri7LUT_surj (b0 b1 b2 : Bool) (h : (b0 && b1 && b2) = false) :
    ∃ d : Nat, d < 7 ∧ tri7LUT d = (b0, b1, b2) := by
  cases b0 <;> cases b1 <;> cases b2
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · simp at h

/-- Decode an integer `q < 3969` via mixed-radix digits `(3, 3, 3, 3, 7, 7)` into a valid 14-bit
coordinate pattern. -/
def unrankValid14 (q : Nat) : BitVec 14 :=
  let p0 := tri3LUT (q % 3)
  let p1 := tri3LUT ((q / 3) % 3)
  let p2 := tri3LUT ((q / 9) % 3)
  let p3 := tri3LUT ((q / 27) % 3)
  let t4 := tri7LUT ((q / 81) % 7)
  let t5 := tri7LUT (q / 567)
  bvOfFn fun i =>
    if i.1 = 0 then p0.1
    else if i.1 = 1 then p0.2
    else if i.1 = 2 then p1.1
    else if i.1 = 3 then p1.2
    else if i.1 = 4 then p2.1
    else if i.1 = 5 then p2.2
    else if i.1 = 6 then p3.1
    else if i.1 = 7 then p3.2
    else if i.1 = 8 then t4.1
    else if i.1 = 9 then t4.2.1
    else if i.1 = 10 then t4.2.2
    else if i.1 = 11 then t5.1
    else if i.1 = 12 then t5.2.1
    else t5.2.2

theorem unrankValid14_surj (u : BitVec 14) (hu : Valid14 u = true) :
    ∃ q : Nat, q < 3969 ∧ unrankValid14 q = u := by
  simp only [Valid14, Bool.and_eq_true, Bool.not_eq_true'] at hu
  rcases hu with ⟨⟨⟨⟨⟨h01, h23⟩, h45⟩, h67⟩, h810⟩, h1113⟩
  obtain ⟨a0, ha0, hta0⟩ := tri3LUT_surj (u.getLsbD 0) (u.getLsbD 1) h01
  obtain ⟨a1, ha1, hta1⟩ := tri3LUT_surj (u.getLsbD 2) (u.getLsbD 3) h23
  obtain ⟨a2, ha2, hta2⟩ := tri3LUT_surj (u.getLsbD 4) (u.getLsbD 5) h45
  obtain ⟨a3, ha3, hta3⟩ := tri3LUT_surj (u.getLsbD 6) (u.getLsbD 7) h67
  obtain ⟨a4, ha4, hta4⟩ := tri7LUT_surj (u.getLsbD 8) (u.getLsbD 9) (u.getLsbD 10) h810
  obtain ⟨a5, ha5, hta5⟩ := tri7LUT_surj (u.getLsbD 11) (u.getLsbD 12) (u.getLsbD 13) h1113
  let q := a0 + 3 * a1 + 9 * a2 + 27 * a3 + 81 * a4 + 567 * a5
  refine ⟨q, by omega, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold unrankValid14
  rw [getLsbD_bvOfFn _ i hi]
  have hm0 : q % 3 = a0 := by dsimp [q]; omega
  have hm1 : (q / 3) % 3 = a1 := by dsimp [q]; omega
  have hm2 : (q / 9) % 3 = a2 := by dsimp [q]; omega
  have hm3 : (q / 27) % 3 = a3 := by dsimp [q]; omega
  have hm4 : (q / 81) % 7 = a4 := by dsimp [q]; omega
  have hm5 : q / 567 = a5 := by dsimp [q]; omega
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hta0, hta1, hta2, hta3, hta4, hta5, BitVec.getLsbD_eq_getElem hi]
  interval_cases i <;> rfl

/-- Exact bijective unranker mapping `Fin tetraN38` onto all candidates satisfying `SatisfiesDecomp38`. -/
def tetraUnrank38 (out : Out2) (g : Fin tetraN38) : BitVec 40 :=
  (totalEquiv38 out).symm (unrankValid14 (g.1 / 2 ^ 26), BitVec.ofNat 26 (g.1 % 2 ^ 26))

theorem tetraUnrank38_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesDecomp38 out w) :
    ∃ g : Fin tetraN38, tetraUnrank38 out g = w := by
  have hu : Valid14 (totalEquiv38 out w).1 = true := (satisfiesDecomp38_iff_valid14 out w).mp hw
  obtain ⟨q, hq, hqu⟩ := unrankValid14_surj (totalEquiv38 out w).1 hu
  let r := (totalEquiv38 out w).2.toNat
  have hr : r < 2 ^ 26 := BitVec.isLt _
  refine ⟨⟨q * 2 ^ 26 + r, ?_⟩, ?_⟩
  · unfold tetraN38; omega
  · unfold tetraUnrank38
    have hdiv : (q * 2 ^ 26 + r) / 2 ^ 26 = q := by omega
    have hmod : (q * 2 ^ 26 + r) % 2 ^ 26 = r := by omega
    rw [hdiv, hmod, hqu]
    have hof : BitVec.ofNat 26 r = (totalEquiv38 out w).2 := by simp [r]
    rw [hof]
    simp

/-- Verified unranker at the exact candidate volume `tetraN38 = 3969 * 2^26 < 2^38`. -/
def tetraUnranker38 :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      tetraN38 where
  valid := SatisfiesDecomp38
  unrank := tetraUnrank38
  witness_valid s := decomp38_sound s
  unrank_surj := tetraUnrank38_surj

def tetraUnrank38Spec : AffineLUTSpec tetraN38 40 where
  eval := tetraUnrank38
  gateCost := 24

/-- Padded `2^38`-domain unranker extending `tetraUnrank38` by clamping indices at or above
`tetraN38`. -/
def tetraUnrank2pow38 (out : Out2) (g : Fin (2 ^ 38)) : BitVec 40 :=
  if h : g.1 < tetraN38 then tetraUnrank38 out ⟨g.1, h⟩ else tetraUnrank38 out ⟨0, by decide⟩

theorem tetraUnrank2pow38_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesDecomp38 out w) :
    ∃ g : Fin (2 ^ 38), tetraUnrank2pow38 out g = w := by
  obtain ⟨g, hg⟩ := tetraUnrank38_surj out w hw
  have hg38 : g.1 < 2 ^ 38 := Nat.lt_trans g.2 (by decide : tetraN38 < 2 ^ 38)
  refine ⟨⟨g.1, hg38⟩, ?_⟩
  simp [tetraUnrank2pow38, g.2, hg]

/-- Verified unranker over `Fin (2 ^ 38)` extending `tetraUnranker38` by clamping indices at or
above `tetraN38`. -/
def tetraUnranker2pow38 :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      (2 ^ 38) where
  valid := SatisfiesDecomp38
  unrank := tetraUnrank2pow38
  witness_valid s := decomp38_sound s
  unrank_surj := tetraUnrank2pow38_surj

def tetraUnrank2pow38Spec : AffineLUTSpec (2 ^ 38) 40 where
  eval := tetraUnrank2pow38
  gateCost := 24
