module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import all Minecraft.Xoroshiro.StateRecovery.Tetrahedron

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

/-! ### Full 18-bit tetrahedral decomposition (`148,465,778,688 = 35397 * 2^22 ≈ 2^37.1113`) -/

theorem law011_u0v1_u0v0v2 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    (!(u0 ^^ u1) && (u0 ^^ v1) && (u0 ^^ v0 ^^ v2)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

theorem law101_v1_u0u1_u0v0 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    (v1 && !(u0 ^^ u1) && (u0 ^^ v0)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

theorem law111_v1_u1v0_u0u2v0 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    (v1 && (u1 ^^ v0) && (u0 ^^ u2 ^^ v0)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

theorem law101_u1v1_v0v1v2_u0u2v1 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    ((u1 ^^ v1) && !(v0 ^^ v1 ^^ v2) && (u0 ^^ u2 ^^ v1)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

theorem law111_u1_u0v1_u0v0v2 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    (u1 && (u0 ^^ v1) && (u0 ^^ v0 ^^ v2)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

theorem law101_u1_v0v1v2_u0u2v0 (u0 u1 u2 v0 v1 v2 : Bool)
    (hu : InTetrahedron u0 u1 u2) (hv : InTetrahedron v0 v1 v2) :
    (u1 && !(v0 ^^ v1 ^^ v2) && (u0 ^^ u2 ^^ v0)) = false := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;>
    simp_all [InTetrahedron]

def rel142 : CarryRel := .carry3 526 142 206 525
def rel206 : CarryRel := .carry3 654 637 142 653
def rel223 : CarryRel := .carry3 671 590 159 670

def c4f1 : AffineBit 40 :=
  { obsMask := 0x00000000400000000000000000000000#128
    guessMask := 0x0004980100#40
    const := false }

def c4f2 : AffineBit 40 :=
  { obsMask := 0x00000000200000000000000000000000#128
    guessMask := 0x0004000000#40
    const := false }

def c6f0 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x0200008000#40
    const := false }

def c6f2 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x0225000000#40
    const := false }

def c7f1 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x2025000000#40
    const := false }

def c7f2 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000004000#128
    guessMask := 0x0025000000#40
    const := false }

def c10f1 : AffineBit 40 :=
  { obsMask := 0x00000000400000000000000000000000#128
    guessMask := 0x0221980100#40
    const := false }

def c10f2 : AffineBit 40 :=
  { obsMask := 0x00000000200000000000000000000000#128
    guessMask := 0x0221000000#40
    const := false }

def c11f0 : AffineBit 40 :=
  { obsMask := 0x00000000400000000000000000000000#128
    guessMask := 0x2021980100#40
    const := false }

def c11f1 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000004000#128
    guessMask := 0x2000000000#40
    const := false }

def c11f2 : AffineBit 40 :=
  { obsMask := 0x00000000200000000000000000000000#128
    guessMask := 0x2021000000#40
    const := false }

def c12f1 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x2200000000#40
    const := false }

def c12f2 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000004000#128
    guessMask := 0x0200000000#40
    const := false }

def c13f1 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000080000000#128
    guessMask := 0x4000000000#40
    const := false }

def c13f2 : AffineBit 40 :=
  { obsMask := 0x00000000000000000000000000000000#128
    guessMask := 0x4000008000#40
    const := false }

def checkCoupledDecomp148 (gs : List Nat) : Bool :=
  hasCarry xoroshiroSystem.carries rel142 &&
  hasCarry xoroshiroSystem.carries rel206 &&
  hasCarry xoroshiroSystem.carries rel223 &&
  (affineToRowVec gs c4f1 == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel3b).2.1)) &&
  (affineToRowVec gs c4f2 == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel3b).1 ^^^ (carryShiftedRows rel3b).2.2)) &&
  (affineToRowVec gs c6f0 == (carryShiftedRows rel142).2.1) &&
  (affineToRowVec gs c6f2 == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel142).1)) &&
  (affineToRowVec gs c7f1 == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel206).2.1)) &&
  (affineToRowVec gs c7f2 == ((carryShiftedRows rel5a).1 ^^^ (carryShiftedRows rel206).1 ^^^ (carryShiftedRows rel206).2.2)) &&
  (affineToRowVec gs c10f1 == ((carryShiftedRows rel3b).2.1 ^^^ (carryShiftedRows rel142).1)) &&
  (affineToRowVec gs c10f2 == ((carryShiftedRows rel3b).1 ^^^ (carryShiftedRows rel3b).2.2 ^^^ (carryShiftedRows rel142).1)) &&
  (affineToRowVec gs c11f0 == ((carryShiftedRows rel3b).2.1 ^^^ (carryShiftedRows rel206).2.1)) &&
  (affineToRowVec gs c11f1 == ((carryShiftedRows rel206).1 ^^^ (carryShiftedRows rel206).2.1 ^^^ (carryShiftedRows rel206).2.2)) &&
  (affineToRowVec gs c11f2 == ((carryShiftedRows rel3b).1 ^^^ (carryShiftedRows rel3b).2.2 ^^^ (carryShiftedRows rel206).2.1)) &&
  (affineToRowVec gs c12f1 == ((carryShiftedRows rel142).1 ^^^ (carryShiftedRows rel206).2.1)) &&
  (affineToRowVec gs c12f2 == ((carryShiftedRows rel142).1 ^^^ (carryShiftedRows rel206).1 ^^^ (carryShiftedRows rel206).2.2)) &&
  (affineToRowVec gs c13f1 == ((carryShiftedRows rel223).1 ^^^ (carryShiftedRows rel223).2.1 ^^^ (carryShiftedRows rel223).2.2)) &&
  (affineToRowVec gs c13f2 == ((carryShiftedRows rel142).1 ^^^ (carryShiftedRows rel142).2.2 ^^^ (carryShiftedRows rel223).1))

theorem tetraCircOpt_coupled148_valid :
    (tetraCircOpt.any fun c => checkCoupledDecomp148 c.guesses) = true := by
  native_decide

theorem tetraCirc_coupled148_valid : checkCoupledDecomp148 tetraCirc.guesses = true := by
  have hopt : tetraCircOpt = some tetraCirc := (Option.some_get tetraCircOpt_isSome).symm
  have h := tetraCircOpt_coupled148_valid
  rw [hopt] at h
  simpa using h

/-- Full 18-bit tetrahedral relaxation combining `SatisfiesDecomp38` with the remaining seven
2-gate coupled clusters (`[29,93]`, `[29,142]`, `[29,206]`, `[93,142]`, `[93,206]`,
`[142,206]`, `[142,223]`) in Component 2. -/
def SatisfiesDecomp148 (out : Out2) (w : BitVec 40) : Prop :=
  SatisfiesDecomp38 out w ∧
  ((!(c5a.eval out w) && c4f1.eval out w && c4f2.eval out w) = false) ∧
  ((c6f0.eval out w && !(c5a.eval out w) && c6f2.eval out w) = false) ∧
  ((!(c5a.eval out w) && c7f1.eval out w && c7f2.eval out w) = false) ∧
  ((c6f0.eval out w && c10f1.eval out w && c10f2.eval out w) = false) ∧
  ((c11f0.eval out w && !(c11f1.eval out w) && c11f2.eval out w) = false) ∧
  ((c6f0.eval out w && c12f1.eval out w && c12f2.eval out w) = false) ∧
  ((c6f0.eval out w && !(c13f1.eval out w) && c13f2.eval out w) = false)

theorem decomp148_sound (s : In2) :
    SatisfiesDecomp148 (Xoroshiro s)
      ((tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness s) := by
  have h38 := tetraCirc_coupled38_valid
  simp only [checkCoupledDecomp38, Bool.and_eq_true, beq_iff_eq] at h38
  rcases h38 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3b⟩, h5a⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, he5a⟩, _⟩, _⟩
  have h148 := tetraCirc_coupled148_valid
  simp only [checkCoupledDecomp148, Bool.and_eq_true, beq_iff_eq] at h148
  rcases h148 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h142, h206⟩, h223⟩,
    he4f1⟩, he4f2⟩, he6f0⟩, he6f2⟩, he7f1⟩, he7f2⟩, he10f1⟩, he10f2⟩,
    he11f0⟩, he11f1⟩, he11f2⟩, he12f1⟩, he12f2⟩, he13f1⟩, he13f2⟩
  have ht5a := carryShiftedRows_inTetrahedron_proj s rel5a (mem_of_hasCarry_local h5a)
  have ht3b := carryShiftedRows_inTetrahedron_proj s rel3b (mem_of_hasCarry_local h3b)
  have ht142 := carryShiftedRows_inTetrahedron_proj s rel142 (mem_of_hasCarry_local h142)
  have ht206 := carryShiftedRows_inTetrahedron_proj s rel206 (mem_of_hasCarry_local h206)
  have ht223 := carryShiftedRows_inTetrahedron_proj s rel223 (mem_of_hasCarry_local h223)
  refine ⟨decomp38_sound s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5a rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c4f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c4f2 rfl,
      he5a, he4f1, he4f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law011_u0v1_u0v0v2 _ _ _ _ _ _ ht5a ht3b
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c6f0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5a rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c6f2 rfl,
      he6f0, he5a, he6f2]
    rw [gf2Dot_xor, gf2Dot_xor]
    exact law101_v1_u0u1_u0v0 _ _ _ _ _ _ ht5a ht142
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c5a rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c7f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c7f2 rfl,
      he5a, he7f1, he7f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law011_u0v1_u0v0v2 _ _ _ _ _ _ ht5a ht206
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c6f0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c10f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c10f2 rfl,
      he6f0, he10f1, he10f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law111_v1_u1v0_u0u2v0 _ _ _ _ _ _ ht3b ht142
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c11f0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c11f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c11f2 rfl,
      he11f0, he11f1, he11f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law101_u1v1_v0v1v2_u0u2v1 _ _ _ _ _ _ ht3b ht206
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c6f0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c12f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c12f2 rfl,
      he6f0, he12f1, he12f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law111_u1_u0v1_u0v0v2 _ _ _ _ _ _ ht142 ht206
  · rw [affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c6f0 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c13f1 rfl,
      affineBit_eval_witness_eq_gf2Dot tetraCirc tetraCirc_check tetraCirc_guesses_len s c13f2 rfl,
      he6f0, he13f1, he13f2]
    rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_xor, gf2Dot_xor]
    exact law101_u1_v0v1v2_u0u2v0 _ _ _ _ _ _ ht142 ht223

/-! ### Expressing the 15 new forms in `(phiEquiv38 out w, obs4 out)` coordinates -/

theorem foldl_xor_xor (xs : List Nat) (f g : Nat → Bool) (i1 i2 : Bool) :
    xs.foldl (fun acc i => acc ^^ (f i ^^ g i)) (i1 ^^ i2) =
      (xs.foldl (fun acc i => acc ^^ f i) i1 ^^ xs.foldl (fun acc i => acc ^^ g i) i2) := by
  induction xs generalizing i1 i2 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hinit : ((i1 ^^ i2) ^^ (f x ^^ g x)) = ((i1 ^^ f x) ^^ (i2 ^^ g x)) := by ac_rfl
    rw [hinit, ih]

theorem bvDot_xor_mask {n : Nat} (a b v : BitVec n) :
    bvDot (a ^^^ b) v = (bvDot a v ^^ bvDot b v) := by
  unfold bvDot
  have hcongr :
      (List.range n).foldl (fun acc i => acc ^^ ((a ^^^ b).getLsbD i && v.getLsbD i)) false =
        (List.range n).foldl
          (fun acc i => acc ^^ ((a.getLsbD i && v.getLsbD i) ^^ (b.getLsbD i && v.getLsbD i)))
          (false ^^ false) := by
    apply foldl_xor_congr
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases v.getLsbD i <;> rfl
  rw [hcongr, foldl_xor_xor]

theorem bvDot128_filter_eq {mask v : BitVec 128} {xs : List Nat}
    (hfilt : ((List.range 128).filter fun i => mask.getLsbD i) = xs) :
    bvDot mask v = xs.foldl (fun acc i => acc ^^ v.getLsbD i) false := by
  rw [bvDot_eq_foldl_filter, hfilt]

theorem phiEquiv38_preserves_untouched (out : Out2) (w : BitVec 40) (i : Nat) (hi : i < 40)
    (h241a : i ≠ 39) (h241b : i ≠ 12)
    (h3a : i ≠ 8) (h3b : i ≠ 29) (h3c : i ≠ 25) (h3d : i ≠ 24) (h3e : i ≠ 23)
    (h9a : i ≠ 36) (h9b : i ≠ 28)
    (h5a : i ≠ 31) (h5b : i ≠ 26) (h5c : i ≠ 13) :
    (phiEquiv38 out w).getLsbD i = w.getLsbD i := by
  simp only [phiEquiv38, Equiv.trans_apply]
  rw [phi241_preserves _ _ i hi h241a h241b,
    phi3_preserves _ _ i hi h3a h3b h3c h3d h3e,
    phi9_preserves _ _ i hi h9a h9b,
    phi5_preserves _ _ i hi h5a h5b h5c]

theorem phiEquiv38_bit15 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 15 = w.getLsbD 15 :=
  phiEquiv38_preserves_untouched out w 15 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem phiEquiv38_bit33 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 33 = w.getLsbD 33 :=
  phiEquiv38_preserves_untouched out w 33 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem phiEquiv38_bit37 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 37 = w.getLsbD 37 :=
  phiEquiv38_preserves_untouched out w 37 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem phiEquiv38_bit38 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 38 = w.getLsbD 38 :=
  phiEquiv38_preserves_untouched out w 38 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The 4 observation bits `(o93, o110, o14, o31)` of `packOut2 out` governing Component 2. -/
def obs4 (out : Out2) : BitVec 4 :=
  bvOfFn fun i =>
    if i.1 = 0 then (packOut2 out).getLsbD 93
    else if i.1 = 1 then (packOut2 out).getLsbD 110
    else if i.1 = 2 then (packOut2 out).getLsbD 14
    else (packOut2 out).getLsbD 31

@[simp] theorem obs4_bit0 (out : Out2) : (obs4 out).getLsbD 0 = (packOut2 out).getLsbD 93 := by
  simp [obs4]
@[simp] theorem obs4_bit1 (out : Out2) : (obs4 out).getLsbD 1 = (packOut2 out).getLsbD 110 := by
  simp [obs4]
@[simp] theorem obs4_bit2 (out : Out2) : (obs4 out).getLsbD 2 = (packOut2 out).getLsbD 14 := by
  simp [obs4]
@[simp] theorem obs4_bit3 (out : Out2) : (obs4 out).getLsbD 3 = (packOut2 out).getLsbD 31 := by
  simp [obs4]

theorem bool_xor_cancel_2 (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem c4f1_eq (out : Out2) (w : BitVec 40) :
    c4f1.eval out w =
      ((phiEquiv38 out w).getLsbD 8 ^^ (phiEquiv38 out w).getLsbD 23 ^^
       (phiEquiv38 out w).getLsbD 13 ^^ (phiEquiv38 out w).getLsbD 26 ^^
       (obs4 out).getLsbD 0 ^^ (obs4 out).getLsbD 1) := by
  rw [phiEquiv38_bit8, phiEquiv38_bit23, phiEquiv38_bit13, phiEquiv38_bit26, obs4_bit0, obs4_bit1]
  simp only [AffineBit.eval]
  rw [show c4f1.guessMask = c3b.guessMask ^^^ c3c.guessMask ^^^ c5a.guessMask ^^^ c5c.guessMask from by decide]
  rw [bvDot_xor_mask, bvDot_xor_mask, bvDot_xor_mask]
  rw [show c4f1.obsMask = c3b.obsMask from rfl,
    show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs]
  rw [bvDot128_filter_eq (mask := c3c.obsMask) (xs := [93]) (by decide),
    bvDot128_filter_eq (mask := c5c.obsMask) (xs := [110]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c4f1.const = false from rfl, show c3b.const = false from rfl,
    show c3c.const = false from rfl, show c5a.const = false from rfl,
    show c5c.const = false from rfl]
  generalize bvDot c3b.obsMask (packOut2 out) = o94
  generalize (packOut2 out).getLsbD 93 = o93
  generalize (packOut2 out).getLsbD 110 = o110
  generalize bvDot c3b.guessMask w = g1
  generalize bvDot c3c.guessMask w = g2
  generalize bvDot c5a.guessMask w = g3
  generalize bvDot c5c.guessMask w = g4
  have hl : (o94 ^^ g1 ^^ (o93 ^^ g2) ^^ g3 ^^ (o110 ^^ g4) ^^ o93 ^^ o110) =
      ((o93 ^^ o93) ^^ (o110 ^^ o110) ^^ (o94 ^^ (g1 ^^ g2 ^^ g3 ^^ g4))) := by ac_rfl
  rw [hl, Bool.xor_self, Bool.xor_self, Bool.false_xor, Bool.false_xor]

theorem c4f2_eq (out : Out2) (w : BitVec 40) :
    c4f2.eval out w =
      ((phiEquiv38 out w).getLsbD 13 ^^ (phiEquiv38 out w).getLsbD 26 ^^
       (obs4 out).getLsbD 0 ^^ (obs4 out).getLsbD 1) := by
  rw [phiEquiv38_bit13, phiEquiv38_bit26, obs4_bit0, obs4_bit1]
  simp only [AffineBit.eval]
  rw [show c4f2.guessMask = c5a.guessMask ^^^ c5c.guessMask from by decide, bvDot_xor_mask]
  rw [show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    bvDot128_filter_eq (mask := c4f2.obsMask) (xs := [93]) (by decide),
    bvDot128_filter_eq (mask := c5c.obsMask) (xs := [110]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c4f2.const = false from rfl, show c5a.const = false from rfl,
    show c5c.const = false from rfl]
  generalize (packOut2 out).getLsbD 93 = o93
  generalize (packOut2 out).getLsbD 110 = o110
  generalize bvDot c5a.guessMask w = g1
  generalize bvDot c5c.guessMask w = g2
  have hl : (g1 ^^ (o110 ^^ g2) ^^ o93 ^^ o110) = ((o110 ^^ o110) ^^ (o93 ^^ (g1 ^^ g2))) := by
    ac_rfl
  rw [hl, Bool.xor_self, Bool.false_xor]

theorem c6f0_eq (out : Out2) (w : BitVec 40) :
    c6f0.eval out w = ((phiEquiv38 out w).getLsbD 15 ^^ (phiEquiv38 out w).getLsbD 33) := by
  rw [phiEquiv38_bit15, phiEquiv38_bit33]
  rw [AffineBit.eval, show c6f0.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor,
    show c6f0.const = false from rfl, Bool.xor_false]
  rw [bvDot_filter_eq (xs := [15, 33]) (by decide)]
  simp [List.foldl_cons, List.foldl_nil]

theorem c6f2_eq (out : Out2) (w : BitVec 40) :
    c6f2.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 13 ^^
       (phiEquiv38 out w).getLsbD 26 ^^ (phiEquiv38 out w).getLsbD 33 ^^ (obs4 out).getLsbD 1) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit13, phiEquiv38_bit26, phiEquiv38_bit33, obs4_bit1]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [show c6f2.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    bvDot128_filter_eq (mask := c5c.obsMask) (xs := [110]) (by decide),
    bvDot_filter_eq (mask := c6f2.guessMask) (xs := [24, 26, 29, 33]) (by decide),
    bvDot_filter_eq (mask := c5a.guessMask) (xs := [0, 13, 15]) (by decide),
    bvDot_filter_eq (mask := c5c.guessMask) (xs := [0, 13, 15, 26]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c6f2.const = false from rfl, show c5a.const = false from rfl,
    show c5c.const = false from rfl]
  generalize (packOut2 out).getLsbD 110 = o110
  generalize w.getLsbD 0 = b0; generalize w.getLsbD 13 = b13; generalize w.getLsbD 15 = b15
  generalize w.getLsbD 24 = b24; generalize w.getLsbD 26 = b26; generalize w.getLsbD 29 = b29
  generalize w.getLsbD 33 = b33
  have hl :
      ((b24 ^^ b29) ^^ (b0 ^^ b13 ^^ b15) ^^ (o110 ^^ (b0 ^^ b13 ^^ b15 ^^ b26)) ^^ b33 ^^ o110) =
        ((b0 ^^ b0) ^^ (b13 ^^ b13) ^^ (b15 ^^ b15) ^^ (o110 ^^ o110) ^^
          (b24 ^^ b26 ^^ b29 ^^ b33)) := by ac_rfl
  rw [hl]
  simp only [Bool.xor_self, Bool.false_xor]

theorem c7f1_eq (out : Out2) (w : BitVec 40) :
    c7f1.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 13 ^^
       (phiEquiv38 out w).getLsbD 26 ^^ (phiEquiv38 out w).getLsbD 37 ^^ (obs4 out).getLsbD 1) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit13, phiEquiv38_bit26, phiEquiv38_bit37, obs4_bit1]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [show c7f1.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    bvDot128_filter_eq (mask := c5c.obsMask) (xs := [110]) (by decide),
    bvDot_filter_eq (mask := c7f1.guessMask) (xs := [24, 26, 29, 37]) (by decide),
    bvDot_filter_eq (mask := c5a.guessMask) (xs := [0, 13, 15]) (by decide),
    bvDot_filter_eq (mask := c5c.guessMask) (xs := [0, 13, 15, 26]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c7f1.const = false from rfl, show c5a.const = false from rfl,
    show c5c.const = false from rfl]
  generalize (packOut2 out).getLsbD 110 = o110
  generalize w.getLsbD 0 = b0; generalize w.getLsbD 13 = b13; generalize w.getLsbD 15 = b15
  generalize w.getLsbD 24 = b24; generalize w.getLsbD 26 = b26; generalize w.getLsbD 29 = b29
  generalize w.getLsbD 37 = b37
  have hl :
      ((b24 ^^ b29) ^^ (b0 ^^ b13 ^^ b15) ^^ (o110 ^^ (b0 ^^ b13 ^^ b15 ^^ b26)) ^^ b37 ^^ o110) =
        ((b0 ^^ b0) ^^ (b13 ^^ b13) ^^ (b15 ^^ b15) ^^ (o110 ^^ o110) ^^
          (b24 ^^ b26 ^^ b29 ^^ b37)) := by ac_rfl
  rw [hl]
  simp only [Bool.xor_self, Bool.false_xor]

theorem c7f2_eq (out : Out2) (w : BitVec 40) :
    c7f2.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 13 ^^
       (phiEquiv38 out w).getLsbD 26 ^^ (obs4 out).getLsbD 2 ^^ (obs4 out).getLsbD 1) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit13, phiEquiv38_bit26, obs4_bit2, obs4_bit1]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [show c5a.obsMask = 0x0#128 from rfl, bvDot_zero_obs,
    bvDot128_filter_eq (mask := c7f2.obsMask) (xs := [14]) (by decide),
    bvDot128_filter_eq (mask := c5c.obsMask) (xs := [110]) (by decide),
    bvDot_filter_eq (mask := c7f2.guessMask) (xs := [24, 26, 29]) (by decide),
    bvDot_filter_eq (mask := c5a.guessMask) (xs := [0, 13, 15]) (by decide),
    bvDot_filter_eq (mask := c5c.guessMask) (xs := [0, 13, 15, 26]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c7f2.const = false from rfl, show c5a.const = false from rfl,
    show c5c.const = false from rfl]
  generalize (packOut2 out).getLsbD 14 = o14; generalize (packOut2 out).getLsbD 110 = o110
  generalize w.getLsbD 0 = b0; generalize w.getLsbD 13 = b13; generalize w.getLsbD 15 = b15
  generalize w.getLsbD 24 = b24; generalize w.getLsbD 26 = b26; generalize w.getLsbD 29 = b29
  have hl :
      ((b24 ^^ b29) ^^ (b0 ^^ b13 ^^ b15) ^^ (o110 ^^ (b0 ^^ b13 ^^ b15 ^^ b26)) ^^ o14 ^^ o110) =
        ((b0 ^^ b0) ^^ (b13 ^^ b13) ^^ (b15 ^^ b15) ^^ (o110 ^^ o110) ^^
          (o14 ^^ (b24 ^^ b26 ^^ b29))) := by ac_rfl
  rw [hl]
  simp only [Bool.xor_self, Bool.false_xor]

theorem c10f1_eq (out : Out2) (w : BitVec 40) :
    c10f1.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 8 ^^
       (phiEquiv38 out w).getLsbD 23 ^^ (phiEquiv38 out w).getLsbD 33 ^^ (obs4 out).getLsbD 0) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit8, phiEquiv38_bit23, phiEquiv38_bit33, obs4_bit0]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [show c10f1.obsMask = c3b.obsMask from rfl,
    bvDot128_filter_eq (mask := c3c.obsMask) (xs := [93]) (by decide),
    bvDot_filter_eq (mask := c10f1.guessMask) (xs := [8, 19, 20, 23, 24, 29, 33]) (by decide),
    bvDot_filter_eq (mask := c3b.guessMask) (xs := [8, 18, 19, 20]) (by decide),
    bvDot_filter_eq (mask := c3c.guessMask) (xs := [18, 23]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c10f1.const = false from rfl, show c3b.const = false from rfl,
    show c3c.const = false from rfl]
  generalize bvDot c3b.obsMask (packOut2 out) = o94
  generalize (packOut2 out).getLsbD 93 = o93
  generalize w.getLsbD 8 = b8; generalize w.getLsbD 18 = b18; generalize w.getLsbD 19 = b19
  generalize w.getLsbD 20 = b20; generalize w.getLsbD 23 = b23; generalize w.getLsbD 24 = b24
  generalize w.getLsbD 29 = b29; generalize w.getLsbD 33 = b33
  have hl :
      ((b24 ^^ b29) ^^ (o94 ^^ (b8 ^^ b18 ^^ b19 ^^ b20)) ^^ (o93 ^^ (b18 ^^ b23)) ^^ b33 ^^ o93) =
        ((b18 ^^ b18) ^^ (o93 ^^ o93) ^^ (o94 ^^ (b8 ^^ b19 ^^ b20 ^^ b23 ^^ b24 ^^ b29 ^^ b33))) := by
    ac_rfl
  rw [hl, Bool.xor_self, Bool.xor_self]
  ac_rfl

theorem c10f2_eq (out : Out2) (w : BitVec 40) :
    c10f2.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 33 ^^ (obs4 out).getLsbD 0) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit33, obs4_bit0]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [bvDot128_filter_eq (mask := c10f2.obsMask) (xs := [93]) (by decide),
    bvDot_filter_eq (mask := c10f2.guessMask) (xs := [24, 29, 33]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c10f2.const = false from rfl]
  ac_rfl

theorem c11f0_eq (out : Out2) (w : BitVec 40) :
    c11f0.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 8 ^^
       (phiEquiv38 out w).getLsbD 23 ^^ (phiEquiv38 out w).getLsbD 37 ^^ (obs4 out).getLsbD 0) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit8, phiEquiv38_bit23, phiEquiv38_bit37, obs4_bit0]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [show c11f0.obsMask = c3b.obsMask from rfl,
    bvDot128_filter_eq (mask := c3c.obsMask) (xs := [93]) (by decide),
    bvDot_filter_eq (mask := c11f0.guessMask) (xs := [8, 19, 20, 23, 24, 29, 37]) (by decide),
    bvDot_filter_eq (mask := c3b.guessMask) (xs := [8, 18, 19, 20]) (by decide),
    bvDot_filter_eq (mask := c3c.guessMask) (xs := [18, 23]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c11f0.const = false from rfl, show c3b.const = false from rfl,
    show c3c.const = false from rfl]
  generalize bvDot c3b.obsMask (packOut2 out) = o94
  generalize (packOut2 out).getLsbD 93 = o93
  generalize w.getLsbD 8 = b8; generalize w.getLsbD 18 = b18; generalize w.getLsbD 19 = b19
  generalize w.getLsbD 20 = b20; generalize w.getLsbD 23 = b23; generalize w.getLsbD 24 = b24
  generalize w.getLsbD 29 = b29; generalize w.getLsbD 37 = b37
  have hl :
      ((b24 ^^ b29) ^^ (o94 ^^ (b8 ^^ b18 ^^ b19 ^^ b20)) ^^ (o93 ^^ (b18 ^^ b23)) ^^ b37 ^^ o93) =
        ((b18 ^^ b18) ^^ (o93 ^^ o93) ^^ (o94 ^^ (b8 ^^ b19 ^^ b20 ^^ b23 ^^ b24 ^^ b29 ^^ b37))) := by
    ac_rfl
  rw [hl, Bool.xor_self, Bool.xor_self]
  ac_rfl

theorem c11f1_eq (out : Out2) (w : BitVec 40) :
    c11f1.eval out w = ((phiEquiv38 out w).getLsbD 37 ^^ (obs4 out).getLsbD 2) := by
  rw [phiEquiv38_bit37, obs4_bit2]
  simp only [AffineBit.eval]
  rw [bvDot128_filter_eq (mask := c11f1.obsMask) (xs := [14]) (by decide),
    bvDot_filter_eq (mask := c11f1.guessMask) (xs := [37]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c11f1.const = false from rfl]
  ac_rfl

theorem c11f2_eq (out : Out2) (w : BitVec 40) :
    c11f2.eval out w =
      ((phiEquiv38 out w).getLsbD 29 ^^ (phiEquiv38 out w).getLsbD 37 ^^ (obs4 out).getLsbD 0) := by
  rw [phiEquiv38_bit29, phiEquiv38_bit37, obs4_bit0]
  unfold triCoord3
  simp only [AffineBit.eval]
  rw [bvDot128_filter_eq (mask := c11f2.obsMask) (xs := [93]) (by decide),
    bvDot_filter_eq (mask := c11f2.guessMask) (xs := [24, 29, 37]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c11f2.const = false from rfl]
  ac_rfl

theorem c12f1_eq (out : Out2) (w : BitVec 40) :
    c12f1.eval out w = ((phiEquiv38 out w).getLsbD 33 ^^ (phiEquiv38 out w).getLsbD 37) := by
  rw [phiEquiv38_bit33, phiEquiv38_bit37]
  rw [AffineBit.eval, show c12f1.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor,
    show c12f1.const = false from rfl, Bool.xor_false]
  rw [bvDot_filter_eq (mask := c12f1.guessMask) (xs := [33, 37]) (by decide)]
  simp [List.foldl_cons, List.foldl_nil]

theorem c12f2_eq (out : Out2) (w : BitVec 40) :
    c12f2.eval out w = ((phiEquiv38 out w).getLsbD 33 ^^ (obs4 out).getLsbD 2) := by
  rw [phiEquiv38_bit33, obs4_bit2]
  simp only [AffineBit.eval]
  rw [bvDot128_filter_eq (mask := c12f2.obsMask) (xs := [14]) (by decide),
    bvDot_filter_eq (mask := c12f2.guessMask) (xs := [33]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c12f2.const = false from rfl]
  ac_rfl

theorem c13f1_eq (out : Out2) (w : BitVec 40) :
    c13f1.eval out w = ((phiEquiv38 out w).getLsbD 38 ^^ (obs4 out).getLsbD 3) := by
  rw [phiEquiv38_bit38, obs4_bit3]
  simp only [AffineBit.eval]
  rw [bvDot128_filter_eq (mask := c13f1.obsMask) (xs := [31]) (by decide),
    bvDot_filter_eq (mask := c13f1.guessMask) (xs := [38]) (by decide)]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false,
    show c13f1.const = false from rfl]
  ac_rfl

theorem c13f2_eq (out : Out2) (w : BitVec 40) :
    c13f2.eval out w = ((phiEquiv38 out w).getLsbD 15 ^^ (phiEquiv38 out w).getLsbD 38) := by
  rw [phiEquiv38_bit15, phiEquiv38_bit38]
  rw [AffineBit.eval, show c13f2.obsMask = 0x0#128 from rfl, bvDot_zero_obs, Bool.false_xor,
    show c13f2.const = false from rfl, Bool.xor_false]
  rw [bvDot_filter_eq (mask := c13f2.guessMask) (xs := [15, 38]) (by decide)]
  simp [List.foldl_cons, List.foldl_nil]

/-! ### Routing `BitVec 40 ≃ BitVec 6 × BitVec 12 × BitVec 22` and 148,465,778,688 unranker -/

def perm18Order : List Nat :=
  [24, 19, 39, 12, 36, 28,
   25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38,
   0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 17, 20, 21, 22, 27, 30, 32, 34, 35]

def perm18 (i : Fin 40) : Fin 40 :=
  ⟨perm18Order.getD i.1 0, by fin_cases i <;> decide⟩

def perm18Inv (j : Fin 40) : Fin 40 :=
  ⟨perm18Order.idxOf j.1, by fin_cases j <;> decide⟩

theorem perm18_inv_left (i : Fin 40) : perm18Inv (perm18 i) = i := by
  fin_cases i <;> rfl

theorem perm18_inv_right (j : Fin 40) : perm18 (perm18Inv j) = j := by
  fin_cases j <;> rfl

def permuteEquiv148 : BitVec 40 ≃ BitVec 40 where
  toFun v := bvOfFn fun i => v.getLsbD (perm18 i).1
  invFun v := bvOfFn fun j => v.getLsbD (perm18Inv j).1
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_bvOfFn _ j hj, getLsbD_bvOfFn _ (perm18Inv ⟨j, hj⟩).1 (perm18Inv ⟨j, hj⟩).2]
    congr 1
    exact congrArg Fin.val (perm18_inv_right ⟨j, hj⟩)
  right_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (perm18 ⟨i, hi⟩).1 (perm18 ⟨i, hi⟩).2]
    congr 1
    exact congrArg Fin.val (perm18_inv_left ⟨i, hi⟩)

def splitBv18 (z : BitVec 40) : BitVec 6 × BitVec 12 × BitVec 22 :=
  (bvOfFn fun i => z.getLsbD i.1,
   bvOfFn fun i => z.getLsbD (6 + i.1),
   bvOfFn fun i => z.getLsbD (18 + i.1))

def unsplitBv18 (p : BitVec 6 × BitVec 12 × BitVec 22) : BitVec 40 :=
  bvOfFn fun i =>
    if i.1 < 6 then p.1.getLsbD i.1
    else if i.1 < 18 then p.2.1.getLsbD (i.1 - 6)
    else p.2.2.getLsbD (i.1 - 18)

def splitEquiv18 : BitVec 40 ≃ BitVec 6 × BitVec 12 × BitVec 22 where
  toFun := splitBv18
  invFun := unsplitBv18
  left_inv z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold unsplitBv18 splitBv18
    rw [getLsbD_bvOfFn _ i hi]
    dsimp only
    split_ifs with h6 h18
    · rw [getLsbD_bvOfFn _ i h6]
    · have hsub : i - 6 < 12 := by omega
      rw [getLsbD_bvOfFn _ (i - 6) hsub]
      dsimp only
      rw [show 6 + (i - 6) = i from by omega]
    · have hsub : i - 18 < 22 := by omega
      rw [getLsbD_bvOfFn _ (i - 18) hsub]
      dsimp only
      rw [show 18 + (i - 18) = i from by omega]
  right_inv p := by
    rcases p with ⟨u6, u12, r22⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold splitBv18 unsplitBv18
      rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ i (by omega)]
      simp [hi]
    · apply Prod.ext
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        unfold splitBv18 unsplitBv18
        rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (6 + i) (by omega)]
        dsimp only
        simp [show ¬(6 + i < 6) from by omega, show 6 + i < 18 from by omega,
          show 6 + i - 6 = i from by omega]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        unfold splitBv18 unsplitBv18
        rw [getLsbD_bvOfFn _ i hi, getLsbD_bvOfFn _ (18 + i) (by omega)]
        dsimp only
        simp [show ¬(18 + i < 6) from by omega, show ¬(18 + i < 18) from by omega,
          show 18 + i - 18 = i from by omega]

/-- Complete coordinate equivalence routing the 3 independent triangles into `BitVec 6`, the 12
Component 2 coordinates into `BitVec 12`, and the 22 free bits into `BitVec 22`. -/
def totalEquiv148 (out : Out2) : BitVec 40 ≃ BitVec 6 × BitVec 12 × BitVec 22 :=
  (phiEquiv38 out).trans (permuteEquiv148.trans splitEquiv18)

theorem totalEquiv148_fst (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 6) :
    (totalEquiv148 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm18 ⟨j, by omega⟩).1 := by
  simp only [totalEquiv148, Equiv.trans_apply, splitEquiv18, permuteEquiv148]
  dsimp only [Equiv.coe_fn_mk, splitBv18]
  rw [getLsbD_bvOfFn _ j hj, getLsbD_bvOfFn _ j (by omega)]

theorem totalEquiv148_snd (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 12) :
    (totalEquiv148 out w).2.1.getLsbD j =
      (phiEquiv38 out w).getLsbD (perm18 ⟨6 + j, by omega⟩).1 := by
  simp only [totalEquiv148, Equiv.trans_apply, splitEquiv18, permuteEquiv148]
  dsimp only [Equiv.coe_fn_mk, splitBv18]
  rw [getLsbD_bvOfFn _ j hj, getLsbD_bvOfFn _ (6 + j) (by omega)]

/-- Validity of a 12-bit Component 2 vector given the 4 observation bits `obs4 out`. -/
def comp2Valid (o : BitVec 4) (u : BitVec 12) : Bool :=
  let v25 := u.getLsbD 0
  let v29 := u.getLsbD 1
  let v18 := u.getLsbD 2
  let v8  := u.getLsbD 3
  let v23 := u.getLsbD 4
  let v13 := u.getLsbD 5
  let v31 := u.getLsbD 6
  let v26 := u.getLsbD 7
  let v15 := u.getLsbD 8
  let v33 := u.getLsbD 9
  let v37 := u.getLsbD 10
  let v38 := u.getLsbD 11
  let o93  := o.getLsbD 0
  let o110 := o.getLsbD 1
  let o14  := o.getLsbD 2
  let o31  := o.getLsbD 3
  (!(v25 && v29)) &&
  (!(v18 && v8 && v23)) &&
  (!(v13 && v31 && v26)) &&
  (!(!v13 && (v8 ^^ v23 ^^ v13 ^^ v26 ^^ o93 ^^ o110) && (v13 ^^ v26 ^^ o93 ^^ o110))) &&
  (!((v15 ^^ v33) && !v13 && (v29 ^^ v13 ^^ v26 ^^ v33 ^^ o110))) &&
  (!(!v13 && (v29 ^^ v13 ^^ v26 ^^ v37 ^^ o110) && (v29 ^^ v13 ^^ v26 ^^ o14 ^^ o110))) &&
  (!((v15 ^^ v33) && (v29 ^^ v8 ^^ v23 ^^ v33 ^^ o93) && (v29 ^^ v33 ^^ o93))) &&
  (!((v29 ^^ v8 ^^ v23 ^^ v37 ^^ o93) && !(v37 ^^ o14) && (v29 ^^ v37 ^^ o93))) &&
  (!((v15 ^^ v33) && (v33 ^^ v37) && (v33 ^^ o14))) &&
  (!((v15 ^^ v33) && !(v38 ^^ o31) && (v15 ^^ v38)))

theorem satisfiesDecomp148_iff (out : Out2) (w : BitVec 40) :
    SatisfiesDecomp148 out w ↔
      Valid6 (totalEquiv148 out w).1 = true ∧
      comp2Valid (obs4 out) (totalEquiv148 out w).2.1 = true := by
  have ht0 : (totalEquiv148 out w).1.getLsbD 0 = triCoord0 w := by
    rw [totalEquiv148_fst _ _ 0 (by decide)]; exact phiEquiv38_bit24 out w
  have ht1 : (totalEquiv148 out w).1.getLsbD 1 = triCoord1 w := by
    rw [totalEquiv148_fst _ _ 1 (by decide)]; exact phiEquiv38_bit19 out w
  have ht2 : (totalEquiv148 out w).1.getLsbD 2 = triCoord4 w := by
    rw [totalEquiv148_fst _ _ 2 (by decide)]; exact phiEquiv38_bit39 out w
  have ht3 : (totalEquiv148 out w).1.getLsbD 3 = triCoord5 out w := by
    rw [totalEquiv148_fst _ _ 3 (by decide)]; exact phiEquiv38_bit12 out w
  have ht4 : (totalEquiv148 out w).1.getLsbD 4 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
    rw [totalEquiv148_fst _ _ 4 (by decide)]; exact phiEquiv38_bit36 out w
  have ht5 : (totalEquiv148 out w).1.getLsbD 5 = !(c9e3.eval out w) := by
    rw [totalEquiv148_fst _ _ 5 (by decide)]; exact phiEquiv38_bit28 out w
  have hm0 : (totalEquiv148 out w).2.1.getLsbD 0 = triCoord2 w := by
    rw [totalEquiv148_snd _ _ 0 (by decide)]; exact phiEquiv38_bit25 out w
  have hm1 : (totalEquiv148 out w).2.1.getLsbD 1 = triCoord3 w := by
    rw [totalEquiv148_snd _ _ 1 (by decide)]; exact phiEquiv38_bit29 out w
  have hm2 : (totalEquiv148 out w).2.1.getLsbD 2 = c3a.eval out w := by
    rw [totalEquiv148_snd _ _ 2 (by decide)]; exact phiEquiv38_bit18 out w
  have hm3 : (totalEquiv148 out w).2.1.getLsbD 3 = c3b.eval out w := by
    rw [totalEquiv148_snd _ _ 3 (by decide)]; exact phiEquiv38_bit8 out w
  have hm4 : (totalEquiv148 out w).2.1.getLsbD 4 = c3c.eval out w := by
    rw [totalEquiv148_snd _ _ 4 (by decide)]; exact phiEquiv38_bit23 out w
  have hm5 : (totalEquiv148 out w).2.1.getLsbD 5 = c5a.eval out w := by
    rw [totalEquiv148_snd _ _ 5 (by decide)]; exact phiEquiv38_bit13 out w
  have hm6 : (totalEquiv148 out w).2.1.getLsbD 6 = c5b.eval out w := by
    rw [totalEquiv148_snd _ _ 6 (by decide)]; exact phiEquiv38_bit31 out w
  have hm7 : (totalEquiv148 out w).2.1.getLsbD 7 = c5c.eval out w := by
    rw [totalEquiv148_snd _ _ 7 (by decide)]; exact phiEquiv38_bit26 out w
  have hm8 : (totalEquiv148 out w).2.1.getLsbD 8 = (phiEquiv38 out w).getLsbD 15 := by
    rw [totalEquiv148_snd _ _ 8 (by decide)]; rfl
  have hm9 : (totalEquiv148 out w).2.1.getLsbD 9 = (phiEquiv38 out w).getLsbD 33 := by
    rw [totalEquiv148_snd _ _ 9 (by decide)]; rfl
  have hm10 : (totalEquiv148 out w).2.1.getLsbD 10 = (phiEquiv38 out w).getLsbD 37 := by
    rw [totalEquiv148_snd _ _ 10 (by decide)]; rfl
  have hm11 : (totalEquiv148 out w).2.1.getLsbD 11 = (phiEquiv38 out w).getLsbD 38 := by
    rw [totalEquiv148_snd _ _ 11 (by decide)]; rfl
  have hc41 : c4f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 3 ^^ (totalEquiv148 out w).2.1.getLsbD 4 ^^
       (totalEquiv148 out w).2.1.getLsbD 5 ^^ (totalEquiv148 out w).2.1.getLsbD 7 ^^
       (obs4 out).getLsbD 0 ^^ (obs4 out).getLsbD 1) := by
    rw [hm3, hm4, hm5, hm7, ← phiEquiv38_bit8, ← phiEquiv38_bit23, ← phiEquiv38_bit13, ← phiEquiv38_bit26]
    exact c4f1_eq out w
  have hc42 : c4f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 5 ^^ (totalEquiv148 out w).2.1.getLsbD 7 ^^
       (obs4 out).getLsbD 0 ^^ (obs4 out).getLsbD 1) := by
    rw [hm5, hm7, ← phiEquiv38_bit13, ← phiEquiv38_bit26]; exact c4f2_eq out w
  have hc60 : c6f0.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 8 ^^ (totalEquiv148 out w).2.1.getLsbD 9) := by
    rw [hm8, hm9]; exact c6f0_eq out w
  have hc62 : c6f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 5 ^^
       (totalEquiv148 out w).2.1.getLsbD 7 ^^ (totalEquiv148 out w).2.1.getLsbD 9 ^^
       (obs4 out).getLsbD 1) := by
    rw [hm1, hm5, hm7, hm9, ← phiEquiv38_bit29, ← phiEquiv38_bit13, ← phiEquiv38_bit26]
    exact c6f2_eq out w
  have hc71 : c7f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 5 ^^
       (totalEquiv148 out w).2.1.getLsbD 7 ^^ (totalEquiv148 out w).2.1.getLsbD 10 ^^
       (obs4 out).getLsbD 1) := by
    rw [hm1, hm5, hm7, hm10, ← phiEquiv38_bit29, ← phiEquiv38_bit13, ← phiEquiv38_bit26]
    exact c7f1_eq out w
  have hc72 : c7f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 5 ^^
       (totalEquiv148 out w).2.1.getLsbD 7 ^^ (obs4 out).getLsbD 2 ^^ (obs4 out).getLsbD 1) := by
    rw [hm1, hm5, hm7, ← phiEquiv38_bit29, ← phiEquiv38_bit13, ← phiEquiv38_bit26]
    exact c7f2_eq out w
  have hc101 : c10f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 3 ^^
       (totalEquiv148 out w).2.1.getLsbD 4 ^^ (totalEquiv148 out w).2.1.getLsbD 9 ^^
       (obs4 out).getLsbD 0) := by
    rw [hm1, hm3, hm4, hm9, ← phiEquiv38_bit29, ← phiEquiv38_bit8, ← phiEquiv38_bit23]
    exact c10f1_eq out w
  have hc102 : c10f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 9 ^^
       (obs4 out).getLsbD 0) := by
    rw [hm1, hm9, ← phiEquiv38_bit29]; exact c10f2_eq out w
  have hc110 : c11f0.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 3 ^^
       (totalEquiv148 out w).2.1.getLsbD 4 ^^ (totalEquiv148 out w).2.1.getLsbD 10 ^^
       (obs4 out).getLsbD 0) := by
    rw [hm1, hm3, hm4, hm10, ← phiEquiv38_bit29, ← phiEquiv38_bit8, ← phiEquiv38_bit23]
    exact c11f0_eq out w
  have hc111 : c11f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 10 ^^ (obs4 out).getLsbD 2) := by
    rw [hm10]; exact c11f1_eq out w
  have hc112 : c11f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 1 ^^ (totalEquiv148 out w).2.1.getLsbD 10 ^^
       (obs4 out).getLsbD 0) := by
    rw [hm1, hm10, ← phiEquiv38_bit29]; exact c11f2_eq out w
  have hc121 : c12f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 9 ^^ (totalEquiv148 out w).2.1.getLsbD 10) := by
    rw [hm9, hm10]; exact c12f1_eq out w
  have hc122 : c12f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 9 ^^ (obs4 out).getLsbD 2) := by
    rw [hm9]; exact c12f2_eq out w
  have hc131 : c13f1.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 11 ^^ (obs4 out).getLsbD 3) := by
    rw [hm11]; exact c13f1_eq out w
  have hc132 : c13f2.eval out w =
      ((totalEquiv148 out w).2.1.getLsbD 8 ^^ (totalEquiv148 out w).2.1.getLsbD 11) := by
    rw [hm8, hm11]; exact c13f2_eq out w
  rw [SatisfiesDecomp148, SatisfiesDecomp38, satisfiesPolytope_tetraConstraints_iff]
  simp only [Valid6, comp2Valid, ht0, ht1, ht2, ht3, ht4, ht5,
    hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
    hc41, hc42, hc60, hc62, hc71, hc72, hc101, hc102, hc110, hc111, hc112, hc121, hc122, hc131, hc132,
    InTriangle, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  constructor
  · rintro ⟨h01, h23, h45, h67, h810, h1113, hc4, hc6, hc7, hc10, hc11, hc12, hc13⟩
    exact ⟨h01, h45, h67, h23, h810, h1113, hc4, hc6, hc7, hc10, hc11, hc12, hc13⟩
  · rintro ⟨h01, h45, h67, h23, h810, h1113, hc4, hc6, hc7, hc10, hc11, hc12, hc13⟩
    exact ⟨h01, h23, h45, h67, h810, h1113, hc4, hc6, hc7, hc10, hc11, hc12, hc13⟩

/-- Filtered list of surviving 12-bit Component 2 patterns for a given 4-bit observation vector. -/
def comp2List (o : BitVec 4) : List (BitVec 12) :=
  ((List.range 4096).map (BitVec.ofNat 12)).filter (comp2Valid o)

theorem comp2List_len_le_aux :
    ∀ i : Fin 16, (comp2List (BitVec.ofFin i)).length ≤ 1311 := by
  native_decide

theorem comp2List_len_le (o : BitVec 4) : (comp2List o).length ≤ 1311 := by
  simpa using comp2List_len_le_aux o.toFin

def unrankComp2 (o : BitVec 4) (idx : Fin 1311) : BitVec 12 :=
  (comp2List o).getD idx.1 0#12

theorem unrankComp2_surj (o : BitVec 4) (u : BitVec 12) (hu : comp2Valid o u = true) :
    ∃ idx : Fin 1311, unrankComp2 o idx = u := by
  have hmem : u ∈ comp2List o := by
    simp only [comp2List, List.mem_filter, List.mem_map, List.mem_range]
    refine ⟨⟨u.toNat, BitVec.isLt u, ?_⟩, hu⟩
    simp
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  refine ⟨⟨k, Nat.lt_of_lt_of_le hk (comp2List_len_le o)⟩, ?_⟩
  unfold unrankComp2
  simp [List.getD_eq_getElem?_getD, hk, hget]

/-- Exact worst-case surviving volume across all 14 minimal tetrahedral clusters on `tetraMask`:
`27 * 1311 * 2^22 = 148,465,778,688` (`≈ 2^37.111339`). -/
public def tetraN148 : Nat := 148465778688

/-- Upper bound on the affine + LUT gate cost of `tetraUnrank148`. -/
public def tetraMaxGates148 : Nat := 64

/-- Unranker over `Fin tetraN148` combining `unrankValid6`, `unrankComp2`, and the 22 free bits. -/
def tetraUnrank148 (out : Out2) (g : Fin tetraN148) : BitVec 40 :=
  let q := g.1 / 2 ^ 22
  let r := g.1 % 2 ^ 22
  let q0 := q / 1311
  let q1 : Fin 1311 := ⟨q % 1311, Nat.mod_lt q (by decide)⟩
  (totalEquiv148 out).symm (unrankValid6 q0, unrankComp2 (obs4 out) q1, BitVec.ofNat 22 r)

theorem tetraUnrank148_surj (out : Out2) (w : BitVec 40)
    (hw : SatisfiesDecomp148 out w) :
    ∃ g : Fin tetraN148, tetraUnrank148 out g = w := by
  obtain ⟨hu6, hu12⟩ := (satisfiesDecomp148_iff out w).mp hw
  obtain ⟨q0, hq0, hqu0⟩ := unrankValid6_surj (totalEquiv148 out w).1 hu6
  obtain ⟨q1, hqu1⟩ := unrankComp2_surj (obs4 out) (totalEquiv148 out w).2.1 hu12
  let r := (totalEquiv148 out w).2.2.toNat
  have hr : r < 2 ^ 22 := BitVec.isLt _
  let q := q0 * 1311 + q1.1
  have hq : q < 27 * 1311 := by
    have := q1.2
    dsimp [q]; omega
  refine ⟨⟨q * 2 ^ 22 + r, ?_⟩, ?_⟩
  · calc q * 2 ^ 22 + r < q * 2 ^ 22 + 2 ^ 22 := Nat.add_lt_add_left hr _
      _ = (q + 1) * 2 ^ 22 := by rw [Nat.succ_mul]
      _ ≤ (27 * 1311) * 2 ^ 22 := Nat.mul_le_mul_right _ hq
      _ = tetraN148 := by decide
  · unfold tetraUnrank148
    have hdiv : (q * 2 ^ 22 + r) / 2 ^ 22 = q := by
      rw [Nat.mul_comm q (2 ^ 22), Nat.mul_add_div (by decide : 0 < 2 ^ 22),
        Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : (q * 2 ^ 22 + r) % 2 ^ 22 = r := by
      rw [Nat.mul_comm q (2 ^ 22), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hq0_eq : q / 1311 = q0 := by
      dsimp [q]
      rw [Nat.mul_comm q0 1311, Nat.mul_add_div (by decide : 0 < 1311),
        Nat.div_eq_of_lt q1.2, Nat.add_zero]
    have hq1_val : q % 1311 = q1.1 := by
      dsimp [q]
      rw [Nat.mul_comm q0 1311, Nat.mul_add_mod, Nat.mod_eq_of_lt q1.2]
    dsimp only
    have h1 : unrankValid6 ((q * 2 ^ 22 + r) / 2 ^ 22 / 1311) = (totalEquiv148 out w).1 := by
      rw [hdiv, hq0_eq, hqu0]
    have h2 : unrankComp2 (obs4 out)
        ⟨((q * 2 ^ 22 + r) / 2 ^ 22) % 1311, Nat.mod_lt _ (by decide)⟩ =
        (totalEquiv148 out w).2.1 := by
      have hfin :
          (⟨((q * 2 ^ 22 + r) / 2 ^ 22) % 1311, Nat.mod_lt _ (by decide)⟩ : Fin 1311) = q1 := by
        apply Fin.ext; dsimp only; rw [hdiv, hq1_val]
      rw [hfin, hqu1]
    have h3 : BitVec.ofNat 22 ((q * 2 ^ 22 + r) % 2 ^ 22) = (totalEquiv148 out w).2.2 := by
      rw [hmod]; simp [r]
    rw [h1, h2, h3]
    simp

/-- Verified unranker at exact volume `tetraN148 = 148,465,778,688 ≈ 2^37.1113`. -/
def tetraUnranker148 :
    VerifiedUnranker (tetraCirc_guesses_len ▸ mkXoroshiroSolution tetraCirc tetraCirc_check).witness
      tetraN148 where
  valid := SatisfiesDecomp148
  unrank := tetraUnrank148
  witness_valid s := decomp148_sound s
  unrank_surj := tetraUnrank148_surj

def tetraUnrank148Spec : AffineLUTSpec tetraN148 40 where
  eval := tetraUnrank148
  gateCost := 48
