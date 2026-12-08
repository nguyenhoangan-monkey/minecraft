module

import Std.Tactic.BVDecide
public import Xoroshiro.Peel42Naive.Predicates
public import Xoroshiro.SATProber

theorem withAllP_mono
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    {base u : BitVec 22} {tLo low : BitVec 42} {Q₁ Q₂ : Prop}
    (himp : Q₁ → Q₂) :
    ∀ {seen : List (BitVec 22)},
      WithAllP P base u tLo low seen Q₁ → WithAllP P base u tLo low seen Q₂
  | [], h => himp h
  | _ :: _, h => fun hp => withAllP_mono himp (h hp)

theorem noStrictTailFast_append
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    {base u₀ : BitVec 22} {tLo low : BitVec 42} {extra : List (BitVec 3)} :
    ∀ {seen : List (BitVec 22)} {ts : List (BitVec 3)},
      NoStrictTailFast 42 P base u₀ seen tLo low ts →
      NoStrictTailFast 42 P base u₀ seen tLo low (ts ++ extra)
  | _, [], h => False.elim h
  | _, _ :: _, h => fun v hout =>
      withAllP_mono noStrictTailFast_append (h v hout)

/-- An UNSAT 2-tag pair `(t₀, t₁)` closes any 3-tag cube `(t₀, [t₁, t₂])` for free. -/
theorem of_pair
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    {t₀ t₁ t₂ : BitVec 3}
    (h : NoTagCollisionsFast 42 P t₀ [t₁]) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] :=
  fun base v₀ tLo low => noStrictTailFast_append (extra := [t₂]) (h base v₀ tLo low)

/-- The 4 cubes for a fixed even pair `(t₀, t₁)` (one per parallel file). -/
public structure EvenPairCubes
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop)
    (t₀ t₁ : BitVec 3) : Prop where
  c1 : NoTagCollisionsFast 42 P t₀ [t₁, 1#3]
  c3 : NoTagCollisionsFast 42 P t₀ [t₁, 3#3]
  c5 : NoTagCollisionsFast 42 P t₀ [t₁, 5#3]
  c7 : NoTagCollisionsFast 42 P t₀ [t₁, 7#3]

theorem EvenPairCubes.ofPair {P t₀ t₁} (h : NoTagCollisionsFast 42 P t₀ [t₁]) :
    EvenPairCubes P t₀ t₁ :=
  ⟨of_pair h, of_pair h, of_pair h, of_pair h⟩

/-- The 4 cubes for a fixed odd pair `(t₀, t₁)` (one per parallel file). -/
public structure OddPairCubes
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop)
    (t₀ t₁ : BitVec 3) : Prop where
  c0 : NoTagCollisionsFast 42 P t₀ [t₁, 0#3]
  c2 : NoTagCollisionsFast 42 P t₀ [t₁, 2#3]
  c4 : NoTagCollisionsFast 42 P t₀ [t₁, 4#3]
  c6 : NoTagCollisionsFast 42 P t₀ [t₁, 6#3]

theorem OddPairCubes.ofPair {P t₀ t₁} (h : NoTagCollisionsFast 42 P t₀ [t₁]) :
    OddPairCubes P t₀ t₁ :=
  ⟨of_pair h, of_pair h, of_pair h, of_pair h⟩

/-- All 48 mixed-parity cubes grouped by their 12 same-parity pairs. -/
public structure CubeCover
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop) : Prop where
  p04 : EvenPairCubes P 0#3 4#3
  p26 : EvenPairCubes P 2#3 6#3
  p02 : EvenPairCubes P 0#3 2#3
  p06 : EvenPairCubes P 0#3 6#3
  p24 : EvenPairCubes P 2#3 4#3
  p46 : EvenPairCubes P 4#3 6#3
  p15 : OddPairCubes  P 1#3 5#3
  p37 : OddPairCubes  P 3#3 7#3
  p13 : OddPairCubes  P 1#3 3#3
  p17 : OddPairCubes  P 1#3 7#3
  p35 : OddPairCubes  P 3#3 5#3
  p57 : OddPairCubes  P 5#3 7#3

theorem odd_bv3_cases (t : BitVec 3) (h : t.getLsbD 0 = true) :
    t = 1#3 ∨ t = 3#3 ∨ t = 5#3 ∨ t = 7#3 := by bv_decide

theorem even_bv3_cases (t : BitVec 3) (h : t.getLsbD 0 = false) :
    t = 0#3 ∨ t = 2#3 ∨ t = 4#3 ∨ t = 6#3 := by bv_decide

theorem even_pair_bv3_cases (x y : BitVec 3)
    (hlt : x.ult y = true) (hx : x.getLsbD 0 = false) (hy : y.getLsbD 0 = false) :
    (x = 0#3 ∧ y = 4#3) ∨ (x = 2#3 ∧ y = 6#3) ∨
    (x = 0#3 ∧ y = 2#3) ∨ (x = 0#3 ∧ y = 6#3) ∨
    (x = 2#3 ∧ y = 4#3) ∨ (x = 4#3 ∧ y = 6#3) := by bv_decide

theorem odd_pair_bv3_cases (x y : BitVec 3)
    (hlt : x.ult y = true) (hx : x.getLsbD 0 = true) (hy : y.getLsbD 0 = true) :
    (x = 1#3 ∧ y = 5#3) ∨ (x = 3#3 ∧ y = 7#3) ∨
    (x = 1#3 ∧ y = 3#3) ∨ (x = 1#3 ∧ y = 7#3) ∨
    (x = 3#3 ∧ y = 5#3) ∨ (x = 5#3 ∧ y = 7#3) := by bv_decide

theorem bv3_ult_of_not_ult {x y : BitVec 3}
    (hne : x ≠ y) (h : ¬ x.ult y = true) : y.ult x = true := by bv_decide

theorem EvenPairCubes.get {P t₀ t₁} (h : EvenPairCubes P t₀ t₁)
    (t₂ : BitVec 3) (hodd : t₂.getLsbD 0 = true) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  rcases odd_bv3_cases t₂ hodd with rfl | rfl | rfl | rfl
  · exact h.c1
  · exact h.c3
  · exact h.c5
  · exact h.c7

theorem OddPairCubes.get {P t₀ t₁} (h : OddPairCubes P t₀ t₁)
    (t₂ : BitVec 3) (heven : t₂.getLsbD 0 = false) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  rcases even_bv3_cases t₂ heven with rfl | rfl | rfl | rfl
  · exact h.c0
  · exact h.c2
  · exact h.c4
  · exact h.c6

theorem CubeCover.get {P} (h : CubeCover P) (t₀ t₁ t₂ : BitVec 3)
    (hlt : t₀.ult t₁ = true)
    (hsame : t₀.getLsbD 0 = t₁.getLsbD 0)
    (hdiff : t₀.getLsbD 0 ≠ t₂.getLsbD 0) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  cases h0 : t₀.getLsbD 0
  · have h1 : t₁.getLsbD 0 = false := hsame.symm.trans h0
    have h2 : t₂.getLsbD 0 = true := by
      cases ht2 : t₂.getLsbD 0
      · exact False.elim (hdiff (h0.trans ht2.symm))
      · rfl
    rcases even_pair_bv3_cases t₀ t₁ hlt h0 h1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.p04.get t₂ h2
    · exact h.p26.get t₂ h2
    · exact h.p02.get t₂ h2
    · exact h.p06.get t₂ h2
    · exact h.p24.get t₂ h2
    · exact h.p46.get t₂ h2
  · have h1 : t₁.getLsbD 0 = true := hsame.symm.trans h0
    have h2 : t₂.getLsbD 0 = false := by
      cases ht2 : t₂.getLsbD 0
      · rfl
      · exact False.elim (hdiff (h0.trans ht2.symm))
    rcases odd_pair_bv3_cases t₀ t₁ hlt h0 h1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.p15.get t₂ h2
    · exact h.p37.get t₂ h2
    · exact h.p13.get t₂ h2
    · exact h.p17.get t₂ h2
    · exact h.p35.get t₂ h2
    · exact h.p57.get t₂ h2

theorem mixed_triple_exists_canonical (a b c : BitVec 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmix : ¬ (a.getLsbD 0 = b.getLsbD 0 ∧ b.getLsbD 0 = c.getLsbD 0)) :
    ∃ t₀ t₁ t₂ : BitVec 3,
      (t₀ = a ∨ t₀ = b ∨ t₀ = c) ∧
      (t₁ = a ∨ t₁ = b ∨ t₁ = c) ∧
      (t₂ = a ∨ t₂ = b ∨ t₂ = c) ∧
      t₀.ult t₁ = true ∧
      t₀.getLsbD 0 = t₁.getLsbD 0 ∧
      t₀.getLsbD 0 ≠ t₂.getLsbD 0 := by
  by_cases h01 : a.getLsbD 0 = b.getLsbD 0
  · by_cases hlt : a.ult b = true
    · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
             hlt, h01, fun h => hmix ⟨h01, h01.symm.trans h⟩⟩
    · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl),
             bv3_ult_of_not_ult hab hlt, h01.symm, fun h => hmix ⟨h01, h⟩⟩
  · by_cases h02 : a.getLsbD 0 = c.getLsbD 0
    · by_cases hlt : a.ult c = true
      · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
               hlt, h02, h01⟩
      · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
               bv3_ult_of_not_ult hac hlt, h02.symm, fun h => h01 (h02.trans h)⟩
    · have h12 : b.getLsbD 0 = c.getLsbD 0 := by
        revert h01 h02
        cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases c.getLsbD 0 <;> decide
      by_cases hlt : b.ult c = true
      · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
               hlt, h12, fun h => h01 h.symm⟩
      · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
               bv3_ult_of_not_ult hbc hlt, h12.symm, fun h => h02 h.symm⟩

theorem combine_sub (base u : BitVec 22) (tLo low : BitVec 42) :
    (combine 42 base tLo + low.setWidth 64) - combine 42 u low =
      combine 42 (base - u) tLo := by
  dsimp only [combine]
  bv_decide

theorem combine_mkU_extract43
    (v₁ v₂ : BitVec 19) (t₁ t₂ : BitVec 3) (low : BitVec 42)
    (hb : t₁.getLsbD 0 = t₂.getLsbD 0) :
    BitVec.extractLsb' 0 43 (combine 42 (mkU 42 v₁ t₁) low) =
      BitVec.extractLsb' 0 43 (combine 42 (mkU 42 v₂ t₂) low) := by
  dsimp only [combine, mkU]
  bv_decide

theorem tag_eq_of_combine_mkU_eq
    (v₁ v₂ : BitVec 19) (t₁ t₂ : BitVec 3) (low : BitVec 42)
    (heq : combine 42 (mkU 42 v₁ t₁) low = combine 42 (mkU 42 v₂ t₂) low) :
    t₁ = t₂ := by
  dsimp only [combine, mkU] at heq
  bv_decide

/-- Any distinct monochromatic triple `(t₀, t₁, t₂)` is closed for free by `AtMostCollisions 43 2`. -/
theorem noTagCollisions_of_same_bit0
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    {t₀ t₁ t₂ : BitVec 3}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (hb01 : t₀.getLsbD 0 = t₁.getLsbD 0)
    (hb02 : t₀.getLsbD 0 = t₂.getLsbD 0) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  dsimp only [NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  intro base v₀ tLo low v₁ hout₁ _ v₂ hout₂ _ _
  let o := combine 42 base tLo + low.setWidth 64
  let lo : Fin 3 → Word := fun i =>
    match i.val with
    | 0 => combine 42 (mkU 42 v₀ t₀) low
    | 1 => combine 42 (mkU 42 v₁ t₁) low
    | _ => combine 42 (mkU 42 v₂ t₂) low
  have hmask : ∀ i : Fin 3, BitVec.extractLsb' 0 43 (lo i) = BitVec.extractLsb' 0 43 (lo 0) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact combine_mkU_extract43 v₁ v₀ t₁ t₀ low hb01.symm
    | 2, _ => exact combine_mkU_extract43 v₂ v₀ t₂ t₀ low hb02.symm
    | _ + 3, hi => omega
  have ho_sub : o - low.setWidth 64 = combine 42 base tLo := by
    apply BitVec.eq_of_toNat_eq
    have := (combine 42 base tLo).isLt
    simp [o]
    omega
  have hcomb_hi : ∀ (hi : BitVec (64 - 42)) (lo' : BitVec 42),
      BitVec.extractLsb' 42 (64 - 42) (combine 42 hi lo') = hi := by
    intro hi lo'
    ext j hj
    have hj1 : j < 64 := by omega
    have hj2 : 42 + j < 64 := by omega
    simp_all [combine]
  have hcomb_lo : ∀ (hi : BitVec (64 - 42)) (lo' : BitVec 42),
      BitVec.extractLsb' 0 42 (combine 42 hi lo') = lo' := by
    intro hi lo'
    ext j hj
    have hj1 : j < 64 := by omega
    simp_all [combine]
  have hrec : ∀ u : BitVec (64 - 42),
      recoverState o (combine 42 u low) = recoverStateFast 42 base u tLo low := by
    intro u
    rw [← recoverStateFast_eq_recoverState (low := low)]
    · rw [ho_sub, hcomb_hi, hcomb_hi, hcomb_lo]
    · decide
    · exact hcomb_lo u low
  have hout : ∀ i : Fin 3, secondOut (recoverState o (lo i)) = secondOut (recoverState o (lo 0)) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change secondOut (recoverState o (combine 42 (mkU 42 v₁ t₁) low)) =
        secondOut (recoverState o (combine 42 (mkU 42 v₀ t₀) low))
      rw [hrec, hrec]
      exact hout₁
    | 2, _ =>
      change secondOut (recoverState o (combine 42 (mkU 42 v₂ t₂) low)) =
        secondOut (recoverState o (combine 42 (mkU 42 v₀ t₀) low))
      rw [hrec, hrec]
      exact hout₂
    | _ + 3, hi => omega
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, heq⟩ := h43 o lo hmask hout
  match i, hi, j, hj with
  | 0, _, 0, _ => exact hij rfl
  | 1, _, 1, _ => exact hij rfl
  | 2, _, 2, _ => exact hij rfl
  | 0, _, 1, _ => exact h01 (tag_eq_of_combine_mkU_eq v₀ v₁ t₀ t₁ low heq)
  | 1, _, 0, _ => exact h01 (tag_eq_of_combine_mkU_eq v₁ v₀ t₁ t₀ low heq).symm
  | 0, _, 2, _ => exact h02 (tag_eq_of_combine_mkU_eq v₀ v₂ t₀ t₂ low heq)
  | 2, _, 0, _ => exact h02 (tag_eq_of_combine_mkU_eq v₂ v₀ t₂ t₀ low heq).symm
  | 1, _, 2, _ => exact h12 (tag_eq_of_combine_mkU_eq v₁ v₂ t₁ t₂ low heq)
  | 2, _, 1, _ => exact h12 (tag_eq_of_combine_mkU_eq v₂ v₁ t₂ t₁ low heq).symm
  | _ + 3, hi, _, _ => omega
  | _, _, _ + 3, hj => omega

theorem tag_triple_cover
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    (hcover : CubeCover P)
    (a b c : BitVec 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t₀ ts, (∀ t ∈ t₀ :: ts, t = a ∨ t = b ∨ t = c) ∧ NoTagCollisionsFast 42 P t₀ ts := by
  by_cases hsame : a.getLsbD 0 = b.getLsbD 0 ∧ b.getLsbD 0 = c.getLsbD 0
  · refine ⟨a, [b, c], ?_,
      noTagCollisions_of_same_bit0 h43 hab hac hbc hsame.1 (hsame.1.trans hsame.2)⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    exact ht
  · obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hlt, hsame01, hdiff02⟩ :=
      mixed_triple_exists_canonical a b c hab hac hbc hsame
    refine ⟨t₀, [t₁, t₂], ?_, hcover.get t₀ t₁ t₂ hlt hsame01 hdiff02⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption

/-- Eliminates the 8 monochromatic triples via `AtMostCollisions 43 2` and reduces
    `AtMostCollisions 42 2` to `CubeCover P`. -/
public theorem atMostCollisions_of_cover
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast 42 base u tLo low) =
        secondOut (recoverStateFast 42 base u₀ tLo low) →
      P base u₀ u tLo low)
    (hcover : CubeCover P) :
    AtMostCollisions 42 2 := by
  refine atMostCollisions_of_tagCover (by decide) hP fun T hnd hlen => ?_
  match T, hnd, hlen with
  | [], _, hlen => cases hlen
  | [_], _, hlen => cases hlen
  | [_, _], _, hlen => cases hlen
  | _ :: _ :: _ :: _ :: _, _, hlen => cases hlen
  | [a, b, c], hnd, _ =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    rw [List.nodup_cons] at hnd'
    obtain ⟨hb, _⟩ := hnd'
    have hab : a ≠ b := fun h => ha (List.mem_cons.mpr (Or.inl h))
    have hac : a ≠ c := fun h => ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
    have hbc : b ≠ c := fun h => hb (List.mem_cons.mpr (Or.inl h))
    obtain ⟨t₀, ts, hmem, hfast⟩ := tag_triple_cover h43 hcover a b c hab hac hbc
    refine ⟨t₀, ts, fun t ht => ?_, hfast⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hmem t ht
