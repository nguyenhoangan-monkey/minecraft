module

public import Minecraft.Reference
public import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
open Cslib.Circuits

@[expose] public def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

public lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
public lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

public lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor
  · exact Bool.and_comm x y
  · exact Bool.xor_comm x y

public lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.ext_iff, eq_comm]

public lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

public lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b) (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hab, decide_eq_false hmb] at h'
  cases isXor <;> exact Bool.noConfusion h'

public def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

public lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

public lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

public lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    rcases Nat.pow_eq_one.mp h1 with h2 | h2
    · omega
    · simp [digitWidth, h2]
  | cons r rs ih =>
    have hmul : r * rs.prod = 2 ^ M := by simpa [List.prod_cons] using h
    obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
    obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
    have hab : a + b = M :=
      Nat.pow_right_injective (le_refl 2) (by simp only [pow_add, ← hr, ← hP, hmul])
    subst hr
    show Nat.clog 2 (2 ^ a) + digitWidth rs = M
    rw [Nat.clog_pow 2 a Nat.one_lt_two, ih b hP, hab]

lemma testBit_top_ge {c t d : ℕ} (ht : t ≤ c)
    (h : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true) :
    2 ^ c - 2 ^ (c - t) ≤ d := by
  let q := d / 2 ^ (c - t)
  have hall : BitVec.ofNat t q = BitVec.allOnes t :=
    BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes, decide_eq_true hj, Bool.true_and]
      have hdiv : q.testBit j = d.testBit (c - t + j) := by
        show (d / 2 ^ (c - t)).testBit j = d.testBit (c - t + j)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      rw [hdiv]
      exact h ⟨c - t + j, by omega⟩ (by simp)
  have hnat := congrArg BitVec.toNat hall
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes] at hnat
  have hq : 2 ^ t - 1 ≤ q := hnat ▸ Nat.mod_le q (2 ^ t)
  have hmul : (2 ^ t - 1) * 2 ^ (c - t) ≤ q * 2 ^ (c - t) := Nat.mul_le_mul_right _ hq
  have hpow : (2 ^ t - 1) * 2 ^ (c - t) = 2 ^ c - 2 ^ (c - t) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, show t + (c - t) = c by omega]
  rw [hpow] at hmul
  exact hmul.trans (Nat.div_mul_le_self d (2 ^ (c - t)))

lemma card_fin_add_split {a b : ℕ} (J : Finset (Fin (a + b))) :
    J.card = (Finset.univ.filter fun i : Fin a => Fin.castAdd b i ∈ J).card +
      (Finset.univ.filter fun j : Fin b => Fin.natAdd a j ∈ J).card := by
  have hcard_eq : ∀ {n : ℕ} (S : Finset (Fin n)), S.card = ∑ x : Fin n, if x ∈ S then 1 else 0 :=
    fun S => by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hcard_eq J, hcard_eq, hcard_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fin.sum_univ_add (a := a) (b := b) (fun x => if x ∈ J then 1 else 0)

public lemma digitBits_allTrue_bound (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    2 ^ J.card ≤ rs.prod ∧ (J.card < digitWidth rs → 2 ^ J.card < rs.prod) := by
  induction rs with
  | nil =>
    have h0 : J.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
    rw [h0]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg_lt; simp at hg_lt
      · exact h
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    let c := Nat.clog 2 r
    let J' : Finset (Fin (c + digitWidth rs)) := J
    let J_head : Finset (Fin c) := Finset.univ.filter fun i => Fin.castAdd (digitWidth rs) i ∈ J'
    let J_tail : Finset (Fin (digitWidth rs)) := Finset.univ.filter fun j => Fin.natAdd c j ∈ J'
    have hJsplit : J.card = J_head.card + J_tail.card := card_fin_add_split J'
    have hh2 : J_head.card < c → 2 ^ J_head.card < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
    have hh1 : 2 ^ J_head.card ≤ r := by
      by_cases hlt : J_head.card < c
      · exact (hh2 hlt).le
      · have hle : J_head.card ≤ c := by simpa [Fintype.card_fin] using Finset.card_le_univ J_head
        have heq : J_head.card = c := by omega
        have huniv : J_head = Finset.univ :=
          Finset.eq_univ_of_card J_head (by rw [Fintype.card_fin]; exact heq)
        have htop := testBit_top_ge (c := c) (t := c) (d := g.val / rs.prod) le_rfl fun i _ => by
          have hi : i ∈ J_head := huniv ▸ Finset.mem_univ i
          have hiJ : Fin.castAdd (digitWidth rs) i ∈ J := (Finset.mem_filter.mp hi).2
          exact (digitBits_cons_castAdd r rs g i).symm.trans (hg _ hiJ)
        simp only [Nat.sub_self, pow_zero] at htop
        rw [heq]; omega
    obtain ⟨ht1, ht2⟩ := ih J_tail (Fin.modNat (m := r) g) fun j hj =>
      (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (Finset.mem_filter.mp hj).2)
    have hW : digitWidth (r :: rs) = c + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hJsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge J_head.card c with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

lemma digitBits_extract_radix (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true)
    (e : Fin (digitWidth rs)) (he : e ∉ J) :
    ∃ (r : ℕ) (a₀ : Fin (Nat.clog 2 r)) (J₁ : Finset (Fin (Nat.clog 2 r)))
      (emb : Fin (Nat.clog 2 r) ↪ Fin (digitWidth rs)) (P' M' W' : ℕ),
      a₀ ∉ J₁ ∧
      rs.prod = r * P' ∧
      digitWidth rs = Nat.clog 2 r + W' ∧
      J.card = J₁.card + M' ∧
      (∀ i, emb i ∈ J ↔ i ∈ J₁) ∧
      emb a₀ = e ∧
      (∀ g' : Fin rs.prod, ∃ d < r, ∀ i : Fin (Nat.clog 2 r),
        digitBits rs g' (emb i) = d.testBit i.val) ∧
      2 ^ M' ≤ P' ∧ (M' < W' → 2 ^ M' < P') := by
  induction rs with
  | nil => exact e.elim0
  | cons r rs ih =>
    have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg_lt; simp at hg_lt
      · exact h
    let c := Nat.clog 2 r
    let J' : Finset (Fin (c + digitWidth rs)) := J
    let J_head : Finset (Fin c) := Finset.univ.filter fun i => Fin.castAdd (digitWidth rs) i ∈ J'
    let J_tail : Finset (Fin (digitWidth rs)) := Finset.univ.filter fun j => Fin.natAdd c j ∈ J'
    have hJsplit : J.card = J_head.card + J_tail.card := card_fin_add_split J'
    have hgtail : ∀ j ∈ J_tail, digitBits rs (Fin.modNat (m := r) g) j = true := fun j hj =>
      (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (Finset.mem_filter.mp hj).2)
    have hhead_bound : 2 ^ J_head.card ≤ r ∧ (J_head.card < c → 2 ^ J_head.card < r) := by
      have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
      have hh2 : J_head.card < c → 2 ^ J_head.card < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
      refine ⟨?_, hh2⟩
      by_cases hlt : J_head.card < c
      · exact (hh2 hlt).le
      · have hle : J_head.card ≤ c := by simpa [Fintype.card_fin] using Finset.card_le_univ J_head
        have heq : J_head.card = c := by omega
        have huniv : J_head = Finset.univ :=
          Finset.eq_univ_of_card J_head (by rw [Fintype.card_fin]; exact heq)
        have htop := testBit_top_ge (c := c) (t := c) (d := g.val / rs.prod) le_rfl fun i _ => by
          have hi : i ∈ J_head := huniv ▸ Finset.mem_univ i
          have hiJ : Fin.castAdd (digitWidth rs) i ∈ J := (Finset.mem_filter.mp hi).2
          exact (digitBits_cons_castAdd r rs g i).symm.trans (hg _ hiJ)
        simp only [Nat.sub_self, pow_zero] at htop
        rw [heq]; omega
    revert he
    refine Fin.addCases (fun a₀ ha₀ => ?_) (fun e' he' => ?_) e
    · refine ⟨r, a₀, J_head, ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩,
        rs.prod, J_tail.card, digitWidth rs,
        fun h => ha₀ (Finset.mem_filter.mp h).2, List.prod_cons, rfl, hJsplit,
        fun i => by
          simp only [J_head, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Iff.rfl,
        rfl, fun g' => ?_,
        digitBits_allTrue_bound rs J_tail (Fin.modNat (m := r) g) hgtail⟩
      have hg' : g'.val < r * rs.prod := by simpa [List.prod_cons] using g'.isLt
      exact ⟨g'.val / rs.prod, (Nat.div_lt_iff_lt_mul hP).mpr hg', fun i =>
        digitBits_cons_castAdd r rs g' i⟩
    · have he'J : e' ∉ J_tail := fun h => he' (Finset.mem_filter.mp h).2
      obtain ⟨r₁, a₀, J₁, emb', P'', M'', W'', ha₀, hprod', hW', hJ', hembJ, hemba, hdig',
        hP''1, hP''2⟩ := ih J_tail (Fin.modNat (m := r) g) hgtail e' he'J
      have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) ((Nat.div_lt_iff_lt_mul hP).mpr hg_lt)
      have hP''_pos : 0 < P'' := by
        rcases Nat.eq_zero_or_pos P'' with h | h
        · rw [h, mul_zero] at hprod'; omega
        · exact h
      let natEmb : Fin (digitWidth rs) ↪ Fin (digitWidth (r :: rs)) :=
        ⟨Fin.natAdd c, Fin.natAdd_injective _ _⟩
      refine ⟨r₁, a₀, J₁, emb'.trans natEmb, r * P'', J_head.card + M'', c + W'',
        ha₀, by rw [List.prod_cons, hprod']; ring,
        by show c + digitWidth rs = _; rw [hW']; omega,
        by omega, fun i => by
          change Fin.natAdd c (emb' i) ∈ J' ↔ i ∈ J₁
          simpa only [J_tail, Finset.mem_filter, Finset.mem_univ, true_and] using hembJ i,
        by change Fin.natAdd c (emb' a₀) = _; rw [hemba],
        fun g' => ?_, ?_, ?_⟩
      · obtain ⟨d, hd, hdig⟩ := hdig' (Fin.modNat (m := r) g')
        exact ⟨d, hd, fun i => (digitBits_cons_natAdd r rs g' (emb' i)).trans (hdig i)⟩
      · rw [pow_add]
        exact Nat.mul_le_mul hhead_bound.1 hP''1
      · intro hlt
        rw [pow_add]
        rcases Nat.lt_or_ge J_head.card c with h | h
        · exact Nat.mul_lt_mul_of_lt_of_le (hhead_bound.2 h) hP''1 hP''_pos
        · exact Nat.mul_lt_mul_of_le_of_lt hhead_bound.1 (hP''2 (by omega)) hr_pos

public lemma digitBits_local_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hAll : ∃ g : Fin rs.prod, ∀ j ∈ J, digitBits rs g j = true)
    (e : Fin (digitWidth rs)) (he : e ∉ J) :
    digitWidth rs ≤ M + 1 ∨
      ∃ K : Finset (Fin (digitWidth rs)), K ⊆ J ∧ K.card ≤ M / 2 ∧
        ∀ g : Fin rs.prod, (∀ j ∈ K, digitBits rs g j = true) → digitBits rs g e = false := by
  by_cases hW : digitWidth rs ≤ M + 1
  · exact Or.inl hW
  right
  obtain ⟨g_all, hg_all⟩ := hAll
  obtain ⟨r, a₀, J₁, emb, P', M', W', ha₀, hprod, hWsplit, hJcard, hembJ, hemba, hdig,
    hP'1, hP'2⟩ := digitBits_extract_radix rs J g_all hg_all e he
  let c := Nat.clog 2 r
  have hJ₁_le : J₁.card ≤ c - 1 := by
    have hsub : J₁ ⊆ Finset.univ.erase a₀ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin] at this
  have hJ₁_eq : J₁.card = c - 1 := by
    by_contra hne
    have hlt : J₁.card + 1 < c := by omega
    have hr_gt : 2 ^ (J₁.card + 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hlt
    have hP'_pos : 0 < P' := lt_of_lt_of_le (Nat.two_pow_pos M') hP'1
    have hmul : 2 ^ (J₁.card + 1) * 2 ^ M' < r * P' :=
      Nat.mul_lt_mul_of_lt_of_le hr_gt hP'1 hP'_pos
    rw [← pow_add, ← hprod] at hmul
    have hexp : J₁.card + 1 + M' = M + 1 := by omega
    rw [hexp] at hmul
    omega
  have hJ₁_eq_erase : J₁ = Finset.univ.erase a₀ := by
    refine Finset.eq_of_subset_of_card_le
      (fun i hi => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hc_pos : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have hM'_lt : M' < W' := by omega
  have hP'_gt : 2 ^ M' < P' := hP'2 hM'_lt
  have hr_le : r ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two r
  have hr_lt : r < 2 ^ c := by
    rcases lt_or_eq_of_le hr_le with h | heq
    · exact h
    · exfalso
      have hr_pos : 0 < r := by rw [heq]; exact Nat.two_pow_pos c
      have hmul : r * 2 ^ M' < r * P' := Nat.mul_lt_mul_of_pos_left hP'_gt hr_pos
      rw [← hprod] at hmul
      rw [heq, ← pow_add] at hmul
      have hexp : c + M' = M + 1 := by omega
      rw [hexp] at hmul
      omega
  by_cases hc_small : c ≤ M / 2 + 1
  · refine ⟨J₁.map emb, fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hembJ i).mpr hi,
      by rw [Finset.card_map]; omega, fun g hg => ?_⟩
    cases hbit : digitBits rs g e
    · rfl
    · exfalso
      obtain ⟨d, hd, hdg⟩ := hdig g
      have hall : ∀ i : Fin c, c - c ≤ i.val → d.testBit i.val = true := fun i _ => by
        rw [← hdg i]
        by_cases hi : i = a₀
        · subst hi; rw [hemba, hbit]
        · exact hg (emb i) (Finset.mem_map.mpr ⟨i, hJ₁_eq_erase ▸
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
      have hge := testBit_top_ge (c := c) (t := c) (d := d) le_rfl hall
      simp only [Nat.sub_self, pow_zero] at hge
      omega
  · let t := M' + 1
    have ht_le : t ≤ c := by omega
    have hr_gap : r ≤ 2 ^ c - 2 ^ (c - t) := by
      have h1 : r * (2 ^ M' + 1) ≤ 2 ^ (M + 1) :=
        (Nat.mul_le_mul_left r hP'_gt).trans (hprod ▸ hle)
      have h2 : 2 ^ (M + 1) = 2 ^ c * 2 ^ M' := by
        rw [← pow_add]; congr 1; omega
      rw [h2] at h1
      set Δ := 2 ^ c - r
      have hΔ : r + Δ = 2 ^ c := Nat.add_sub_of_le hr_le
      have hstep : 2 ^ c ≤ Δ * (2 ^ M' + 1) := by
        have : (r + Δ) * (2 ^ M' + 1) = 2 ^ c * 2 ^ M' + 2 ^ c := by rw [hΔ, mul_add, mul_one]
        rw [add_mul] at this
        omega
      have hpow_le : 2 ^ M' + 1 ≤ 2 ^ t := by
        show 2 ^ M' + 1 ≤ 2 ^ (M' + 1)
        rw [pow_succ]; have := Nat.two_pow_pos M'; omega
      have hstep2 : 2 ^ c ≤ Δ * 2 ^ t := hstep.trans (Nat.mul_le_mul_left Δ hpow_le)
      have hsplit : 2 ^ c = 2 ^ (c - t) * 2 ^ t := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hstep2
      have hΔge : 2 ^ (c - t) ≤ Δ := Nat.le_of_mul_le_mul_right hstep2 (Nat.two_pow_pos t)
      omega
    have ha₀_top : c - t ≤ a₀.val := by
      by_contra hlt
      obtain ⟨d, hd, hdg⟩ := hdig g_all
      have htop : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true := fun i hi => by
        rw [← hdg i]
        have hne : i ≠ a₀ := fun h => hlt (h ▸ hi)
        exact hg_all (emb i) ((hembJ i).mpr (hJ₁_eq_erase ▸
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))
      have hge := testBit_top_ge ht_le htop
      omega
    let Top : Finset (Fin c) := (Finset.univ.filter (fun i : Fin c => c - t ≤ i.val)).erase a₀
    have hTop_card : Top.card = M' := by
      have hmem : a₀ ∈ Finset.univ.filter (fun i : Fin c => c - t ≤ i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_top⟩
      rw [Finset.card_erase_of_mem hmem]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
        (fun i : Fin c => i.val < c - t)
      have hlt_card : (Finset.univ.filter (fun i : Fin c => i.val < c - t)).card = c - t :=
        Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le c t))
      have hge_eq : Finset.univ.filter (fun i : Fin c => c - t ≤ i.val) =
          Finset.univ.filter (fun i : Fin c => ¬ i.val < c - t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [← hge_eq, Finset.card_univ, Fintype.card_fin] at hcomp
      omega
    refine ⟨Top.map emb, fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hembJ i).mpr (hJ₁_eq_erase ▸ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩),
      by rw [Finset.card_map, hTop_card]; omega, fun g hg => ?_⟩
    cases hbit : digitBits rs g e
    · rfl
    · exfalso
      obtain ⟨d, hd, hdg⟩ := hdig g
      have htop : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true := fun i hi => by
        rw [← hdg i]
        by_cases hia : i = a₀
        · subst hia; rw [hemba, hbit]
        · exact hg (emb i) (Finset.mem_map.mpr ⟨i, Finset.mem_erase.mpr
            ⟨hia, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩)
      have hge := testBit_top_ge ht_le htop
      omega

@[ext]
public structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

namespace WireClass

public abbrev const : WireClass := ⟨false, false⟩
public abbrev obs : WireClass := ⟨true, false⟩
public abbrev guess : WireClass := ⟨false, true⟩
public abbrev mix : WireClass := ⟨true, true⟩

@[expose] public def join (a b : WireClass) : WireClass :=
  ⟨a.hasObs || b.hasObs, a.hasGuess || b.hasGuess⟩

def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass :=
  ⟨decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val)⟩

lemma hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := decide_eq_true_iff

lemma hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := decide_eq_true_iff

lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  ext <;> simp [join, ofSupport, Finset.mem_union, or_and_right, exists_or]

lemma ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    by_cases hlt : i.val < 64
    · have ho := (hasObs_ofSupport s).mpr ⟨i, hi, hlt⟩
      rw [h] at ho; exact Bool.noConfusion ho
    · have hg := (hasGuess_ofSupport s).mpr ⟨i, hi, by omega⟩
      rw [h] at hg; exact Bool.noConfusion hg
  · rintro rfl
    simp [ofSupport]

end WireClass

public def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass :=
  WireClass.ofSupport (c.program.wireSupport v)

public lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport, i.isLt]

public lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport]

public def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

@[expose] public def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => wireClass c (c.outputs i) = k)

public lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := by
  simp [gatesOf]

public lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := by
  simp [outputsOf]

@[expose] public def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ outputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))

public structure InvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

public lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

namespace InvCircuit

public abbrev env (I : InvCircuit) (w : u64) : Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

public abbrev tr (I : InvCircuit) (w : u64) (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

public abbrev digit (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

public lemma tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

public lemma tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_obs_bit]

public lemma tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_natAdd]

public lemma tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact I.tr_output w k

public lemma digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := by
  rw [← I.tr_guess w j, ← h]; exact I.tr_output w k

end InvCircuit

public lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

public lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : (wireClass c v).hasObs = false)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  have hge : 64 ≤ i.val := by
    by_contra hlt
    have hobs : (wireClass c v).hasObs = true := by
      rw [wireClass, WireClass.hasObs_ofSupport]
      exact ⟨i, hi, by omega⟩
    rw [hnobs] at hobs
    exact Bool.noConfusion hobs
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
    Fin.ext (by simp [Fin.natAdd]; omega)
  rw [hi', inputWires_natAdd, inputWires_natAdd]

public lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (hc : wireClass c v = .const)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  have hemp : c.program.wireSupport v = ∅ :=
    (WireClass.ofSupport_eq_const_iff _).mp hc
  exact absurd (hemp ▸ hi) (Finset.notMem_empty i)

public lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; simp at hmem
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

public lemma card_wireClass_partition {α : Type*} [Fintype α] (f : α → WireClass) :
    (Finset.univ.filter (f · = .const)).card + (Finset.univ.filter (f · = .obs)).card +
      (Finset.univ.filter (f · = .guess)).card + (Finset.univ.filter (f · = .mix)).card =
      Fintype.card α := by
  have hsplit : ∀ b : Bool,
      (Finset.univ.filter (f · = ⟨b, false⟩)).card + (Finset.univ.filter (f · = ⟨b, true⟩)).card =
        (Finset.univ.filter (fun x => (f x).hasObs = b)).card := fun b => by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x => (f x).hasObs = b)) (fun x => (f x).hasGuess = true)
    simp only [Finset.filter_filter, Bool.not_eq_true] at h
    have hf : ∀ g : Bool, Finset.univ.filter (fun x => (f x).hasObs = b ∧ (f x).hasGuess = g) =
        Finset.univ.filter (f · = ⟨b, g⟩) := fun g => by ext x; simp [WireClass.ext_iff]
    rw [hf true, hf false] at h; omega
  have htop := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => (f x).hasObs = true)
  simp only [Finset.card_univ, Bool.not_eq_true] at htop
  have h0 := hsplit false; have h1 := hsplit true
  dsimp only [WireClass.const, WireClass.obs, WireClass.guess, WireClass.mix]
  omega

public lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := by
  simpa [gatesOf, Fintype.card_fin] using card_wireClass_partition (fun r => wireClass c (.gate r))

public lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := by
  have hsub : S.image c.outputs ⊆ G.image Wire.gate := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hout⟩ := hSG k hk
    exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h)] at hcard

public lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := by
  have hle := card_le_of_outputs_are_gates c hinj (outputsOf c .mix) (gatesOf c .mix \ R)
    fun k hk => let ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
      ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun hrR => hRout r hrR k hkr⟩, hkr⟩
  rw [Finset.card_sdiff_of_subset hR] at hle
  have := Finset.card_le_card hR; omega

public lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
  have hG0 : gatesOf c .guess = ∅ := Finset.card_eq_zero.mp hG
  have himg : (guessInIndices c).image φ = (outputsOf c .guess).image c.outputs := by
    ext x
    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, hk, hkj⟩
    · rintro ⟨k, hk, rfl⟩
      have hmem := mem_outputsOf.mp hk
      rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [hi, wireClass_castAdd] at hmem; simp at hmem
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd (hG0 ▸ mem_gatesOf.mpr (hr ▸ hmem)) (Finset.notMem_empty r)
  calc (guessInIndices c).card
      = ((guessInIndices c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
    _ = ((outputsOf c .guess).image c.outputs).card := congrArg Finset.card himg
    _ = (outputsOf c .guess).card := Finset.card_image_of_injective _ hinj

public lemma InvCircuit.guess_eval_surjective (I : InvCircuit) :
    Function.Surjective fun (g : Fin I.rs.prod) (k : outputsOf I.c .guess) =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val) := by
  intro f
  let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
    if h : k ∈ outputsOf I.c .guess then f ⟨k, h⟩ else false
  refine ⟨I.guess w, funext fun ⟨k, hk⟩ => ?_⟩
  have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by
    rw [mem_outputsOf.mp hk]
  have htr := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
  show I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = f ⟨k, hk⟩
  rw [← htr]
  have hout := I.tr_output w k
  dsimp only [InvCircuit.tr, InvCircuit.env] at hout
  rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]

public lemma InvCircuit.outputs_injective (I : InvCircuit) : Function.Injective I.c.outputs := by
  intro k₁ k₂ heq
  have h1 := I.tr_output (BitVec.twoPow 64 k₁.val) k₁
  have h2 := I.tr_output (BitVec.twoPow 64 k₁.val) k₂
  rw [heq, h2] at h1
  by_cases hk : k₂ = k₁
  · exact hk.symm
  · rw [twoPow_getLsbD k₁ k₂, twoPow_getLsbD k₁ k₁] at h1
    simp [hk] at h1

public lemma InvCircuit.outputsOf_const_empty (I : InvCircuit) : outputsOf I.c .const = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun k _ hconst => by
    have htr := trace_const_of_empty_support I.c (I.c.outputs k) hconst
      (I.env 0#64) (I.env (BitVec.allOnes 64))
    have e0 := I.tr_output 0#64 k
    have e1 := I.tr_output (BitVec.allOnes 64) k
    dsimp only [InvCircuit.tr] at e0 e1
    rw [htr, e1, BitVec.getLsbD_allOnes, decide_eq_true k.isLt, BitVec.getLsbD_zero] at e0
    exact Bool.noConfusion e0

public lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := by
  have hcard := Fintype.card_le_of_surjective _ I.guess_eval_surjective
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

public lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)

lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  suffices ∀ {g : ℕ} (p : Program gf2Sig n g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r from
    this p r a j h
  intro g p
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')

public structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
  isXor : Bool
  lhs : Wire n g
  rhs : Wire n g
  lhs_lt : ∀ k : Fin g, lhs = .gate k → k < r
  rhs_lt : ∀ k : Fin g, rhs = .gate k → k < r
  supp_eq : p.wireSupport (.gate r) = p.wireSupport lhs ∪ p.wireSupport rhs
  trace_eq : ∀ x, p.trace gf2Interp x (.gate r) =
    boolBin isXor (p.trace gf2Interp x lhs) (p.trace gf2Interp x rhs)

def BinGate.swap {n g : ℕ} {p : Program gf2Sig n g} {r : Fin g} (G : BinGate p r) :
    BinGate p r where
  isXor := G.isXor
  lhs := G.rhs
  rhs := G.lhs
  lhs_lt := G.rhs_lt
  rhs_lt := G.lhs_lt
  supp_eq := by rw [G.supp_eq, Finset.union_comm]
  trace_eq x := by rw [G.trace_eq, boolBin_comm]

public lemma BinGate.wireClass_eq {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) :
    wireClass c (.gate r) = (wireClass c G.lhs).join (wireClass c G.rhs) := by
  rw [wireClass, wireClass, wireClass, G.supp_eq, WireClass.ofSupport_union]

public lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64} {u : Wire (64 + D) c.size}
    (hu : (wireClass c u).hasGuess = false) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    ∃ j : Fin c.size, u = .gate j ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · rw [wireClass_natAdd] at hu; cases hu
  · cases ho : (wireClass c (.gate k)).hasObs
    · exact Or.inr ⟨k, rfl, Finset.mem_union_left _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩
    · exact Or.inr ⟨k, rfl, Finset.mem_union_right _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩

public lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireClass c (.gate r) ≠ .const) :
    Nonempty (BinGate c.program r) := by
  have htrace : ∀ {U : Type} (I : Interpretation gf2Sig U) (x : Fin (64 + D) → U),
      c.program.trace I x (.gate r) =
        I (c.program.lines r).op (fun a => c.program.trace I x ((c.program.lines r).wires a)) :=
    fun I x => by show c.program.eval I x r = _; rw [← Program.lines_eval]; rfl
  have hs : c.program.wireSupport (.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) :=
    htrace (supportInterpretation gf2Sig (64 + D)) (fun i => {i})
  have hv := fun x => htrace gf2Interp x
  have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = Wire.gate k → k.val < r.val :=
    fun a k h => program_wire_gate_lt c.program r a k h
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    have hemp : c.program.wireSupport (.gate r) = ∅ := by
      rw [hs]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; rintro ⟨a, _⟩; exact Fin.elim0 a
    exact absurd ((WireClass.ofSupport_eq_const_iff _).mpr hemp) hne
  | xor =>
    exact ⟨⟨true, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩
  | and =>
    exact ⟨⟨false, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩

public lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf c .obs)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (outputsOf c .obs).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆ lowBits 4 := fun k hk =>
    mem_lowBits.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
  have hle := (Finset.card_le_card hsub).trans_eq (card_lowBits (n := 4) (by decide))
  omega

lemma trace_guess_eq_false_of_support_zero {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hconst : gatesOf c .const = ∅) (x : Fin (64 + D) → Bool)
    (v : Wire (64 + D) c.size) (hv : wireClass c v = .guess)
    (hx : ∀ ι ∈ c.program.wireSupport v, x ι = false) :
    c.program.trace gf2Interp x v = false := by
  have hgate : ∀ r : Fin c.size, wireClass c (.gate r) = .guess →
      (∀ ι ∈ c.program.wireSupport (.gate r), x ι = false) →
      c.program.trace gf2Interp x (.gate r) = false := by
    intro r
    induction r using WellFoundedLT.induction with
    | _ r ih =>
      intro hr hxr
      obtain ⟨G⟩ := binGate_of_nonconst c r (by simp [hr])
      have hjoin := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [hr]))
      have hchild : ∀ w : Wire (64 + D) c.size,
          (∀ k : Fin c.size, w = .gate k → k < r) →
          (wireClass c w).hasObs = false →
          (∀ ι ∈ c.program.wireSupport w, x ι = false) →
          c.program.trace gf2Interp x w = false := by
        intro w hwlt hwO hxw
        rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
        · rw [wireClass_castAdd] at hwO; cases hwO
        · rw [Program.trace_input]
          exact hxw _ (by simp [Program.wireSupport])
        · cases hk : (wireClass c (.gate k)).hasGuess
          · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext hwO hk)) (Finset.notMem_empty k)
          · exact ih k (hwlt k rfl) (WireClass.ext hwO hk) hxw
      rw [G.trace_eq,
        hchild _ G.lhs_lt hjoin.1 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_left _ hι)),
        hchild _ G.rhs_lt hjoin.2 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_right _ hι))]
      cases G.isXor <;> rfl
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · rw [Program.trace_input]
    exact hx _ (by simp [Program.wireSupport])
  · exact hgate r hv hx

public lemma S_guess_local_clear_forces_guess_zero (I : InvCircuit)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card)
    (hconst : gatesOf I.c .const = ∅)
    (g : ℕ) (hGg : (gatesOf I.c .guess).card ≤ g) (hg : 1 ≤ g := by omega)
    (v : Wire (64 + digitWidth I.rs) I.c.size) (hv : wireClass I.c v = .guess) :
    ∃ S : Finset (Fin 64), S ⊆ outputsOf I.c .guess ∧ S.card ≤ 2 * g ∧
      ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w v = false := by
  classical
  set D := digitWidth I.rs
  have hD : D = (outputsOf I.c .guess).card :=
    digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod
  let Φ : (Fin D → Bool) → (outputsOf I.c .guess → Bool) := fun x k =>
    I.c.program.trace gf2Interp (Fin.addCases (fun _ => false) x) (I.c.outputs k.val)
  have hΦ_eq : ∀ (o : u64) (g : Fin I.rs.prod) (k : outputsOf I.c .guess),
      I.c.program.trace gf2Interp (inputWires I.rs o g) (I.c.outputs k.val) =
        Φ (digitBits I.rs g) k := fun o g k => by
    apply Program.trace_congr
    intro ι hι
    have hnobs : (wireClass I.c (I.c.outputs k.val)).hasObs = false := by
      rw [mem_outputsOf.mp k.property]
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (I.c.outputs k.val)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hnobs] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', inputWires_natAdd, Fin.addCases_right]
  have hsurjΦ : Function.Surjective Φ := fun f => by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective f
    refine ⟨digitBits I.rs g, funext fun k => ?_⟩
    rw [← hΦ_eq 0#64 g k]
    exact congrFun hg k
  have hinjΦ : Function.Injective Φ :=
    ((Fintype.bijective_iff_surjective_and_card Φ).mpr
      ⟨hsurjΦ, by rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe, hD]⟩).1
  let T : Finset (Fin D) := Finset.univ.filter fun j =>
    ∃ r ∈ gatesOf I.c .guess, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r)
  have hTcard : T.card ≤ 2 * g := by
    let wireToGuess : Wire (64 + D) I.c.size → Finset (Fin D)
      | .input ι => Fin.addCases (fun _ => ∅) (fun j => {j}) ι
      | .gate _ => ∅
    have hwCard : ∀ u : Wire (64 + D) I.c.size, (wireToGuess u).card ≤ 1 := fun u => by
      rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
      · simp [wireToGuess]
      · simp [wireToGuess]
      · simp [wireToGuess]
    let dir : Fin I.c.size → Finset (Fin D) := fun r =>
      if hr : wireClass I.c (.gate r) ≠ .const then
        let G := Classical.choice (binGate_of_nonconst I.c r hr)
        wireToGuess G.lhs ∪ wireToGuess G.rhs
      else ∅
    have hdirCard : ∀ r, (dir r).card ≤ 2 := fun r => by
      dsimp only [dir]
      split_ifs with hr
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hwCard _) (hwCard _))
      · simp
    have hreach : ∀ r : Fin I.c.size, r ∈ gatesOf I.c .guess →
        ∀ j : Fin D, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r) →
          j ∈ (gatesOf I.c .guess).biUnion dir := by
      intro r
      induction r using WellFoundedLT.induction with
      | _ r ih =>
        intro hr j hj
        have hrne : wireClass I.c (.gate r) ≠ .const := by simp [mem_gatesOf.mp hr]
        let G := Classical.choice (binGate_of_nonconst I.c r hrne)
        have hjoin := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr]))
        have hstep : ∀ u : Wire (64 + D) I.c.size,
            (∀ k, u = .gate k → k < r) → (wireClass I.c u).hasObs = false →
            Fin.natAdd 64 j ∈ I.c.program.wireSupport u →
            (u = G.lhs ∨ u = G.rhs) → j ∈ (gatesOf I.c .guess).biUnion dir := by
          intro u hult huO hju huLR
          rcases wire_cases u with ⟨i, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hju
            have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hju))
            subst hjj'
            refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
            dsimp only [dir]; rw [dite_eq_left hrne]
            rcases huLR with hL | hR
            · exact Finset.mem_union_left _ (by rw [← hL]; simp [wireToGuess])
            · exact Finset.mem_union_right _ (by rw [← hR]; simp [wireToGuess])
          · cases hk : (wireClass I.c (.gate k)).hasGuess
            · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext huO hk)) (Finset.notMem_empty k)
            · exact ih k (hult k rfl) (mem_gatesOf.mpr (WireClass.ext huO hk)) j hju
        rw [G.supp_eq, Finset.mem_union] at hj
        rcases hj with hL | hR
        · exact hstep G.lhs G.lhs_lt hjoin.1 hL (Or.inl rfl)
        · exact hstep G.rhs G.rhs_lt hjoin.2 hR (Or.inr rfl)
    have hsub : T ⊆ (gatesOf I.c .guess).biUnion dir := fun j hj => by
      obtain ⟨r, hr, hjr⟩ := (Finset.mem_filter.mp hj).2
      exact hreach r hr j hjr
    calc T.card ≤ ((gatesOf I.c .guess).biUnion dir).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ gatesOf I.c .guess, (dir r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ gatesOf I.c .guess, 2 := Finset.sum_le_sum fun r _ => hdirCard r
      _ = (gatesOf I.c .guess).card * 2 := by simp
      _ ≤ 2 * g := by omega
  let J := guessInIndices I.c
  have hJc_sub_T : Jᶜ ⊆ T := by
    intro j hj
    by_contra hjT
    have hjJ : j ∉ J := Finset.mem_compl.mp hj
    let x0 : Fin D → Bool := fun _ => false
    let x1 : Fin D → Bool := fun j' => decide (j' = j)
    have hΦeq : Φ x0 = Φ x1 := funext fun ⟨k, hk⟩ => by
      apply Program.trace_congr
      intro ι hι
      have hne : ι ≠ Fin.natAdd 64 j := by
        intro hEq
        subst hEq
        rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j', hj'⟩ | ⟨r, hr⟩
        · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
        · rw [hj'] at hι
          simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hι
          have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hι))
          exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hjj' ▸ hj'⟩)
        · rw [hr] at hι
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hι⟩)
      revert hne
      refine Fin.addCases (fun _ _ => by simp) (fun j' hne => ?_) ι
      simp only [Fin.addCases_right, x0, x1]
      have hne' : j' ≠ j := fun h => hne (by subst h; rfl)
      simp [hne']
    have h01 := congrFun (hinjΦ hΦeq) j
    simp [x0, x1] at h01
  let E := (outputsOf I.c .guess).filter (fun k => ∃ r, I.c.outputs k = .gate r)
  let S_TJ := (outputsOf I.c .guess).filter (fun k => ∃ j ∈ T, I.c.outputs k = .input (Fin.natAdd 64 j))
  let S_E := E ∪ S_TJ
  have hS_E_sub : S_E ⊆ outputsOf I.c .guess :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS_E_card : S_E.card ≤ 2 * g := by
    let φ : Fin D → Wire (64 + D) I.c.size := fun j => .input (Fin.natAdd 64 j)
    have hφ : Function.Injective φ := fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
    have hJimg : J.image φ = (outputsOf I.c .guess \ E).image I.c.outputs := by
      ext u
      simp only [J, guessInIndices, E, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
        exact ⟨k, ⟨hk, fun ⟨_, r, hr⟩ => by rw [hkj] at hr; cases hr⟩, hkj⟩
      · rintro ⟨k, ⟨hk, hnotG⟩, rfl⟩
        rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
        · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
        · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
        · exact absurd ⟨hk, r, hr⟩ hnotG
    have hJcard : J.card = (outputsOf I.c .guess \ E).card := by
      calc J.card = (J.image φ).card := (Finset.card_image_of_injective _ hφ).symm
        _ = ((outputsOf I.c .guess \ E).image I.c.outputs).card := congrArg Finset.card hJimg
        _ = (outputsOf I.c .guess \ E).card := Finset.card_image_of_injective _ I.outputs_injective
    have hTJimg : (T ∩ J).image φ = S_TJ.image I.c.outputs := by
      ext u
      simp only [S_TJ, J, guessInIndices, Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨hjT, k, hk, hkj⟩, rfl⟩
        exact ⟨k, ⟨hk, j, hjT, hkj⟩, hkj⟩
      · rintro ⟨k, ⟨hk, j, hjT, hkj⟩, rfl⟩
        exact ⟨j, ⟨hjT, k, hk, hkj⟩, hkj.symm⟩
    have hTJcard : S_TJ.card = (T ∩ J).card := by
      calc S_TJ.card = (S_TJ.image I.c.outputs).card :=
            (Finset.card_image_of_injective _ I.outputs_injective).symm
        _ = ((T ∩ J).image φ).card := congrArg Finset.card hTJimg.symm
        _ = (T ∩ J).card := Finset.card_image_of_injective _ hφ
    have hdisj : Disjoint E S_TJ := Finset.disjoint_left.mpr fun k hkE hkTJ => by
      obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hkE
      obtain ⟨_, j, _, hj⟩ := Finset.mem_filter.mp hkTJ
      rw [hr] at hj; cases hj
    have hEcard : E.card = Jᶜ.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hJcard
      change J.card = (outputsOf I.c .guess).card - E.card at hJcard
      have hEle : E.card ≤ (outputsOf I.c .guess).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_compl, Fintype.card_fin]
      change E.card = D - J.card
      omega
    have hTsplit : (T ∩ J).card + Jᶜ.card = T.card := by
      have hunion : (T ∩ J) ∪ Jᶜ = T := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun h => h.elim (·.1) (fun hj => hJc_sub_T (Finset.mem_compl.mpr hj)),
          fun hjT => by by_cases hj : j ∈ J <;> [exact Or.inl ⟨hjT, hj⟩; exact Or.inr hj]⟩
      have hd : Disjoint (T ∩ J) Jᶜ := Finset.disjoint_left.mpr fun j hj1 hj2 =>
        Finset.mem_compl.mp hj2 (Finset.mem_inter.mp hj1).2
      rw [← Finset.card_union_of_disjoint hd, hunion]
    rw [Finset.card_union_of_disjoint hdisj, hEcard, hTJcard]
    omega
  have hS_E_zero : ∀ w : u64, (∀ k ∈ S_E, w.getLsbD k.val = false) →
      ∀ j ∈ T, I.digit w j = false := by
    intro w hw
    let x' : Fin D → Bool := fun j => if j ∈ T then false else I.digit w j
    have hΦeq : Φ (I.digit w) = Φ x' := funext fun ⟨k, hk⟩ => by
      rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
      · simp only [Φ, hj, Program.trace_input, Fin.addCases_right, x']
        split_ifs with hjT
        · have hkS : k ∈ S_E := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, j, hjT, hj⟩)
          exact (I.digit_of_output hj w).trans (hw k hkS)
        · rfl
      · have hkE : k ∈ S_E := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, r, hr⟩)
        have hLHS : Φ (I.digit w) ⟨k, hk⟩ = false := by
          rw [← hΦ_eq (I.obs w) (I.guess w) ⟨k, hk⟩]
          exact (I.tr_output w k).trans (hw k hkE)
        have hRHS : Φ x' ⟨k, hk⟩ = false := by
          refine trace_guess_eq_false_of_support_zero I.c hconst _ _ (mem_outputsOf.mp hk) fun ι hι => ?_
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          have hge : 64 ≤ ι.val := by
            by_contra hlt
            have hobs : (wireClass I.c (I.c.outputs k)).hasObs = true := by
              rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
            rw [mem_outputsOf.mp hk] at hobs; cases hobs
          have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hι', Fin.addCases_right]
          have hjT : (⟨ι.val - 64, by omega⟩ : Fin D) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hr ▸ hι' ▸ hι⟩
          simp [x', hjT]
        rw [hLHS, hRHS]
    intro j hjT
    have hEq := congrFun (hinjΦ hΦeq) j
    simpa [x', hjT] using hEq
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · by_cases hjJ : j ∈ J
    · obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hjJ).2
      refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp; omega, fun w hw => ?_⟩
      rw [I.tr_guess, I.digit_of_output hkj w]
      exact hw k (Finset.mem_singleton_self k)
    · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
      rw [I.tr_guess]
      exact hS_E_zero w hw j (hJc_sub_T (Finset.mem_compl.mpr hjJ))
  · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
    refine trace_guess_eq_false_of_support_zero I.c hconst _ _ hv fun ι hι => ?_
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (.gate r)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hv] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', InvCircuit.env, inputWires_natAdd]
    exact hS_E_zero w hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, mem_gatesOf.mpr hv, hι' ▸ hι⟩)

public lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hmin : IsLeast ↑(gatesOf c .mix) r₀) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := by
  have hrM := mem_gatesOf.mp hmin.1
  obtain ⟨G⟩ := binGate_of_nonconst c r₀ (by simp [hrM])
  have hnotMix : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r₀) → wireClass c u ≠ .mix := by
    intro u hu hM
    rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at hM; simp at hM
    · rw [wireClass_natAdd] at hM; simp at hM
    · exact absurd (hmin.2 (mem_gatesOf.mpr hM)) (not_le.mpr (hu k rfl))
  have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
    G.wireClass_eq.symm.trans hrM
  have hjoin_split : ∀ a b : WireClass, a.join b = .mix → a ≠ .mix → b ≠ .mix →
      (a = .obs ∧ b = .guess) ∨ (a = .guess ∧ b = .obs) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> decide
  rcases hjoin_split _ _ hjoin (hnotMix G.lhs G.lhs_lt) (hnotMix G.rhs G.rhs_lt) with
    ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨G, hl, hr⟩
  · exact ⟨G.swap, hr, hl⟩

public lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := by
  obtain ⟨G, hl, hg⟩ :=
    earliestMixGate_inputs c (r₀ := r) ⟨hrMix, fun k _ => by rw [Fin.le_def]; omega⟩
  have hnotGate : ∀ u : Wire (64 + D) c.size, (∀ k, u = .gate k → k < r) → ∀ k, u ≠ .gate k :=
    fun u hu k hk => absurd (hu k hk : k.val < r.val) (by omega)
  obtain ⟨i, hi⟩ : ∃ i : Fin 64, G.lhs = .input (Fin.castAdd D i) := by
    rcases wire_cases G.lhs with h | ⟨j, hj⟩ | ⟨k, hk⟩
    · exact h
    · rw [hj, wireClass_natAdd] at hl; simp at hl
    · exact absurd hk (hnotGate _ G.lhs_lt k)
  obtain ⟨j, hj⟩ : ∃ j : Fin D, G.rhs = .input (Fin.natAdd 64 j) := by
    rcases wire_cases G.rhs with ⟨i', hi'⟩ | h | ⟨k, hk⟩
    · rw [hi', wireClass_castAdd] at hg; simp at hg
    · exact h
    · exact absurd hk (hnotGate _ G.rhs_lt k)
  exact ⟨G.isXor, i, j, fun x => by simpa [hi, hj, Program.trace_input] using G.trace_eq x⟩

public inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) : Wire (64 + D) s → Wire (64 + D) s → Prop
  | gateGate : Gate1MixedShape r₀ (.gate r₀) (.gate r₀)
  | gateObs (i : Fin 64) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.castAdd D i))
  | gateGuess (j : Fin D) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.natAdd 64 j))
  | obsGuess (i : Fin 64) (j : Fin D) :
      Gate1MixedShape r₀ (.input (Fin.castAdd D i)) (.input (Fin.natAdd 64 j))

public lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := by
  have hrM := mem_gatesOf.mp hr₁Mix
  obtain ⟨G⟩ := binGate_of_nonconst c r₁ (by simp [hrM])
  have toR₀ : ∀ {u : Wire (64 + D) c.size} {k : Fin c.size},
      (∀ k, u = .gate k → k < r₁) → u = .gate k → u = .gate r₀ := fun {_ k} hlt hk =>
    hk.trans (congrArg Wire.gate (Fin.ext (by have : k.val < r₁.val := hlt k hk; omega)))
  have hShape : Gate1MixedShape r₀ G.lhs G.rhs ∨ Gate1MixedShape r₀ G.rhs G.lhs := by
    have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
      G.wireClass_eq.symm.trans hrM
    rcases wire_cases G.lhs with ⟨i, hv⟩ | ⟨j, hv⟩ | ⟨k, hv⟩ <;>
      rcases wire_cases G.rhs with ⟨i', hv'⟩ | ⟨j', hv'⟩ | ⟨k', hv'⟩
    · rw [hv, hv', wireClass_castAdd, wireClass_castAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inl (by rw [hv, hv']; exact .obsGuess i j')
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateObs i)
    · exact Or.inr (by rw [hv, hv']; exact .obsGuess i' j)
    · rw [hv, hv', wireClass_natAdd, wireClass_natAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateGuess j)
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateObs i')
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateGuess j')
    · exact Or.inl (by rw [toR₀ G.lhs_lt hv, toR₀ G.rhs_lt hv']; exact .gateGate)
  exact hShape.elim (⟨G, ·⟩) (⟨G.swap, ·⟩)
