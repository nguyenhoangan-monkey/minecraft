module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Reference
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

/-!
# Three gates are not enough for chunks `(1, 0)` and `(1, 1)`

For the chunks `(1, 0)` and `(1, 1)`, no decoder circuit with at most three gates recovers the
world seed from the decoration seed while guessing at most `2 ^ 58` times.

The file has three parts. The first part sets up the shared circuit framework. The
`Example_1_0` and `Example_1_1` namespaces then prove the two chunks; they classify circuits
the same way, so they use the same declaration names. The second proof reuses the general
lemmas from the first.
-/

open Cslib.Circuits

def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor
  · exact Bool.and_comm x y
  · exact Bool.xor_comm x y

lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.ext_iff, eq_comm]

lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b) (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hab, decide_eq_false hmb] at h'
  cases isXor <;> exact Bool.noConfusion h'

def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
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

lemma digitBits_allTrue_bound (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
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

lemma digitBits_local_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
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

/-! ### Forcing a free digit bit with a few pinned bits -/

/-- If bit `i` of `d` is set, `d` is at least `2 ^ i` plus whatever sits below bit `i`. -/
lemma two_pow_add_mod_le {d i : ℕ} (hi : d.testBit i = true) : 2 ^ i + d % 2 ^ i ≤ d := by
  have hdiv := Nat.div_add_mod d (2 ^ i)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at hi
  generalize d / 2 ^ i = q at hi hdiv
  have hq : 1 ≤ q := by by_contra h; obtain rfl : q = 0 := by omega
                        simp at hi
  have := Nat.le_mul_of_pos_right (2 ^ i) hq
  omega

/-- Two set bits `i > j` make `d ≥ 2 ^ i + 2 ^ j`. -/
lemma two_pow_add_two_pow_le {d i j : ℕ} (hji : j < i) (hi : d.testBit i = true)
    (hj : d.testBit j = true) : 2 ^ i + 2 ^ j ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 : 2 ^ j ≤ d % 2 ^ i := Nat.ge_two_pow_of_testBit (by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hji, Bool.true_and, hj])
  omega

/-- Three set bits `i > j > k` make `d ≥ 2 ^ i + 2 ^ j + 2 ^ k`. -/
lemma two_pow_add_two_pow_add_two_pow_le {d i j k : ℕ} (hji : j < i) (hkj : k < j)
    (hi : d.testBit i = true) (hj : d.testBit j = true) (hk : d.testBit k = true) :
    2 ^ i + 2 ^ j + 2 ^ k ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 := two_pow_add_two_pow_le (d := d % 2 ^ i) hkj
    (by rw [Nat.testBit_mod_two_pow, decide_eq_true hji, Bool.true_and, hj])
    (by rw [Nat.testBit_mod_two_pow, decide_eq_true (hkj.trans hji), Bool.true_and, hk])
  omega

/-- **Top-bit forcing.** A digit below `r ≤ 2 ^ c - 2 ^ (c - t)` never has all of its top `t` bits
set. So if some digit sets every bit except `a₀`, then `a₀` is one of the top `t` bits, and setting
the other `t - 1` top bits forces `a₀` to `0`. -/
lemma testBit_top_forcing {r c t d₀ : ℕ} (a₀ : Fin c) (ht : t ≤ c)
    (hr : r ≤ 2 ^ c - 2 ^ (c - t)) (hd₀ : d₀ < r)
    (hd₀J : ∀ i : Fin c, i ≠ a₀ → d₀.testBit i.val = true) :
    ∃ K : Finset (Fin c), a₀ ∉ K ∧ K.card ≤ t - 1 ∧
      ∀ d < r, (∀ i ∈ K, d.testBit i.val = true) → d.testBit a₀.val = false := by
  have ha₀_top : c - t ≤ a₀.val := by
    by_contra hlt
    have hge := testBit_top_ge ht fun i hi => hd₀J i fun h => hlt (h ▸ hi)
    omega
  let Top : Finset (Fin c) := Finset.univ.filter (fun i : Fin c => c - t ≤ i.val)
  have hTop_card : Top.card = t := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
      (fun i : Fin c => i.val < c - t)
    have hlt_card : (Finset.univ.filter (fun i : Fin c => i.val < c - t)).card = c - t :=
      Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le c t))
    have hge_eq : Top = Finset.univ.filter (fun i : Fin c => ¬ i.val < c - t) := by
      ext i; simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [← hge_eq, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  have ha₀Top : a₀ ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_top⟩
  refine ⟨Top.erase a₀, Finset.notMem_erase a₀ Top,
    by rw [Finset.card_erase_of_mem ha₀Top, hTop_card], fun d hd hK => ?_⟩
  cases hbit : d.testBit a₀.val
  · rfl
  · exfalso
    have hge := testBit_top_ge ht fun i hi => by
      by_cases hia : i = a₀
      · subst hia; exact hbit
      · exact hK i (Finset.mem_erase.mpr ⟨hia, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    omega

/-- **Single-radix forcing.** A radix `r` with `2 ^ (c - 1) < r` and at most `(2 ^ t - 1) / 2 ^ t`
of `2 ^ c` values: if some digit sets every bit except `a₀`, then at most `t - 1` other bits force
`a₀` to `0` (`testBit_top_forcing`, capping `t` at `c`). -/
lemma testBit_single_forcing {r c t d₀ : ℕ} (a₀ : Fin c) (ht : 1 ≤ t)
    (hb : r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ (c - 1)) (hd₀ : d₀ < r)
    (hd₀J : ∀ i : Fin c, i ≠ a₀ → d₀.testBit i.val = true) :
    ∃ K : Finset (Fin c), a₀ ∉ K ∧ K.card ≤ t - 1 ∧
      ∀ d < r, (∀ i ∈ K, d.testBit i.val = true) → d.testBit a₀.val = false := by
  have hc1 : 1 ≤ c := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (t - 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 2 ^ (c - 1) := ⟨_, rfl⟩
  have hTpos : 0 < T := hT ▸ Nat.two_pow_pos _
  have hCpos : 0 < C := hC ▸ Nat.two_pow_pos _
  have h2t : 2 ^ t = 2 * T := by rw [hT, ← pow_succ']; congr 1; omega
  have h2c : 2 ^ c = 2 * C := by rw [hC, ← pow_succ']; congr 1; omega
  rw [← hT, ← hC, h2t] at hb
  by_cases htc : t ≤ c
  · refine testBit_top_forcing a₀ htc ?_ hd₀ hd₀J
    obtain ⟨U, hU⟩ : ∃ U, U = 2 ^ (c - t) := ⟨_, rfl⟩
    have hCU : C = U * T := by rw [hC, hU, hT, ← pow_add]; congr 1; omega
    rw [← hU, h2c]
    have hb' : r * T ≤ ((2 * T - 1) * U) * T := by rw [mul_assoc, ← hCU]; exact hb
    have hr := Nat.le_of_mul_le_mul_right hb' hTpos
    have hexp : (2 * T - 1) * U = 2 * C - U := by
      rw [Nat.sub_mul, one_mul, hCU, show 2 * T * U = 2 * (U * T) by ring]
    omega
  · have hrc : r ≤ 2 ^ c - 2 ^ (c - c) := by
      rw [Nat.sub_self, pow_zero, h2c]
      have h1 : (2 * T - 1) * C < 2 * C * T := by
        rw [Nat.sub_mul, one_mul]
        have : 2 * T * C = 2 * C * T := by ring
        have : 0 < 2 * T * C := by positivity
        omega
      have h2 : r * T < 2 * C * T := lt_of_le_of_lt hb h1
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
    obtain ⟨K, hK, hKc, hF⟩ := testBit_top_forcing a₀ le_rfl hrc hd₀ hd₀J
    exact ⟨K, hK, by omega, hF⟩

/-- **Two missing bits in one radix.** A radix with `2 ^ (c - 1) < r < (4 / 7) 2 ^ c`, where some
digit sets every bit except `a₀, a₁`: at most two other bits force `a₀` or `a₁` to `0`. If the top
bit is not missing then the second bit is (else that digit is `≥ (3 / 4) 2 ^ c`), and the top bit
forces it. If the top bit is missing, the second bit forces it unless the second bit is missing too;
then bits `c - 3, c - 4` force the top bit, since `2 ^ (c - 1) + 2 ^ (c - 3) + 2 ^ (c - 4)` is
`(11 / 16) 2 ^ c ≥ (4 / 7) 2 ^ c`. -/
lemma testBit_two_missing_forcing {r c d₀ : ℕ} (a₀ a₁ : Fin c) (h01 : a₀ ≠ a₁)
    (hr : 2 ^ (c - 1) < r) (hb : 7 * r < 4 * 2 ^ c) (hd₀ : d₀ < r)
    (hd₀J : ∀ i : Fin c, i ≠ a₀ → i ≠ a₁ → d₀.testBit i.val = true) :
    ∃ K : Finset (Fin c), K.card ≤ 2 ∧ (∀ i ∈ K, i ≠ a₀ ∧ i ≠ a₁) ∧ ∃ e, (e = a₀ ∨ e = a₁) ∧
      ∀ d < r, (∀ i ∈ K, d.testBit i.val = true) → d.testBit e.val = false := by
  have hc2 : 2 ≤ c := by
    by_contra h
    exact h01 (Fin.ext (by have := a₀.isLt; have := a₁.isLt; omega))
  have hc4 : 4 ≤ c := by
    rcases (show c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with rfl | rfl | h
    · norm_num at hr hb; omega
    · norm_num at hr hb; omega
    · exact h
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (c - 4) := ⟨_, rfl⟩
  have hp : ∀ k ≤ 4, 2 ^ (c - k) * 2 ^ k = 16 * X := fun k hk => by
    rw [← pow_add, hX, show (16 : ℕ) = 2 ^ 4 from rfl, mul_comm, ← pow_add]; congr 1; omega
  have h1 := hp 1 (by omega); have h2 := hp 2 (by omega); have h3 := hp 3 (by omega)
  have h0 : 2 ^ c = 16 * X := by simpa using hp 0 (by omega)
  norm_num at h1 h2 h3
  let top : Fin c := ⟨c - 1, by omega⟩
  let sec : Fin c := ⟨c - 2, by omega⟩
  let thr : Fin c := ⟨c - 3, by omega⟩
  let fou : Fin c := ⟨c - 4, by omega⟩
  -- No digit below `r` sets both top bits, or the top bit with bits `c - 3` and `c - 4`.
  have hts : ∀ d < r, d.testBit top.val = true → d.testBit sec.val = true → False := fun d hd ht hs => by
    have := two_pow_add_two_pow_le (by simp only [top, sec]; omega) ht hs
    simp only [top, sec] at this; omega
  have htf : ∀ d < r, d.testBit top.val = true → d.testBit thr.val = true →
      d.testBit fou.val = true → False := fun d hd ht h3' h4' => by
    have := two_pow_add_two_pow_add_two_pow_le (by simp only [top, thr]; omega)
      (by simp only [thr, fou]; omega) ht h3' h4'
    simp only [top, thr, fou] at this; omega
  have hne : ∀ x y : Fin c, x.val ≠ y.val → x ≠ y := fun x y h e => h (congrArg Fin.val e)
  by_cases htop : top = a₀ ∨ top = a₁
  · by_cases hsec : sec = a₀ ∨ sec = a₁
    · -- Missing bits are the top two; bits `c - 3, c - 4` force the top bit.
      have hv : c - 2 ≤ a₀.val ∧ c - 2 ≤ a₁.val := by
        have hv01 : a₀.val ≠ a₁.val := fun h => h01 (Fin.ext h)
        have ht' : c - 1 = a₀.val ∨ c - 1 = a₁.val := htop.imp (congrArg Fin.val) (congrArg Fin.val)
        have hs' : c - 2 = a₀.val ∨ c - 2 = a₁.val := hsec.imp (congrArg Fin.val) (congrArg Fin.val)
        have := a₀.isLt; have := a₁.isLt
        omega
      have hlow : ∀ i : Fin c, i.val < c - 2 → i ≠ a₀ ∧ i ≠ a₁ := fun i hi =>
        ⟨fun e => by rw [e] at hi; omega, fun e => by rw [e] at hi; omega⟩
      have hthr := hlow thr (by simp only [thr]; omega)
      have hfou := hlow fou (by simp only [fou]; omega)
      refine ⟨{thr, fou}, Finset.card_le_two, fun i hi => ?_, top, htop,
        fun d hd hK => ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hthr
        · rw [Finset.mem_singleton.mp hi]; exact hfou
      · cases hbit : d.testBit top.val
        · rfl
        · exact (htf d hd hbit (hK thr (Finset.mem_insert_self _ _))
            (hK fou (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).elim
    · push Not at hsec
      refine ⟨{sec}, by simp, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hsec,
        top, htop, fun d hd hK => ?_⟩
      cases hbit : d.testBit top.val
      · rfl
      · exact (hts d hd hbit (hK sec (Finset.mem_singleton_self _))).elim
  · push Not at htop
    have hsec : sec = a₀ ∨ sec = a₁ := by
      by_contra hs
      push Not at hs
      exact hts d₀ hd₀ (hd₀J top htop.1 htop.2) (hd₀J sec hs.1 hs.2)
    refine ⟨{top}, by simp, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact htop,
      sec, hsec, fun d hd hK => ?_⟩
    cases hbit : d.testBit sec.val
    · rfl
    · exact (hts d hd (hK top (Finset.mem_singleton_self _)) hbit).elim

/-- Pinning the digit bits in `K` to `1` forces digit bit `e` to `0` in every guess. -/
def Forces (rs : List ℕ) (K : Finset (Fin (digitWidth rs))) (e : Fin (digitWidth rs)) : Prop :=
  ∀ g : Fin rs.prod, (∀ u ∈ K, digitBits rs g u = true) → digitBits rs g e = false

/-- The bits of `J` that fall in the first radix of `r :: rs`. -/
def headPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin c) :=
  Finset.univ.filter fun i => Fin.castAdd W i ∈ J

/-- The bits of `J` that fall in the remaining radices of `r :: rs`. -/
def tailPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin W) :=
  Finset.univ.filter fun j => Fin.natAdd c j ∈ J

lemma mem_headPart {c W : ℕ} {J : Finset (Fin (c + W))} {i : Fin c} :
    i ∈ headPart J ↔ Fin.castAdd W i ∈ J := by simp [headPart]

lemma mem_tailPart {c W : ℕ} {J : Finset (Fin (c + W))} {j : Fin W} :
    j ∈ tailPart J ↔ Fin.natAdd c j ∈ J := by simp [tailPart]

/-- Bits outside `B` fill `A` once `A` and `B` are disjoint and together have `c` elements. -/
lemma card_add_card_le_of_disjoint {c : ℕ} (A B : Finset (Fin c)) (h : ∀ i ∈ B, i ∉ A) :
    A.card + B.card ≤ c := by
  have hu := Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hA hB => h i hB hA)
  have := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at this
  omega

lemma mem_of_card_add_card_eq {c : ℕ} (A B : Finset (Fin c)) (h : ∀ i ∈ B, i ∉ A)
    (heq : A.card + B.card = c) (i : Fin c) (hi : i ∉ B) : i ∈ A := by
  by_contra hiA
  have := card_add_card_le_of_disjoint (insert i A) B fun j hj hjA => by
    rcases Finset.mem_insert.mp hjA with rfl | hjA
    · exact hi hj
    · exact h j hj hjA
  rw [Finset.card_insert_of_notMem hiA] at this
  omega

/-- What the first radix and the remaining radices of `r :: rs` inherit from a guess `g₀` that
sets every bit of `J`: the first digit `g₀ / P` sets the head bits and the rest `g₀ mod P` sets the
tail bits, so `2 ^ |J_head| ≤ r` and `2 ^ |J_tail| ≤ P` (strictly if the tail has a free bit). -/
lemma digitBits_cons_facts (r : ℕ) (rs : List ℕ) (J : Finset (Fin (Nat.clog 2 r + digitWidth rs)))
    (g₀ : Fin (r :: rs).prod) (hg₀ : ∀ j ∈ J, digitBits (r :: rs) g₀ j = true) :
    0 < rs.prod ∧ g₀.val / rs.prod < r ∧ J.card = (headPart J).card + (tailPart J).card ∧
    (∀ i ∈ headPart J, (g₀.val / rs.prod).testBit i.val = true) ∧
    (∀ j ∈ tailPart J, digitBits rs (Fin.modNat (m := r) g₀) j = true) ∧
    2 ^ (headPart J).card ≤ r ∧ 2 ^ (tailPart J).card ≤ rs.prod ∧
    ((tailPart J).card < digitWidth rs → 2 ^ (tailPart J).card < rs.prod) := by
  have hg_lt : g₀.val < r * rs.prod := by simpa [List.prod_cons] using g₀.isLt
  have hP : 0 < rs.prod := by
    rcases Nat.eq_zero_or_pos rs.prod with h | h
    · rw [h] at hg_lt; simp at hg_lt
    · exact h
  have hd₀ : g₀.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
  have hghead : ∀ i ∈ headPart J, (g₀.val / rs.prod).testBit i.val = true := fun i hi =>
    (digitBits_cons_castAdd r rs g₀ i).symm.trans (hg₀ _ (mem_headPart.mp hi))
  have hgtail : ∀ j ∈ tailPart J, digitBits rs (Fin.modNat (m := r) g₀) j = true := fun j hj =>
    (digitBits_cons_natAdd r rs g₀ j).symm.trans (hg₀ _ (mem_tailPart.mp hj))
  have hhead_le : 2 ^ (headPart J).card ≤ r := by
    by_cases hlt : (headPart J).card < Nat.clog 2 r
    · exact ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hlt).le
    · have hle' : (headPart J).card ≤ Nat.clog 2 r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (headPart J)
      have heq : (headPart J).card = Nat.clog 2 r := by omega
      have huniv : headPart J = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact heq)
      have htop := testBit_top_ge (c := Nat.clog 2 r) (t := Nat.clog 2 r) (d := g₀.val / rs.prod)
        le_rfl fun i _ => hghead i (huniv ▸ Finset.mem_univ i)
      simp only [Nat.sub_self, pow_zero] at htop
      rw [heq]; omega
  obtain ⟨ht1, ht2⟩ := digitBits_allTrue_bound rs (tailPart J) _ hgtail
  exact ⟨hP, hd₀, card_fin_add_split J, hghead, hgtail, hhead_le, ht1, ht2⟩

lemma forces_lift_head (r : ℕ) (rs : List ℕ) (J : Finset (Fin (Nat.clog 2 r + digitWidth rs)))
    (K₀ : Finset (Fin (Nat.clog 2 r))) (e : Fin (Nat.clog 2 r)) (hK : K₀ ⊆ headPart J)
    (hF : ∀ d < r, (∀ i ∈ K₀, d.testBit i.val = true) → d.testBit e.val = false) :
    ∃ K ⊆ J, K.card = K₀.card ∧ Forces (r :: rs) K (Fin.castAdd (digitWidth rs) e) := by
  refine ⟨K₀.map ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩, fun u hu => ?_,
    Finset.card_map _, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    exact mem_headPart.mp (hK hi)
  · have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := Nat.pos_of_ne_zero fun h => by rw [h] at hg_lt; simp at hg_lt
    rw [digitBits_cons_castAdd]
    exact hF _ ((Nat.div_lt_iff_lt_mul hP).mpr hg_lt) fun i hi =>
      (digitBits_cons_castAdd r rs g i).symm.trans (hg _ (Finset.mem_map_of_mem _ hi))

lemma forces_lift_tail (r : ℕ) (rs : List ℕ) (J : Finset (Fin (Nat.clog 2 r + digitWidth rs)))
    (K₀ : Finset (Fin (digitWidth rs))) (e : Fin (digitWidth rs)) (hK : K₀ ⊆ tailPart J)
    (hF : Forces rs K₀ e) :
    ∃ K ⊆ J, K.card = K₀.card ∧ Forces (r :: rs) K (Fin.natAdd (Nat.clog 2 r) e) := by
  refine ⟨K₀.map ⟨Fin.natAdd (Nat.clog 2 r), Fin.natAdd_injective _ _⟩, fun u hu => ?_,
    Finset.card_map _, fun g hg => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    exact mem_tailPart.mp (hK hj)
  · rw [digitBits_cons_natAdd]
    exact hF _ fun j hj => (digitBits_cons_natAdd r rs g j).symm.trans
      (hg _ (Finset.mem_map_of_mem _ hj))

/-- **Single forcing.** If the guess space is at most `(2 ^ t - 1) / 2 ^ (t - 1)` times `2 ^ |J|`,
some guess sets every bit of `J`, and `e ∉ J`, then at most `t - 1` bits of `J` force `e` to `0`.
The radix holding `e` must have every other bit in `J` (a second free bit would double its size),
and it is small enough for `testBit_single_forcing`. -/
lemma digitBits_single_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true) (t : ℕ) (ht : 1 ≤ t)
    (hle : rs.prod * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ J.card)
    (e : Fin (digitWidth rs)) (he : e ∉ J) :
    ∃ K ⊆ J, K.card ≤ t - 1 ∧ Forces rs K e := by
  obtain ⟨r, a₀, J₁, emb, P', M', W', ha₀, hprod, -, hJcard, hembJ, hemba, hdig,
    hP'1, -⟩ := digitBits_extract_radix rs J g₀ hg₀ e he
  let c := Nat.clog 2 r
  have hc1 : 1 ≤ c := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have hr : 2 ^ (c - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (t - 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ t - 1 := ⟨_, rfl⟩
  have hTpos : 0 < T := hT ▸ Nat.two_pow_pos _
  have hDT : D + 1 = 2 * T := by
    have : 2 ^ t = 2 * T := by rw [hT, ← pow_succ']; congr 1; omega
    have := Nat.two_pow_pos t
    omega
  rw [← hT, ← hD, hprod, hJcard, pow_add] at hle
  -- Cancel the rest of the space, which is at least `2 ^ M'`.
  have key : r * T ≤ D * 2 ^ J₁.card := by
    have h1 : r * T * 2 ^ M' ≤ D * 2 ^ J₁.card * 2 ^ M' :=
      calc r * T * 2 ^ M' ≤ r * T * P' := Nat.mul_le_mul_left _ hP'1
        _ = r * P' * T := by ring
        _ ≤ D * (2 ^ J₁.card * 2 ^ M') := hle
        _ = D * 2 ^ J₁.card * 2 ^ M' := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)
  have hJ₁_le : J₁.card ≤ c - 1 := by
    have hsub : J₁ ⊆ Finset.univ.erase a₀ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin] at this
  have hJ₁_eq : J₁.card = c - 1 := by
    by_contra hne
    have h1 : 2 * 2 ^ J₁.card ≤ 2 ^ (c - 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : D * 2 ^ J₁.card < 2 * T * 2 ^ J₁.card := by
      rw [← hDT, add_mul, one_mul]; have := Nat.two_pow_pos J₁.card; omega
    have h3 : 2 * T * 2 ^ J₁.card ≤ T * 2 ^ (c - 1) := by
      calc 2 * T * 2 ^ J₁.card = T * (2 * 2 ^ J₁.card) := by ring
        _ ≤ T * 2 ^ (c - 1) := Nat.mul_le_mul_left _ h1
    have h4 : T * 2 ^ (c - 1) < T * r := Nat.mul_lt_mul_of_pos_left hr hTpos
    have h5 : r * T = T * r := mul_comm _ _
    omega
  have hJ₁_all : ∀ i : Fin c, i ≠ a₀ → i ∈ J₁ := by
    have hJ₁_eq_erase : J₁ = Finset.univ.erase a₀ := by
      refine Finset.eq_of_subset_of_card_le
        (fun i hi => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
      omega
    exact fun i hi => hJ₁_eq_erase ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  have hb : r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ (c - 1) := by
    rw [← hT, ← hD, ← hJ₁_eq]; exact key
  obtain ⟨d₀, hd₀, hd₀g⟩ := hdig g₀
  obtain ⟨K₀, ha₀K, hK₀c, hF⟩ := testBit_single_forcing a₀ ht hb hd₀ fun i hi => by
    rw [← hd₀g i]; exact hg₀ _ ((hembJ i).mpr (hJ₁_all i hi))
  refine ⟨K₀.map emb, fun u hu => ?_, by rw [Finset.card_map]; exact hK₀c, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    exact (hembJ i).mpr (hJ₁_all i fun h => ha₀K (h ▸ hi))
  · obtain ⟨d, hd, hdg⟩ := hdig g
    rw [← hemba, hdg a₀]
    exact hF d hd fun i hi => by rw [← hdg i]; exact hg _ (Finset.mem_map_of_mem _ hi)

/-- Shared bookkeeping for the multi-bit forcing lemmas: in `r :: rs`, the free bits `E` split into
those in the first radix and those in the rest, and a free bit of the first radix lies outside its
part of `J`. -/
lemma headPart_free {c W : ℕ} {J E : Finset (Fin (c + W))} (hEJ : ∀ e ∈ E, e ∉ J) :
    ∀ i ∈ headPart E, i ∉ headPart J := fun _ hi hiJ =>
  hEJ _ (mem_headPart.mp hi) (mem_headPart.mp hiJ)

lemma tailPart_free {c W : ℕ} {J E : Finset (Fin (c + W))} (hEJ : ∀ e ∈ E, e ∉ J) :
    ∀ j ∈ tailPart E, j ∉ tailPart J := fun _ hj hjJ =>
  hEJ _ (mem_tailPart.mp hj) (mem_tailPart.mp hjJ)

/-- A list with no radices has no digit bits, so it has no set of two or three free bits. -/
lemma card_digitBits_nil (E : Finset (Fin (digitWidth []))) : E.card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)

/-- A first radix missing two bits beyond `J_head` is more than four times `2 ^ |J_head|`. -/
lemma head_gt_of_missing {r h m : ℕ} (hm : h + m ≤ Nat.clog 2 r) (hm1 : 1 ≤ m) :
    2 ^ (m - 1) * 2 ^ h < r := by
  have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  calc 2 ^ (m - 1) * 2 ^ h = 2 ^ (m - 1 + h) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (Nat.clog 2 r - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ < r := hr

/-- **Pair forcing (`9 > 8`).** If the guess space is at most `2 ^ (|J| + 1)`, some guess sets every
bit of `J`, and `E` holds two free bits, then at most one bit of `J` forces a bit of `E` to `0`.
The two free bits cannot share a radix (it would be twice too big), so they lie in two radices
whose sizes multiply to at most twice their share of `2 ^ |J|`. Since `3 · 3 > 8`, one of them is
at most `3 / 4` of its power of two and `testBit_single_forcing` applies to it. -/
lemma digitBits_pair_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 2) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : rs.prod ≤ 2 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 1 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    -- View `J`, `E` and the answer as sets of positions in `clog 2 r + digitWidth rs`.
    change (r :: rs).prod ≤ 2 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 2 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 1 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, htail1, -⟩ :=
      digitBits_cons_facts r rs J g₀ hg₀
    have hEsplit : Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E =
        (headPart E).card + (tailPart E).card := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 by omega)
      with h0 | h1 | h2
    · have hle' : rs.prod ≤ 2 * 2 ^ (tailPart J).card := by
        refine Nat.le_of_mul_le_mul_left (c := 2 ^ (headPart J).card) ?_ (Nat.two_pow_pos _)
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ e hK₀ hF
      exact ⟨K, hK, by omega, _, mem_tailPart.mp he, hF'⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (tailPart E).card = 1 by omega)
      have haE : a ∈ headPart E := ha ▸ Finset.mem_singleton_self a
      have htE : t ∈ tailPart E := ht ▸ Finset.mem_singleton_self t
      have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have hJh : (headPart J).card = Nat.clog 2 r - 1 := by
        by_contra hne
        have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h2r
        have := Nat.mul_lt_mul_of_lt_of_le h2r htail1 hP
        nlinarith
      have hall : ∀ i, i ≠ a → i ∈ headPart J := fun i hi =>
        mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i (by rw [ha]; simpa using hi)
      by_cases h4 : r * 2 ≤ 3 * 2 ^ (Nat.clog 2 r - 1)
      · obtain ⟨K₀, haK, hK₀c, hF⟩ := testBit_single_forcing (t := 2) a (by norm_num)
          (by norm_num; omega) hd₀ fun i hi => hghead i (hall i hi)
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_head r rs J K₀ a
          (fun i hi => hall i fun h => haK (h ▸ hi)) hF
        exact ⟨K, hK, by omega, _, mem_headPart.mp haE, hF'⟩
      · -- The first radix is above `3 / 4` of its power of two: the rest has less than `4 / 3`
        -- slack.
        have h3 : 3 * rs.prod < 4 * 2 ^ (tailPart J).card := by
          rw [hJh] at hle
          refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (Nat.clog 2 r - 1)) ?_
          nlinarith [Nat.mul_lt_mul_of_pos_right (show 3 * 2 ^ (Nat.clog 2 r - 1) < 2 * r by omega) hP]
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 2
          (by norm_num) (by norm_num; omega) t (tailPart_free hEJ t htE)
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ t hK₀ hF
        exact ⟨K, hK, by omega, _, mem_tailPart.mp htE, hF'⟩
    · exfalso
      have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
      norm_num at h2r
      have := Nat.mul_lt_mul_of_lt_of_le h2r htail1 hP
      nlinarith

/-- **Two free bits with less than `16 / 7` slack.** If `7 · |space| < 16 · 2 ^ |J|`, some guess sets
every bit of `J`, and `E` holds two free bits, then at most two bits of `J` force a bit of `E` to
`0`. Both in one radix: it is below `(4 / 7) 2 ^ c`, and `testBit_two_missing_forcing` applies. In
two radices: the first is at most `7 / 4` of its share (then `testBit_single_forcing` with three top
bits), or the rest has at most `(16 / 7) / (7 / 4) < 7 / 4` slack (`343 > 256`). -/
lemma digitBits_two_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 2) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : 7 * rs.prod < 16 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 2 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    -- View `J`, `E` and the answer as sets of positions in `clog 2 r + digitWidth rs`.
    change 7 * (r :: rs).prod < 16 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 2 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 2 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, htail1, -⟩ :=
      digitBits_cons_facts r rs J g₀ hg₀
    have hEsplit : Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E =
        (headPart E).card + (tailPart E).card := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    have hTpos := Nat.two_pow_pos (tailPart J).card
    have hHpos := Nat.two_pow_pos (headPart J).card
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 by omega)
      with h0 | h1 | h2
    · have hle' : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
        refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ e hK₀ hF
      exact ⟨K, hK, by omega, _, mem_tailPart.mp he, hF'⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (tailPart E).card = 1 by omega)
      have haE : a ∈ headPart E := ha ▸ Finset.mem_singleton_self a
      have htE : t ∈ tailPart E := ht ▸ Finset.mem_singleton_self t
      have hfree := tailPart_free hEJ t htE
      by_cases hJh : (headPart J).card = Nat.clog 2 r - 1
      · have hall : ∀ i, i ≠ a → i ∈ headPart J := fun i hi =>
          mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i (by rw [ha]; simpa using hi)
        by_cases hR1 : r * 4 ≤ 7 * 2 ^ (Nat.clog 2 r - 1)
        · obtain ⟨K₀, haK, hK₀c, hF⟩ := testBit_single_forcing (t := 3) a (by norm_num)
            (by norm_num; omega) hd₀ fun i hi => hghead i (hall i hi)
          obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_head r rs J K₀ a
            (fun i hi => hall i fun h => haK (h ▸ hi)) hF
          exact ⟨K, hK, by omega, _, mem_headPart.mp haE, hF'⟩
        · -- `(7 / 4)(7 / 4) > 16 / 7`: the rest is at most `7 / 4` of its share.
          have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
            rw [hJh] at hle
            by_contra hcon
            have hm := Nat.mul_lt_mul'' (show 7 * 2 ^ (Nat.clog 2 r - 1) < 4 * r by omega)
              (show 7 * 2 ^ (tailPart J).card < 4 * rs.prod by omega)
            nlinarith [Nat.mul_pos (Nat.two_pow_pos (Nat.clog 2 r - 1)) hTpos]
          obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
            (by norm_num) (by norm_num; omega) t hfree
          obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ t hK₀ hF
          exact ⟨K, hK, by omega, _, mem_tailPart.mp htE, hF'⟩
      · -- The first radix misses a second bit: it is twice its share, and the rest has less
        -- than `8 / 7` slack.
        have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h2r
        have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
          have : 14 * rs.prod < 16 * 2 ^ (tailPart J).card := by
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right h2r hP]
          omega
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
          (by norm_num) (by norm_num; omega) t hfree
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ t hK₀ hF
        exact ⟨K, hK, by omega, _, mem_tailPart.mp htE, hF'⟩
    · obtain ⟨a₀, a₁, h01, ha⟩ := Finset.card_eq_two.mp h2
      have hJh : (headPart J).card = Nat.clog 2 r - 2 := by
        by_contra hne
        have h4r := head_gt_of_missing (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h4r
        have := Nat.mul_lt_mul_of_lt_of_le h4r htail1 hP
        nlinarith
      have hc2 : 2 ≤ Nat.clog 2 r := by omega
      have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have h2c : 2 ^ Nat.clog 2 r = 4 * 2 ^ (Nat.clog 2 r - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      have hb : 7 * r < 4 * 2 ^ Nat.clog 2 r := by
        rw [h2c, ← hJh]
        refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (tailPart J).card) ?_
        nlinarith [Nat.mul_le_mul_left r htail1]
      have hall : ∀ i, i ≠ a₀ → i ≠ a₁ → i ∈ headPart J := fun i h0' h1' =>
        mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i
          (by rw [ha]; simp [h0', h1'])
      obtain ⟨K₀, hK₀c, hK₀a, e, he, hF⟩ := testBit_two_missing_forcing a₀ a₁ h01 hr hb hd₀
        fun i h0' h1' => hghead i (hall i h0' h1')
      obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_head r rs J K₀ e
        (fun i hi => hall i (hK₀a i hi).1 (hK₀a i hi).2) hF
      refine ⟨K, hK, by omega, _, mem_headPart.mp ?_, hF'⟩
      rw [ha]; rcases he with rfl | rfl <;> simp

/-- **Three free bits with slack two (`343 > 256`).** If the guess space is at most `4 · 2 ^ |J|`,
some guess sets every bit of `J`, and `E` holds three free bits, then at most two bits of `J` force a
bit of `E` to `0`. All three in one radix would make it more than four times its share. Two in the
first radix: it is below `(4 / 7) 2 ^ c` (`testBit_two_missing_forcing`), or the rest is at most
`7 / 4` of its share. One in the first radix: it is at most `7 / 4` of its share, or the rest is
below `16 / 7` of its share (`digitBits_two_forcing`). Three separate radices each above `7 / 4`
would need `(7 / 4) ^ 3 = 343 / 64 > 4`. -/
lemma digitBits_three_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 3) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : rs.prod ≤ 4 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 2 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    -- View `J`, `E` and the answer as sets of positions in `clog 2 r + digitWidth rs`.
    change (r :: rs).prod ≤ 4 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 3 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 2 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, htail1, -⟩ :=
      digitBits_cons_facts r rs J g₀ hg₀
    have hEsplit : Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E =
        (headPart E).card + (tailPart E).card := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    have hTpos := Nat.two_pow_pos (tailPart J).card
    have hHpos := Nat.two_pow_pos (headPart J).card
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 ∨
        (headPart E).card = 3 by omega) with h0 | h1 | h2 | h3
    · have hle' : rs.prod ≤ 4 * 2 ^ (tailPart J).card := by
        refine Nat.le_of_mul_le_mul_left (c := 2 ^ (headPart J).card) ?_ hHpos
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ e hK₀ hF
      exact ⟨K, hK, by omega, _, mem_tailPart.mp he, hF'⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have haE : a ∈ headPart E := ha ▸ Finset.mem_singleton_self a
      have hEt : (tailPart E).card = 2 := by omega
      by_cases hJh : (headPart J).card = Nat.clog 2 r - 1
      · have hall : ∀ i, i ≠ a → i ∈ headPart J := fun i hi =>
          mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i (by rw [ha]; simpa using hi)
        by_cases hR1 : r * 4 ≤ 7 * 2 ^ (Nat.clog 2 r - 1)
        · obtain ⟨K₀, haK, hK₀c, hF⟩ := testBit_single_forcing (t := 3) a (by norm_num)
            (by norm_num; omega) hd₀ fun i hi => hghead i (hall i hi)
          obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_head r rs J K₀ a
            (fun i hi => hall i fun h => haK (h ▸ hi)) hF
          exact ⟨K, hK, by omega, _, mem_headPart.mp haE, hF'⟩
        · have h7 : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
            rw [hJh] at hle
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (Nat.clog 2 r - 1)) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right
              (show 7 * 2 ^ (Nat.clog 2 r - 1) < 4 * r by omega) hP]
          obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ := digitBits_two_forcing rs (tailPart J) _ hgtail
            (tailPart E) hEt (tailPart_free hEJ) h7
          obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ e hK₀ hF
          exact ⟨K, hK, by omega, _, mem_tailPart.mp he, hF'⟩
      · have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h2r
        have h7 : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
          have : 2 * rs.prod < 4 * 2 ^ (tailPart J).card := by
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right h2r hP]
          omega
        obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ := digitBits_two_forcing rs (tailPart J) _ hgtail
          (tailPart E) hEt (tailPart_free hEJ) h7
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ e hK₀ hF
        exact ⟨K, hK, by omega, _, mem_tailPart.mp he, hF'⟩
    · obtain ⟨a₀, a₁, h01, ha⟩ := Finset.card_eq_two.mp h2
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (tailPart E).card = 1 by omega)
      have htE : t ∈ tailPart E := ht ▸ Finset.mem_singleton_self t
      have hJh : (headPart J).card = Nat.clog 2 r - 2 := by
        by_contra hne
        have h4r := head_gt_of_missing (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h4r
        have := Nat.mul_lt_mul_of_lt_of_le h4r htail1 hP
        nlinarith
      have hc2 : 2 ≤ Nat.clog 2 r := by omega
      have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have h2c : 2 ^ Nat.clog 2 r = 4 * 2 ^ (Nat.clog 2 r - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      have hall : ∀ i, i ≠ a₀ → i ≠ a₁ → i ∈ headPart J := fun i h0' h1' =>
        mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i
          (by rw [ha]; simp [h0', h1'])
      by_cases hb : 7 * r < 4 * 2 ^ Nat.clog 2 r
      · obtain ⟨K₀, hK₀c, hK₀a, e, he, hF⟩ := testBit_two_missing_forcing a₀ a₁ h01 hr hb hd₀
          fun i h0' h1' => hghead i (hall i h0' h1')
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_head r rs J K₀ e
          (fun i hi => hall i (hK₀a i hi).1 (hK₀a i hi).2) hF
        refine ⟨K, hK, by omega, _, mem_headPart.mp ?_, hF'⟩
        rw [ha]; rcases he with rfl | rfl <;> simp
      · -- The first radix is at least `16 / 7` of its share: the rest is at most `7 / 4`.
        have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
          rw [hJh] at hle
          refine Nat.le_of_mul_le_mul_left (c := 4 * 2 ^ (Nat.clog 2 r - 2)) ?_ (by positivity)
          nlinarith [Nat.mul_le_mul_right rs.prod (show 4 * 2 ^ Nat.clog 2 r ≤ 7 * r by omega)]
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
          (by norm_num) (by norm_num; omega) t (tailPart_free hEJ t htE)
        obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ t hK₀ hF
        exact ⟨K, hK, by omega, _, mem_tailPart.mp htE, hF'⟩
    · exfalso
      have h4r := head_gt_of_missing (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
      norm_num at h4r
      have := Nat.mul_lt_mul_of_lt_of_le h4r htail1 hP
      nlinarith

@[ext]
structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

namespace WireClass

abbrev const : WireClass := ⟨false, false⟩
abbrev obs : WireClass := ⟨true, false⟩
abbrev guess : WireClass := ⟨false, true⟩
abbrev mix : WireClass := ⟨true, true⟩

def join (a b : WireClass) : WireClass :=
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

def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass :=
  WireClass.ofSupport (c.program.wireSupport v)

lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport, i.isLt]

lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport]

def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => wireClass c (c.outputs i) = k)

lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := by
  simp [gatesOf]

lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := by
  simp [outputsOf]

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ outputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))

structure InvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

namespace InvCircuit

abbrev env (I : InvCircuit) (w : u64) : Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

abbrev tr (I : InvCircuit) (w : u64) (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

abbrev digit (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

lemma tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

lemma tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_obs_bit]

lemma tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_natAdd]

lemma tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact I.tr_output w k

lemma digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := by
  rw [← I.tr_guess w j, ← h]; exact I.tr_output w k

/-- A copied guess digit that equals seed bit `m` is copied to output `m` itself: its output bit
`k` satisfies `w[k] = w[m]` for every seed, so `k = m`. -/
lemma output_of_digit_eq (I : InvCircuit) {j : Fin (digitWidth I.rs)}
    (hj : j ∈ guessInIndices I.c) {m : Fin 64} (hm : ∀ w, I.digit w j = w.getLsbD m.val) :
    I.c.outputs m = .input (Fin.natAdd 64 j) := by
  obtain ⟨k, -, hko⟩ := (Finset.mem_filter.mp hj).2
  have hkm : k = m := by
    by_contra hne
    exact highBit_ne_boolBin_bits hne hne false fun w => by
      rw [← I.digit_of_output hko w, hm w, boolBin_false, Bool.and_self]
  rwa [← hkm]

end InvCircuit

lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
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

lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (hc : wireClass c v = .const)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  have hemp : c.program.wireSupport v = ∅ :=
    (WireClass.ofSupport_eq_const_iff _).mp hc
  exact absurd (hemp ▸ hi) (Finset.notMem_empty i)

lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; simp at hmem
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma card_wireClass_partition {α : Type*} [Fintype α] (f : α → WireClass) :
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

lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := by
  simpa [gatesOf, Fintype.card_fin] using card_wireClass_partition (fun r => wireClass c (.gate r))

lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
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

lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := by
  have hle := card_le_of_outputs_are_gates c hinj (outputsOf c .mix) (gatesOf c .mix \ R)
    fun k hk => let ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
      ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun hrR => hRout r hrR k hkr⟩, hkr⟩
  rw [Finset.card_sdiff_of_subset hR] at hle
  have := Finset.card_le_card hR; omega

/-- If the observation outputs are exactly the low `n` bits, every output that depends on the guess
sits at a position `≥ n`. -/
lemma le_of_hasGuess {D n : ℕ} (c : Gf2Circuit (64 + D) 64) (hobs : outputsOf c .obs = lowBits n)
    (k : Fin 64) (hk : (wireClass c (c.outputs k)).hasGuess = true) : n ≤ k.val :=
  not_lt.mp fun hlt => by
    have := mem_outputsOf.mp (hobs ▸ mem_lowBits.mpr hlt)
    rw [this] at hk; cases hk

/-- When there are no more mix gates than mix outputs, every mix gate is an output: an unused one
would leave the mix outputs on even fewer gates. -/
lemma exists_output_of_mix_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hle : (gatesOf c .mix).card ≤ (outputsOf c .mix).card)
    {r : Fin c.size} (hr : r ∈ gatesOf c .mix) : ∃ x, c.outputs x = .gate r := by
  by_contra hno
  push Not at hno
  have h1 := S_mix_card_add_unused_le c hinj {r} (Finset.singleton_subset_iff.mpr hr)
    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno
  rw [Finset.card_singleton] at h1
  omega

/-- The guess digits copied to outputs are counted by the guess outputs that are not gates: each
such output is a distinct guess input wire. -/
lemma card_guessInIndices_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (guessInIndices c).card = ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
  have himg : (guessInIndices c).image φ =
      ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).image c.outputs := by
    ext x
    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, ⟨hk, fun q hq => by rw [hkj] at hq; cases hq⟩, hkj⟩
    · rintro ⟨k, ⟨hk, hkg⟩, rfl⟩
      have hmem := mem_outputsOf.mp hk
      rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [hi, wireClass_castAdd] at hmem; simp at hmem
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd hr (hkg r)
  rw [← Finset.card_image_of_injective _ hφ, himg, Finset.card_image_of_injective _ hinj]

/-- Without guess gates, every guess output copies its own guess digit. -/
lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  rw [card_guessInIndices_eq c hinj, Finset.filter_true_of_mem]
  intro k hk q hq
  have := mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)
  rw [Finset.card_eq_zero.mp hG] at this
  exact Finset.notMem_empty q this

/-- With at most one digit outside `J`, any two digits outside `J` agree. -/
lemma eq_of_notMem_of_card_le {n : ℕ} {J : Finset (Fin n)} (hn : n ≤ J.card + 1) {x y : Fin n}
    (hx : x ∉ J) (hy : y ∉ J) : x = y :=
  Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy)

/-- With at most two digits outside `J`, two distinct ones `x, y` are all of them. -/
lemma mem_or_eq_of_card_le {n : ℕ} {J : Finset (Fin n)} (hn : n ≤ J.card + 2) {x y : Fin n}
    (hx : x ∉ J) (hy : y ∉ J) (hxy : x ≠ y) (j : Fin n) : j ∈ J ∨ j = x ∨ j = y := by
  by_cases hj : j ∈ J
  · exact Or.inl hj
  have hsub : ({x, y} : Finset (Fin n)) ⊆ Jᶜ := by simp [Finset.insert_subset_iff, hx, hy]
  have heq : ({x, y} : Finset (Fin n)) = Jᶜ := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair hxy, Finset.card_compl, Fintype.card_fin]; omega)
  have hjmem : j ∈ ({x, y} : Finset (Fin n)) := heq ▸ Finset.mem_compl.mpr hj
  simpa using Or.inr hjmem

lemma InvCircuit.guess_eval_surjective (I : InvCircuit) :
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

lemma InvCircuit.outputs_injective (I : InvCircuit) : Function.Injective I.c.outputs := by
  intro k₁ k₂ heq
  have h1 := I.tr_output (BitVec.twoPow 64 k₁.val) k₁
  have h2 := I.tr_output (BitVec.twoPow 64 k₁.val) k₂
  rw [heq, h2] at h1
  by_cases hk : k₂ = k₁
  · exact hk.symm
  · rw [twoPow_getLsbD k₁ k₂, twoPow_getLsbD k₁ k₁] at h1
    simp [hk] at h1

lemma InvCircuit.outputsOf_const_empty (I : InvCircuit) : outputsOf I.c .const = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun k _ hconst => by
    have htr := trace_const_of_empty_support I.c (I.c.outputs k) hconst
      (I.env 0#64) (I.env (BitVec.allOnes 64))
    have e0 := I.tr_output 0#64 k
    have e1 := I.tr_output (BitVec.allOnes 64) k
    dsimp only [InvCircuit.tr] at e0 e1
    rw [htr, e1, BitVec.getLsbD_allOnes, decide_eq_true k.isLt, BitVec.getLsbD_zero] at e0
    exact Bool.noConfusion e0

lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := by
  have hcard := Fintype.card_le_of_surjective _ I.guess_eval_surjective
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)

/-- The seed whose set bits are exactly `S`. -/
def pinSeed (S : Finset (Fin 64)) : u64 := BitVec.ofFnLE fun i => decide (i ∈ S)

lemma pinSeed_getLsbD (S : Finset (Fin 64)) (p : Fin 64) :
    (pinSeed S).getLsbD p.val = decide (p ∈ S) := by
  simp [pinSeed]

lemma pinSeed_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∈ S) :
    (pinSeed S).getLsbD p.val = true := by
  rw [pinSeed_getLsbD, decide_eq_true h]

lemma pinSeed_not_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∉ S) :
    (pinSeed S).getLsbD p.val = false := by
  rw [pinSeed_getLsbD, decide_eq_false h]

/-- If pinning the bits of `S` to `1` forces `d = 0`, a gate `w[c] = f ∘ d` is an XOR in which `f`
copies `w[c]` on every such seed: an AND would vanish on the seed whose set bits are `c` and `S`. -/
lemma forcedDigit_copy {S : Finset (Fin 64)} {c : Fin 64} (isX : Bool) {f d : u64 → Bool}
    (hd : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false)
    (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (d w)) :
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → w.getLsbD c.val = f w := by
  cases isX
  · have hw := heq (pinSeed (insert c S))
    rw [boolBin_false, hd _ fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), Bool.and_false,
      pinSeed_mem (Finset.mem_insert_self c S)] at hw
    exact Bool.noConfusion hw
  · intro w hw
    rw [heq w, boolBin_true, hd w hw, Bool.xor_false]

lemma InvCircuit.exists_guess_allTrue (I : InvCircuit) :
    ∃ g : Fin I.rs.prod, ∀ j ∈ guessInIndices I.c, digitBits I.rs g j = true := by
  obtain ⟨g, hg⟩ := I.guess_eval_surjective (fun _ => true)
  refine ⟨g, fun j hj => ?_⟩
  obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
  simpa [hmo, Program.trace_input, inputWires_natAdd] using congrFun hg ⟨m, hmS⟩

/-- Every digit in `J` is copied to a guess output bit, so pinning digits of `J` is pinning those
seed bits. -/
lemma InvCircuit.seedPins_of_forces (I : InvCircuit) {K : Finset (Fin (digitWidth I.rs))}
    (hK : K ⊆ guessInIndices I.c) {e : Fin (digitWidth I.rs)} (hF : Forces I.rs K e) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ K.card ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  classical
  have hout : ∀ u ∈ K, ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 u) :=
    fun u hu => (Finset.mem_filter.mp (hK hu)).2
  choose! f hfS hfo using hout
  refine ⟨K.image f, fun p hp => ?_, Finset.card_image_le, fun w hw => hF (I.guess w) fun u hu => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hfS u hu
  · rw [← InvCircuit.digit, I.digit_of_output (hfo u hu) w]
    exact hw _ (Finset.mem_image_of_mem f hu)

/-- `digitBits_pair_forcing` for a circuit: with one bit of slack, one pinned guess output forces
one of two free digits to `0`. -/
lemma InvCircuit.pair_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (hne : e₀ ≠ e₁) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧ ∃ e, (e = e₀ ∨ e = e₁) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨g, hg⟩ := I.exists_guess_allTrue
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_pair_forcing I.rs _ g hg {e₀, e₁}
    (Finset.card_pair hne) (by simp [h₀, h₁]) hle
  obtain ⟨S, hS, hSc, hFS⟩ := I.seedPins_of_forces hK hF
  exact ⟨S, hS, hSc.trans hKc, e, by simpa using he, hFS⟩

/-- `digitBits_three_forcing` for a circuit: with two bits of slack, two pinned guess outputs force
one of three free digits to `0`. -/
lemma InvCircuit.three_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ e₂ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (h₂ : e₂ ∉ guessInIndices I.c)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 2 ∧ ∃ e, (e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨g, hg⟩ := I.exists_guess_allTrue
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_three_forcing I.rs _ g hg {e₀, e₁, e₂}
    (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12])
    (by simp [h₀, h₁, h₂]) hle
  obtain ⟨S, hS, hSc, hFS⟩ := I.seedPins_of_forces hK hF
  exact ⟨S, hS, hSc.trans hKc, e, by simpa using he, hFS⟩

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

structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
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

lemma BinGate.wireClass_eq {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) :
    wireClass c (.gate r) = (wireClass c G.lhs).join (wireClass c G.rhs) := by
  rw [wireClass, wireClass, wireClass, G.supp_eq, WireClass.ofSupport_union]

lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64} {u : Wire (64 + D) c.size}
    (hu : (wireClass c u).hasGuess = false) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    ∃ j : Fin c.size, u = .gate j ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · rw [wireClass_natAdd] at hu; cases hu
  · cases ho : (wireClass c (.gate k)).hasObs
    · exact Or.inr ⟨k, rfl, Finset.mem_union_left _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩
    · exact Or.inr ⟨k, rfl, Finset.mem_union_right _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩

lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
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

lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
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

lemma S_guess_local_clear_forces_guess_zero (I : InvCircuit)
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

lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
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

lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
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

inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) : Wire (64 + D) s → Wire (64 + D) s → Prop
  | gateGate : Gate1MixedShape r₀ (.gate r₀) (.gate r₀)
  | gateObs (i : Fin 64) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.castAdd D i))
  | gateGuess (j : Fin D) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.natAdd 64 j))
  | obsGuess (i : Fin 64) (j : Fin D) :
      Gate1MixedShape r₀ (.input (Fin.castAdd D i)) (.input (Fin.natAdd 64 j))

lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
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

namespace Example_1_0

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  have hofNat : ∀ n < 2 ^ 5, (BitVec.ofNat 64 n).getLsbD k = false := fun n hn => by
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hk5)),
      Bool.and_false]
  unfold seed64
  split_ifs with h
  · rw [hofNat _ (by omega), decide_eq_false (by omega)]
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat _ (by omega),
      decide_eq_true hk, Bool.xor_false, decide_eq_true (by omega)]

lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

lemma seed64_getLsbD_highConst {r p : Fin 64} {b : Bool} (hp : 4 ≤ p.val)
    (h4 : decide (16 ≤ r.val ∧ r.val < 48) = b) (hhi : decide (32 ≤ r.val) = b) :
    (seed64 r).getLsbD p.val = b := by
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with hp4 | hp5
  · rw [hp4, seed64_getLsbD_four, h4]
  · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, hhi]

structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card
  const_le_one : (gatesOf I.c .const).card ≤ 1

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3
  const_empty : gatesOf I.c .const = ∅

structure XorXorAny (I : InvCircuit) : Prop where
  obs_triple_xor : ∃ (k l i j : Fin 64), 4 ≤ k.val ∧
    ∀ w : u64, w.getLsbD k.val =
      ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))

/-- At `k = 0` the 2-adic mask lemma says the low 5 bits of the decoration seed are the
world bits flipped by the low bits of `16 * chunkX + 16 * chunkZ`. -/
lemma decorationObs_getLsbD_low (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j =
      (w.getLsbD j ^^ (16 * chunkX + 16 * chunkZ).getLsbD j) := by
  have h := decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true, Bool.true_and] at hb
  rw [decorationObs, ← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma decorationObs_low4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := by
  have h16 : (16 * 1 + 16 * 0 : u64).getLsbD j = false :=
    (by decide : ∀ k : Fin 4, (16 * 1 + 16 * 0 : u64).getLsbD k.val = false) ⟨j, hj⟩
  rw [decorationObs_getLsbD_low 1 0 w j (by omega), h16, Bool.xor_false]

/-- Observation facts that both parity examples read off their certificate tables. Seed bits at
positions `≥ t` lie above the low bits that `obs` copies, and fixing a few of them still leaves the
observation bits free: bit `i` can be `1` while up to `nZero + 2` high bits are `0`, it can be `0`
while up to `nOne + 2` high bits are `1`, and two distinct observation bits can differ while up to
`nXor + 2` high bits are `0`. Writing the bounds as `_ + 2` lets the lemmas below, which never fix
more than two high bits, apply to both tables without side conditions. -/
structure HighBitObsProps (obs : u64 → u64) (t nZero nOne nXor : ℕ) : Prop where
  highBits_zero_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ nZero + 2 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  highBits_one_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ nOne + 2 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  highBits_zero_obs_xor : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ nXor + 2 →
    (∀ p ∈ S, t ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val

namespace HighBitObsProps

variable {obs : u64 → u64} {t nZero nOne nXor : ℕ}

lemma highBit_zero_obs_true (hobs : HighBitObsProps obs t nZero nOne nXor)
    {x : Fin 64} (hx : t ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {x} i
    (by rw [Finset.card_singleton]; omega) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

/-- Two high seed bits can both be set to `b` while observation bit `i` is `!b`. -/
lemma highPair_flip (hobs : HighBitObsProps obs t nZero nOne nXor)
    (b : Bool) {a m : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD a.val = b ∧ w.getLsbD m.val = b ∧ (obs w).getLsbD i.val = !b := by
  have hmem : ∀ p ∈ ({a, m} : Finset (Fin 64)), t ≤ p.val := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ha
    · rw [Finset.mem_singleton.mp hp]; exact hm
  cases b
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩

/-- `obs_i ∧ Y` cannot copy a high seed bit: set that bit to `1` while `obs_i = 0`. -/
lemma obs_and_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i x : Fin 64) (hx : t ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBits_one_obs_false {x} i (by simp) (by simpa using hx)
  have hspec := h w
  rw [hi, hhigh x (Finset.mem_singleton_self x), Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

/-- A gate `obs_i ∘ Y` cannot copy the high seed bit `a` when `Y` vanishes once a few other high
bits `S` are cleared. For AND this is `obs_and_ne_highBit`; for XOR, clear `a` and `S` together
while `obs_i = 1`, so the gate outputs `1` but bit `a` is `0`. -/
lemma obs_bin_zeroOnLow_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a i : Fin 64} (ha : t ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (S : Finset (Fin 64)) (hScard : S.card ≤ nZero + 1) (hShigh : ∀ p ∈ S, t ≤ p.val)
    (hY : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit i a ha Y fun w => by rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true (insert a S) i
      ((Finset.card_insert_le a S).trans (by omega))
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha
        · exact hShigh p hp)
    have h := hval w
    rw [hY w (fun p hp => hlow p (Finset.mem_insert_of_mem hp)),
      hlow a (Finset.mem_insert_self a S), hi, boolBin_true] at h
    exact Bool.noConfusion h

lemma obs_bin_seedBit_impossible (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a m i : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False :=
  hobs.obs_bin_zeroOnLow_ne_highBit ha isXor (fun w => w.getLsbD m.val) {m}
    (by rw [Finset.card_singleton]; omega) (by simpa using hm)
    (fun w hw => hw m (Finset.mem_singleton_self m)) hval

/-- `obs_i ⊕ obs_j` cannot copy a high seed bit `k`: if `i = j` the XOR is constantly `0`;
otherwise clear `k` while the two observation bits differ. -/
lemma obs_xor_obs_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i j k : Fin 64) (hk : t ≤ k.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) = w.getLsbD k.val := by
  intro h
  by_cases hij : i = j
  · subst hij
    have htp := h (BitVec.twoPow 64 k.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {k} i j
      (by rw [Finset.card_singleton]; omega) (by simpa using hk) hij
    have hw := h w
    rw [hhigh k (Finset.mem_singleton_self k)] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

/-- `obs_{i₀} ⊕ obs_{i₁}` cannot equal `w_a ⊕ w_b` for distinct high bits: if `i₀ = i₁` the left
side is `0` while the seed `2^a` makes the right side `1`; otherwise clear `a` and `b` while the
two observation bits differ. -/
lemma obs_xor_obs_ne_xor_highSeedBits (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i₀ i₁ a b : Fin 64) (ha : t ≤ a.val) (hb : t ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  intro h
  by_cases hi : i₀ = i₁
  · subst hi
    have htp := h (BitVec.twoPow 64 a.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true, decide_eq_false hab.symm,
      Bool.xor_false] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {a, b} i₀ i₁
      (Finset.card_le_two.trans (by omega))
      (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact ha
                      · rw [Finset.mem_singleton.mp hp]; exact hb) hi
    have hw := h w
    rw [hhigh a (Finset.mem_insert_self a {b}),
      hhigh b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Bool.xor_false] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

end HighBitObsProps

structure OddParityObsProps (obs : u64 → u64) : Prop extends HighBitObsProps obs 4 1 0 0 where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  bit4_one_hiBit_zero_obs_false : ∀ (h i : Fin 64), 5 ≤ h.val → ∃ w : u64,
    w.getLsbD 4 = true ∧ w.getLsbD h.val = false ∧ (obs w).getLsbD i.val = false
  hiBits_zero_obs_and : ∀ (a m i j : Fin 64), 5 ≤ a.val → 5 ≤ m.val → ∃ w : u64,
    w.getLsbD a.val = false ∧ w.getLsbD m.val = false ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false
  tripleXor_ne_highBit : ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val))

lemma OddParityObsProps.hiBit_zero_obs_false {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (k i : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, w.getLsbD k.val = false ∧ (obs w).getLsbD i.val = false :=
  let ⟨w, _, hk0, hi0⟩ := hobs.bit4_one_hiBit_zero_obs_false k i hk; ⟨w, hk0, hi0⟩

structure OddParityInv extends InvCircuit where
  hobs : OddParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

def obsTable : Vector u64 64 := #v[
  0xa2ca487ccbc22d70#64, 0x1a7acb25988f2031#64, 0xb9029ab86e03caf2#64, 0x3244ef938e0877d3#64,
  0xc5cab0f7b09e01d4#64, 0x052afa155a9af4f5#64, 0x79d66ac581442e36#64, 0xa110cf8a48606d57#64,
  0xbf748c1d9d462418#64, 0xca0a42aec704fc59#64, 0x8994ffb9af7b0eba#64, 0x00bcd488fa6b57fb#64,
  0x25fc2626027a909c#64, 0xa36390267e3beb9d#64, 0x975a92b0e69352de#64, 0x0bea66823d9c3b3f#64,
  0x96e84b78196c64c0#64, 0xb5bec11394ff9481#64, 0x289ceb2a341c32e2#64, 0xd076f252aa2f85c3#64,
  0xae2311d03951de44#64, 0x3b49a917c14c5ba5#64, 0xe90c493ea4a9fd66#64, 0x70878e87e04318e7#64,
  0x4d3fd27ec46dce28#64, 0x74b024dabf7eabc9#64, 0xb73500673334a50a#64, 0xb95b8146f0cc65ab#64,
  0x00eab765dd80382c#64, 0x301cebeedf8227ed#64, 0xf508a539c55f294e#64, 0x6ea258fc642f320f#64,
  0x86924210c0dd642f#64, 0x8c9284be7f0acd2e#64, 0x49a55a7fb6eba0cd#64, 0x2ba9aa3029145aac#64,
  0xe323dfc57a9ea0ab#64, 0x5f818c9dee3751aa#64, 0x3f713cb54cdcf6e9#64, 0xa010fd05b1a56d68#64,
  0xf38cd2dff28514a7#64, 0x6ed932c772c2fb06#64, 0xfcadfce9182ca485#64, 0xba0e2323dcc303c4#64,
  0xd72eb50f1fa38863#64, 0xff6086f6d2e905a2#64, 0x898bdf8de690c421#64, 0x305835ca6d2c28e0#64,
  0x01dbff45dcd1f9bf#64, 0x5b44a05d31e2b7de#64, 0xf5123e072805fc9d#64, 0x2c655e2e3c28349c#64,
  0xa6e1461095b0d45b#64, 0xbe4484f5c0fc6e1a#64, 0xf6b6dd4c13fd1a39#64, 0xcde1cefdae4a8578#64,
  0x1e1a8dafb8977ef7#64, 0x2eb000002d374416#64, 0x35e9d0ad6b5bdab5#64, 0x23103565f5a92714#64,
  0x42446519561e32b3#64, 0x6ca8df1657505cd2#64, 0xd13e3270def7b5f1#64, 0xff8ff0aedf20a330#64
]

def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  decide +kernel

/-- A 64-entry table of `f ∘ seed64` is checked by `decide` in four batches of 16 seeds;
this glues the four batch facts back into one statement about every seed. -/
lemma seed64_table_eq (f : u64 → u64) (tbl : Vector u64 64)
    (h₀ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 0 (by decide) r)) = tbl[obsBatchIdx 0 (by decide) r])
    (h₁ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 16 (by decide) r)) = tbl[obsBatchIdx 16 (by decide) r])
    (h₂ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 32 (by decide) r)) = tbl[obsBatchIdx 32 (by decide) r])
    (h₃ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 48 (by decide) r)) = tbl[obsBatchIdx 48 (by decide) r]) :
    ∀ r : Fin 64, f (seed64 r) = tbl[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = obsBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx])
    rw [hr]
    exact h₀ ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = obsBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [obsBatchIdx]; omega)
      rw [hr]
      exact h₁ ⟨r.val - 16, by omega⟩
    · by_cases h48 : r.val < 48
      · have hr : r = obsBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact h₂ ⟨r.val - 32, by omega⟩
      · have hr : r = obsBatchIdx 48 (by decide) ⟨r.val - 48, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact h₃ ⟨r.val - 48, by omega⟩

lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] :=
  seed64_table_eq _ _ obsTable_eq_00_16 obsTable_eq_16_32 obsTable_eq_32_48 obsTable_eq_48_64

def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then (if p ⟨k, h⟩ tbl[k] then f tbl[k] else 0#64) else 0#64

lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i : Fin 64) {k : ℕ} (hk : (orMaskAux tbl p f k).getLsbD i.val = true) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
  induction k with
  | zero => simp [orMaskAux] at hk
  | succ k ih =>
    simp only [orMaskAux, BitVec.getLsbD_or, Bool.or_eq_true] at hk
    rcases hk with hprev | hcur
    · exact ih hprev
    · split_ifs at hcur with hlt hp
      · exact ⟨⟨k, hlt⟩, hp, hcur⟩
      · simp at hcur
      · simp at hcur

lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true :=
  exists_of_orMask_getLsbD tbl p f i (by rw [h, BitVec.getLsbD_allOnes]; simp [i.isLt])

def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def obsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 16)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (16 ≤ r.val ∧ r.val < 32)) (fun x => ~~~x) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 16))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64))

/-- Early-exit OR of per-row bit masks: it succeeds as soon as the accumulated mask is all ones.
Every certificate check below is an instance, with a row mask whose set bits mark output bits
for which that row's seed is a counterexample. -/
def orMaskRows {α : Type} (f : α → u64) (rows : List α) (acc : u64) : Bool :=
  if acc == BitVec.allOnes 64 then true
  else match rows with
  | [] => false
  | x :: rest => orMaskRows f rest (acc ||| f x)

/-- If the early-exit OR succeeds, each bit `j` is set in the starting mask or in some row's mask,
so some row witnesses the property that the row mask encodes at bit `j`. -/
lemma orMaskRows_sound {α : Type} (f : α → u64) (rows : List α) (acc : u64)
    (h : orMaskRows f rows acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨ ∃ x ∈ rows, (f x).getLsbD j.val = true := by
  induction rows generalizing acc with
  | nil =>
    unfold orMaskRows at h
    split_ifs at h with hall
    left
    rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
  | cons x rest ih =>
    unfold orMaskRows at h
    split_ifs at h with hall
    · left
      rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
    · rcases ih _ h with hacc | ⟨y, hy, hyj⟩
      · rw [BitVec.getLsbD_or, Bool.or_eq_true] at hacc
        rcases hacc with hprev | hcur
        · exact Or.inl hprev
        · exact Or.inr ⟨x, List.mem_cons_self .., hcur⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyj⟩

/-- Row `(b, x)` flips `x` exactly when `b ≠ x_l ⊕ x_i`, so a set bit `j` marks
`b ≠ x_l ⊕ x_i ⊕ x_j`. -/
def orMaskTripleAux (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun p => if p.1 ^^ p.2.getLsbD l.val ^^ p.2.getLsbD i.val then ~~~p.2 else p.2)
    rows acc

lemma orMaskTripleAux_sound (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64)
    (h : orMaskTripleAux rows l i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨
      ∃ p ∈ rows, p.1 ≠ (p.2.getLsbD l.val ^^ (p.2.getLsbD i.val ^^ p.2.getLsbD j.val)) := by
  rcases orMaskRows_sound _ rows acc h j with hacc | ⟨⟨b, x⟩, hp, hcur⟩
  · exact Or.inl hacc
  · refine Or.inr ⟨(b, x), hp, ?_⟩
    have hbit : ∀ (fb xl xi xj : Bool),
        (if (fb ^^ xl ^^ xi) then !xj else xj) = true →
        fb ≠ (xl ^^ (xi ^^ xj)) := by decide
    have hcur' : (if (b ^^ x.getLsbD l.val ^^ x.getLsbD i.val) then
        !(x.getLsbD j.val) else x.getLsbD j.val) = true := by
      dsimp only at hcur
      split_ifs at hcur ⊢
      · simpa [BitVec.getLsbD_not, j.isLt] using hcur
      · exact hcur
    exact hbit _ _ _ _ hcur'

def checkTripleXor (tbl : Vector u64 64) : Bool :=
  let rows4 := (List.finRange 64).map fun r => (decide (16 ≤ r.val ∧ r.val < 48), tbl[r])
  let rowsHi := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun i =>
      if i.val < l.val then true
      else orMaskTripleAux rows4 l i 0#64 && orMaskTripleAux rowsHi l i 0#64

lemma checkTripleXor_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkTripleXor tbl = true) :
    ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
  have hsymm : ∀ (k l i j : Fin 64), 4 ≤ k.val → l.val ≤ i.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
    intro k l i j hk hli
    simp only [checkTripleXor, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hli' := hchk l i
    simp only [show ¬ i.val < l.val by omega, ↓reduceIte, Bool.and_eq_true] at hli'
    rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.1 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [hk4, seed64_getLsbD_four, heq r]
        exact hne
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.2 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [seed64_getLsbD_hi r k.val hk5 k.isLt, heq r]
        exact hne
  intro k l i j hk
  rcases le_total l.val i.val with hli | hil
  · exact hsymm k l i j hk hli
  · obtain ⟨w, hw⟩ := hsymm k i l j hk hil
    refine ⟨w, fun h => hw ?_⟩
    rw [h]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ _

lemma obsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (hlow : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : obsTableCheck tbl = true) (htriple : checkTripleXor tbl = true) :
    OddParityObsProps obs := by
  have hnot : ∀ {v : u64} {i : Fin 64}, (~~~v).getLsbD i.val = true → v.getLsbD i.val = false := by
    intro v i hf
    simpa [BitVec.getLsbD_not, i.isLt] using hf
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  obtain ⟨⟨⟨hB0, hB1⟩, hB0hi⟩, hpair⟩ := hcov
  have hConstFlip : ∀ (b : Bool) (i : Fin 64), ∃ w : u64,
      (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = b) ∧ (obs w).getLsbD i.val = !b := by
    intro b i
    cases b
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0 i
      have hr : r.val < 16 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_false (by omega)) (decide_eq_false (by omega))
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB1 i
      have hr : 32 ≤ r.val ∧ r.val < 48 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hnot hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  refine ⟨⟨
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip false i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip true i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i j _ hS hij => ?_⟩, hlow,
    fun h i hh => ?_, fun a m i j ha hm => ?_, fun l i x hx => ?_,
    checkTripleXor_sound heq htriple⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD j.val) (hpair i).2
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 16 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp => ?_, ?_⟩
    · exact seed64_getLsbD_highConst (hS p hp)
        (decide_eq_false (by omega)) (decide_eq_false (by omega))
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb
      rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb
      rw [hnot hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_four, decide_eq_true (by omega)]
    · rw [seed64_getLsbD_hi r h.val hh h.isLt, decide_eq_false (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_hi r a.val ha a.isLt, decide_eq_false (by omega)]
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · rcases (show x.val = 4 ∨ 5 ≤ x.val by omega) with hx4 | hx5
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.2 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [hx4, seed64_getLsbD_four, heq r]
      exact hxor_ne _ _ hp
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.1 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [seed64_getLsbD_hi r x.val hx5 x.isLt, heq r]
      exact hxor_ne _ _ hp

lemma decorationSeed_empirical_props : OddParityObsProps (decorationObs 1 0) :=
  obsTableCheck_sound decorationObs_low4 obsTable_eq
    (show obsTableCheck obsTable = true by decide +kernel)
    (show checkTripleXor obsTable = true by decide +kernel)

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hk, hi⟩ := hobs.hiBit_zero_obs_false k i hk5
  have hw := h w
  rw [hi, Bool.not_false, hk] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨w, hw4, hwh, hb⟩ := hobs.bit4_one_hiBit_zero_obs_false h i hh
    have hbit := H w
    rw [hb, hw4, hwh] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hw1, hw2⟩ := hobs.hiBits_zero_obs_and a m i j ha5 hm5
      have hbit := H w
      rw [hw1, hw2, hwa, hwm] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hLoHi : ∀ (lo hi : Fin 64), lo.val < 4 → 4 ≤ hi.val →
      (∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := by
    intro lo hi hlo hhi h'
    by_cases hio : i = lo
    · subst hio
      have hw := h' (BitVec.twoPow 64 hi.val)
      rw [hobs.low_lt4 _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
        (by simpa using hhi) hio
      have hw := h' w
      rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hobs.low_lt4 _ _ hlo] at hw
      exact hne hw
  by_cases ha4 : 4 ≤ a.val
  · by_cases hm4 : 4 ≤ m.val
    · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
        ((Finset.card_le_two).trans (by decide))
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha4
                        · rw [Finset.mem_singleton.mp hp]; exact hm4)
      have hw := h w
      rw [hi, hlow a (Finset.mem_insert_self a {m}),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at hw
      exact Bool.noConfusion hw
    · exact hLoHi m a (by omega) ha4 fun w => by rw [h w, Bool.xor_comm]
  · exact hLoHi a m (by omega) (by omega) h

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.highBit_ne_and_zero l i x hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma high_obs_output_is_gate (I : OddParityInv) :
    ∀ k ∈ (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf I.c .obs, I.c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  have hmem := mem_outputsOf.mp hkS
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hk4 i
    have hbit := I.tr_output w k
    rw [hi, I.tr_obs, hi', hlow] at hbit
    simp at hbit
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma obsGate_high_output_eq_four_or_tripleXor (I : OddParityInv) {k : Fin 64} {r : Fin I.c.size}
    (hk : 4 ≤ k.val) (hout : I.c.outputs k = .gate r) (hr : r ∈ gatesOf I.c .obs)
    (hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1) :
    (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
    (∃ s ∈ gatesOf I.c .obs, s < r ∧
      ∃ l i j : Fin 64,
        (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
        (∀ w : u64, w.getLsbD k.val =
          ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, w.getLsbD k.val = b := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 k.val)
    rw [BitVec.getLsbD_zero] at h0
    rw [twoPow_getLsbD k k, decide_eq_true rfl] at h1
    rw [← h0] at h1
    exact Bool.noConfusion h1
  have hLeaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ s ∈ gatesOf I.c .const, s < r ∧ ∃ b : Bool, ∀ w : u64, I.tr w u = b) ∨
      (∃ i j : Fin 64, ∀ w : u64,
        I.tr w u = ((I.obs w).getLsbD i.val && (I.obs w).getLsbD j.val)) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))) := by
    rintro u (⟨i, rfl⟩ | ⟨s, rfl, hs⟩)
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    obtain ⟨hsG, hsr⟩ := Finset.mem_filter.mp hs
    by_cases hconst : wireClass I.c (.gate s) = .const
    · exact Or.inr (Or.inl ⟨s, mem_gatesOf.mpr hconst, hsr, I.tr 0#64 (.gate s), fun w =>
        trace_const_of_empty_support I.c _ hconst (I.env w) (I.env 0#64)⟩)
    obtain ⟨G⟩ := binGate_of_nonconst I.c s hconst
    have hng : (wireClass I.c (.gate s)).hasGuess = false := by
      rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
    have hsO : s ∈ gatesOf I.c .obs := by
      rcases Finset.mem_union.mp hsG with h | h
      · exact absurd (mem_gatesOf.mp h) hconst
      · exact h
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng)
    have hinput : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
        (∀ j : Fin I.c.size, w = .gate j → j < s) → (wireClass I.c w).hasGuess = false →
        ∃ i : Fin 64, w = .input (Fin.castAdd _ i) :=
      fun hwlt hw => (wire_cases_guessFree hw).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans (hwlt j hj) hsr⟩
        exact lt_irrefl _ ((Finset.card_le_one.mp hsmall j hjF s hs) ▸ hwlt j hj)
    obtain ⟨i, hi⟩ := hinput G.lhs_lt hl
    obtain ⟨j, hj⟩ := hinput G.rhs_lt hr'
    have hval : ∀ w : u64, I.tr w (.gate s) =
        boolBin G.isXor ((I.obs w).getLsbD i.val) ((I.obs w).getLsbD j.val) := fun w => by
      rw [InvCircuit.tr, G.trace_eq, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
    cases hisXor : G.isXor
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, fun w => by rw [hval w, hisXor, boolBin_false]⟩))
    · have hval' : ∀ w : u64, I.tr w (.gate s) =
          ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val) := fun w => by
        rw [hval w, hisXor, boolBin_true]
      exact Or.inr (Or.inr (Or.inr ⟨s, hsO, hsr, i, j, hval', hval'⟩))
  have hrO := mem_gatesOf.mp hr
  obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  have toCone : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
      (∀ j : Fin I.c.size, w = .gate j → j < r) → (wireClass I.c w).hasGuess = false →
      (∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
        ∃ s, w = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
    fun hwlt hw => (wire_cases_guessFree hw).imp id
      fun ⟨j, hj, hjG⟩ => ⟨j, hj, Finset.mem_filter.mpr ⟨hjG, hwlt j hj⟩⟩
  have hv := toCone G.lhs_lt hl
  have hv' := toCone G.rhs_lt hr'
  have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
    fun w => (I.tr_gate_of_output hout w).symm.trans (G.trace_eq (I.env w))
  have hObsIn : ∀ (l : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∀ w : u64, w.getLsbD k.val = boolBin G.isXor ((I.obs w).getLsbD l.val) (I.tr w u)) →
      (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ l i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, w.getLsbD k.val =
            ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
    intro l u hu hlu
    cases hisXor : G.isXor
    · exact (I.hobs.obs_and_ne_highBit l k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_false]).elim
    rcases hLeaf u hu with ⟨i, hf⟩ | ⟨s, hsC, hsr, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨s, hsO, hsr, i, j, hsVal, hf⟩
    · exact (I.hobs.obs_xor_obs_ne_highBit l i k hk fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · cases b
      · obtain ⟨w, hlow, hl'⟩ := I.hobs.highBit_zero_obs_true hk l
        have hw := hlu w
        rw [hisXor, boolBin_true, hf w, Bool.xor_false, hl', hlow] at hw
        exact Bool.noConfusion hw
      · rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
        · exact Or.inl ⟨hk4, s, hsC, hsr⟩
        · exact (obs_not_ne_hiBit I.hobs l k hk5 fun w => by
            rw [hlu w, hisXor, boolBin_true, hf w, Bool.xor_true]).elim
    · exact (obs_xor_and_ne_highBit I.hobs l i k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · exact Or.inr ⟨s, hsO, hsr, l, i, j, hsVal, fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]⟩
  rcases hv with ⟨l, hl'⟩ | ⟨s, hsEq, hs⟩
  · exact hObsIn l G.rhs hv' fun w => by rw [hval w, hl', I.tr_obs]
  rcases hv' with ⟨l, hl'⟩ | ⟨s', hs'Eq, hs'⟩
  · exact hObsIn l (.gate s) (.inr ⟨s, rfl, hs⟩) fun w => by
      rw [hval w, hsEq, hl', boolBin_comm, I.tr_obs]
  obtain rfl : s = s' := Finset.card_le_one.mp hsmall s hs s' hs'
  cases hisXor : G.isXor
  · rcases hLeaf (.gate s) (.inr ⟨s, rfl, hs⟩) with ⟨i, hf⟩ | ⟨_, _, _, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨_, _, _, i, j, _, hf⟩
    · obtain ⟨w, hlow, hi⟩ := I.hobs.highBit_zero_obs_true hk i
      have hw := hval w
      rw [hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w, hi, hlow] at hw
      exact Bool.noConfusion hw
    · exact (hnotConst b fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_and_ne_highBit i k hk (fun w => (I.obs w).getLsbD j.val) fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_xor_obs_ne_highBit i j k hk fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
  · exact (hnotConst false fun w => by
      rw [hval w, hisXor, hsEq, hs'Eq, boolBin_true, Bool.xor_self]).elim

lemma obs_high_output_pair_implies_xorXorAny (I : OddParityInv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) :
    XorXorAny I.toInvCircuit := by
  have hlt' : ra.val < rb.val := hlt
  have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt I.hsize
  have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < ra)).card ≤ 1 :=
    Finset.card_le_one.mpr fun s hs s' hs' => by
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
  rcases obsGate_high_output_eq_four_or_tripleXor I hka houta hra hsmall with
      ⟨hka4, κ, hκ, hκlt⟩ | ⟨_, _, _, l, i, j, _, hraVal⟩
  · exfalso
    have hκlt' : κ.val < ra.val := hκlt
    have hkb5 : 5 ≤ kb.val := by
      have : ka.val ≠ kb.val := fun h => hkab (Fin.ext h)
      omega
    let b₀ : Bool := I.tr 0#64 (.gate κ)
    have hκval : ∀ w : u64, I.tr w (.gate κ) = b₀ := fun w =>
      trace_const_of_empty_support I.c (.gate κ) (mem_gatesOf.mp hκ) (I.env w) (I.env 0#64)
    have hraval : ∀ w : u64, I.tr w (.gate ra) = w.getLsbD 4 := fun w => by
      rw [I.tr_gate_of_output houta, hka4]
    obtain ⟨G⟩ := binGate_of_nonconst I.c rb (by simp [mem_gatesOf.mp hrb])
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hrb]))
    obtain ⟨isXor, v, v', hvlt, hv'lt, _, htr⟩ := G
    dsimp only at hl hr'
    have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v) (I.tr w v') :=
      fun w => (I.tr_gate_of_output houtb w).symm.trans (htr (I.env w))
    have hinput : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ j : Fin I.c.size, u = .gate j → j < rb) →
        (wireClass I.c u).hasGuess = false →
        (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨ u = .gate κ ∨ u = .gate ra := by
      intro u hult hu
      rcases wire_cases_guessFree hu with h | ⟨j, rfl, _⟩
      · exact Or.inl h
      · have hjlt : j.val < rb.val := hult j rfl
        by_cases hj0 : j.val = 0
        · exact Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega))))
        · exact Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by omega))))
    have hvW := hinput v hvlt hl
    have hv'W := hinput v' hv'lt hr'
    have hsame : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, u = .gate κ ∨ u = .gate ra →
        I.tr 0#64 u = I.tr (BitVec.twoPow 64 kb.val) u := by
      rintro u (rfl | rfl)
      · rw [hκval, hκval]
      · rw [hraval, hraval, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow,
          decide_eq_false (show kb.val ≠ 4 by omega), Bool.and_false]
    cases isXor with
    | true =>
      have hObsOther : ∀ (p : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
          ((∃ q : Fin 64, u = .input (Fin.castAdd _ q)) ∨ u = .gate κ ∨ u = .gate ra) →
          (∀ w : u64, w.getLsbD kb.val = ((I.obs w).getLsbD p.val ^^ I.tr w u)) → False := by
        rintro p u (⟨q, rfl⟩ | rfl | rfl) heq
        · exact I.hobs.obs_xor_obs_ne_highBit p q kb hkb fun w => by rw [heq w, I.tr_obs]
        · cases hb0 : b₀
          · obtain ⟨w, hlow, hp⟩ := I.hobs.highBit_zero_obs_true hkb p
            have hw := heq w
            rw [hκval w, hb0, Bool.xor_false, hp, hlow] at hw
            exact Bool.noConfusion hw
          · exact obs_not_ne_hiBit I.hobs p kb hkb5 fun w => by
              rw [heq w, hκval w, hb0, Bool.xor_true]
        · exact I.hobs.obs_bin_seedBit_impossible hkb (by decide : 4 ≤ (4 : Fin 64).val) true
            fun w => by rw [heq w, hraval w]; rfl
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact hObsOther p v' hv'W fun w => by rw [htrB w, boolBin_true, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact hObsOther p v (.inr hv) fun w => by rw [htrB w, boolBin_true, I.tr_obs, Bool.xor_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
    | false =>
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v') fun w => by
          rw [htrB, boolBin_false, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v) fun w => by
          rw [htrB, boolBin_false, I.tr_obs, Bool.and_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
  · exact ⟨ka, l, i, j, hka, hraVal⟩

lemma obsGate_size1_ne_xor_highSeedBits (I : OddParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true, decide_eq_false ham.symm,
      Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hobsConst : ∀ (isXor : Bool) (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, boolBin isXor ((I.obs w).getLsbD p.val) b =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro isXor p b h
    cases isXor
    · cases b
      · exact hnotConst false fun w => by simpa [boolBin_false] using h w
      · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip false ha hm p
        have hw := h w
        rw [hwa, hwm, Bool.xor_self, boolBin_false, hp] at hw
        simp at hw
    · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip b ha hm p
      have hw := h w
      rw [hwa, hwm, Bool.xor_self, boolBin_true, hp] at hw
      cases b <;> simp at hw
  have hrO := mem_gatesOf.mp hr'O
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  obtain ⟨isXor, v, v', hlt, hlt', _, htr⟩ := G
  dsimp only at hl hr'
  have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k : Fin I.c.size, u = .gate k → k < r') →
      (wireClass I.c u).hasGuess = false →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ b : Bool, ∀ w : u64, I.tr w u = b) := by
    intro u hult hu
    rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    · rcases Finset.mem_union.mp hjG with hjC | hjO
      · exact Or.inr ⟨I.tr 0#64 (.gate j), fun w =>
          trace_const_of_empty_support I.c (.gate j) (mem_gatesOf.mp hjC)
            (I.env w) (I.env 0#64)⟩
      · have heq := Finset.card_le_one.mp (le_of_eq hGo) j hjO r' hr'O
        exact absurd (heq ▸ hult j rfl) (lt_irrefl _)
  have hbin : ∀ w : u64, boolBin isXor (I.tr w v) (I.tr w v') =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (htr (I.env w)).symm.trans (hval w)
  rcases harg v hlt hl with ⟨p, hp⟩ | ⟨b₁, hb₁⟩ <;> rcases harg v' hlt' hr' with ⟨q, hq⟩ | ⟨b₂, hb₂⟩
  · cases isXor
    · exact obs_and_ne_xor_highBits I.hobs p q a m ham ha hm fun w => by
        simpa [hp w, hq w, boolBin_false] using hbin w
    · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
        simpa [hp w, hq w, boolBin_true] using hbin w
  · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
  · exact hobsConst isXor q b₁ fun w => by
      rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
  · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

lemma classify_circuit (I : OddParityInv) :
    Covered I.toInvCircuit ∨ OneSlack I.toInvCircuit ∨ XorXorAny I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hT := card_le_of_outputs_are_gates I.c hinj _ _ (high_obs_output_is_gate I)
  have hobsT := S_obs_card_le_four_add_high I.c
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  set T := (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val)
  have h_need_six : 6 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
  have h_obs_add_mix_ge_two : 2 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .mix).card := by omega
  have h_const_add_guess_le_one :
      (gatesOf I.c .const).card + (gatesOf I.c .guess).card ≤ 1 := by omega
  have h_const_le_one : (gatesOf I.c .const).card ≤ 1 := by omega
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨r₁, hr₁, ho₁⟩ := high_obs_output_is_gate I k₁ hk₁
    obtain ⟨r₂, hr₂, ho₂⟩ := high_obs_output_is_gate I k₂ hk₂
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₁ h4₂ hne ho₁ ho₂ hr₁ hr₂ h))
    · exact (hne (I.outputs_injective (ho₁.trans ho₂.symm))).elim
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₂ h4₁ (Ne.symm hne) ho₂ ho₁ hr₂ hr₁ h))
  · have hT1 : T.card ≤ 1 := by omega
    have h_obs_le_five : (outputsOf I.c .obs).card ≤ 5 := by omega
    have h_mix_pos : 1 ≤ (gatesOf I.c .mix).card := by omega
    have h_not_all_obsConst : (gatesOf I.c .const).card + (gatesOf I.c .obs).card < 3 := by omega
    have hC1 : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
        k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card := by
      intro k hk hk4
      obtain ⟨r, hr, hout⟩ := high_obs_output_is_gate I k (Finset.mem_filter.mpr ⟨hk, hk4⟩)
      have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1 := by
        have hrU : r ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr
        have hssub := Finset.card_lt_card
          ((Finset.filter_ssubset (p := fun s => s < r)).mpr ⟨r, hrU, lt_irrefl r⟩)
        have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
        omega
      rcases obsGate_high_output_eq_four_or_tripleXor I hk4 hout hr hsmall with
          ⟨hk4', s, hs, _⟩ | ⟨s, hsO, hsr, _, i, j, hsVal, _⟩
      · exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
      · exfalso
        have hGo2 : 2 ≤ (gatesOf I.c .obs).card := by
          have hsub : ({s, r} : Finset (Fin I.c.size)) ⊆ gatesOf I.c .obs :=
            Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr)
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hsr.ne] at this
        have hGo_eq2 : (gatesOf I.c .obs).card = 2 := by omega
        have hGm_eq1 : (gatesOf I.c .mix).card = 1 := by omega
        have hGg_eq0 : (gatesOf I.c .guess).card = 0 := by omega
        have hT_eq1 : T.card = 1 := by
          have : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hk4⟩⟩
          omega
        have hSobs5 : (outputsOf I.c .obs).card = 5 := by omega
        have hSmix1 : (outputsOf I.c .mix).card = 1 := by omega
        have hSguess58 : (outputsOf I.c .guess).card = 58 := by omega
        have hprod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card := by
          rw [hSguess58] at hcap ⊢; omega
        have hlow4 : ∀ x : Fin 64, x ∉ outputsOf I.c .obs → 4 ≤ x.val := by
          intro x hx
          have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf I.c .obs)
            (fun y : Fin 64 => 4 ≤ y.val)
          have hsub : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) ⊆ lowBits 4 :=
            fun y hy => mem_lowBits.mpr (by have := (Finset.mem_filter.mp hy).2; omega)
          have hcard4 := card_lowBits (n := 4) (by decide)
          have heq4 : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) = lowBits 4 :=
            Finset.eq_of_subset_of_card_le hsub (by change T.card + _ = _ at hsplit; omega)
          by_contra hlt4
          have hmem : x ∈ (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) := by
            rw [heq4, mem_lowBits]; omega
          exact hx (Finset.mem_filter.mp hmem).1
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_mix, hr_mix, ha⟩ := S_mix_output_is_gate I.c a haS
        have hmin : IsLeast ↑(gatesOf I.c .mix) r_mix :=
          ⟨hr_mix, fun q hq => by
            rw [Finset.card_le_one.mp (le_of_eq hGm_eq1) q hq r_mix hr_mix]⟩
        obtain ⟨G, huObs, huGuess⟩ := earliestMixGate_inputs I.c hmin
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg_eq0
        obtain ⟨j_g, hj_g⟩ : ∃ j_g : Fin (digitWidth I.rs), G.rhs = .input (Fin.natAdd 64 j_g) := by
          rcases wire_cases G.rhs with ⟨p, hp⟩ | ⟨j_g, hj_g⟩ | ⟨q, hq⟩
          · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j_g, hj_g⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr (hq ▸ huGuess)) (Finset.notMem_empty q)
        have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
          (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod_eq).symm
        have hunivG : guessInIndices I.c = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [card_guessInIndices I.c hinj hGg_eq0, hguessD, Fintype.card_fin])
        obtain ⟨m, hmS, hm⟩ := (Finset.mem_filter.mp (hunivG ▸ Finset.mem_univ j_g)).2
        have haO : a ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have ha4 : 4 ≤ a.val := hlow4 a haO
        have hm4 : 4 ≤ m.val := hlow4 m hmO
        have ham : a ≠ m := fun h => by rw [h, hm] at ha; cases ha
        have hka : k ≠ a := fun h => haO (h ▸ hk)
        have hvalM : ∀ w : u64,
            w.getLsbD a.val = boolBin G.isXor (I.tr w G.lhs) (w.getLsbD m.val) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, G.trace_eq, hj_g,
            ← InvCircuit.tr, ← InvCircuit.tr, I.tr_guess, I.digit_of_output hm w]
        rcases wire_cases G.lhs with ⟨p, hp⟩ | ⟨j', hj'⟩ | ⟨q, hq⟩
        · exact I.hobs.obs_bin_seedBit_impossible ha4 hm4 G.isXor fun w => by
            rw [hvalM w, hp, I.tr_obs]
        · rw [hj', wireClass_natAdd] at huObs; simp at huObs
        · have hGo_pair : gatesOf I.c .obs = {s, r} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr))
              (by rw [Finset.card_pair hsr.ne, hGo_eq2])).symm
          have hqO : q ∈ ({s, r} : Finset (Fin I.c.size)) :=
            hGo_pair ▸ mem_gatesOf.mpr (hq ▸ huObs)
          rcases Finset.mem_insert.mp hqO with rfl | hqr
          · cases hisXor : G.isXor
            · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate q)) fun w => by
                simpa [hisXor, hq, boolBin_false, Bool.and_comm] using hvalM w
            · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i j a m ha4 hm4 ham fun w => by
                have hw := hvalM w
                rw [hisXor, hq, boolBin_true, hsVal w] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [Finset.mem_singleton.mp hqr] at hq
            exact highBit_ne_boolBin_bits hka ham.symm G.isXor fun w => by
              rw [hvalM w, hq, I.tr_gate_of_output hout w]
    by_cases h58 : (outputsOf I.c .guess).card = 58
    · exact Or.inl ⟨by rw [h58] at hcap ⊢; omega, by omega, hC1, h_const_le_one⟩
    · have hT0 : T = ∅ := by
        by_contra hTne
        obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.mp hTne
        have hnc : 1 ≤ (gatesOf I.c .const).card :=
          (hC1 k₀ (Finset.mem_filter.mp hk₀).1 (Finset.mem_filter.mp hk₀).2).2
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
        have h_need_seven : 7 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
        have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
        omega
      have hsub : outputsOf I.c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra h
          exact Finset.notMem_empty k (hT0 ▸ Finset.mem_filter.mpr ⟨hk, by omega⟩))
      have hTcard : T.card = 0 := by rw [hT0]; rfl
      have hcard4 := card_lowBits (n := 4) (by decide)
      have hSobs4 : (outputsOf I.c .obs).card = 4 := by have := Finset.card_le_card hsub; omega
      have hSmix3 : (outputsOf I.c .mix).card = 3 := by omega
      have h57 : (outputsOf I.c .guess).card = 57 := by omega
      have h_const_zero : (gatesOf I.c .const).card = 0 := by omega
      exact Or.inr (Or.inl ⟨by rw [h57]; exact hle,
        Finset.eq_of_subset_of_card_le hsub (by omega), hSmix3,
        Finset.card_eq_zero.mp h_const_zero⟩)

lemma covered_impossible (I : OddParityInv) (h : Covered I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hobsHigh := h.obs_high
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h4card := card_lowBits (n := 4) (by decide)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk => by
    by_cases hk4 : 4 ≤ k.val
    · have := (hobsHigh k hk hk4).1
      exact mem_lowBits.mpr (by omega)
    · exact mem_lowBits.mpr (by omega)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hobsSub4 : (4 : Fin 64) ∉ outputsOf I.c .obs → outputsOf I.c .obs ⊆ lowBits 4 :=
    fun h4 k hk => mem_lowBits.mpr (by
      by_contra hlt
      have hk4 : k = 4 := Fin.ext (hobsHigh k hk (by omega)).1
      exact h4 (hk4 ▸ hk))
  have hfourGates : (4 : Fin 64) ∈ outputsOf I.c .obs →
      1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card := fun h4 => by
    obtain ⟨r, hr, _⟩ := high_obs_output_is_gate I 4 (Finset.mem_filter.mpr ⟨h4, by decide⟩)
    exact ⟨(hobsHigh 4 h4 (by decide)).2, Finset.card_pos.mpr ⟨r, hr⟩⟩
  have hobsEq5 : (4 : Fin 64) ∈ outputsOf I.c .obs → outputsOf I.c .obs = lowBits 5 :=
    fun h4 => by
      have h_const_obs := hfourGates h4
      have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
      exact Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
  have h_obs_regime : (outputsOf I.c .obs).card ≤ 4 ∨
      (1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card) := by
    by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
    · exact Or.inr (hfourGates h4)
    · exact Or.inl (h4card ▸ Finset.card_le_card (hobsSub4 h4))
  have h_mix_output_pos : 1 ≤ (outputsOf I.c .mix).card := by omega
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (h_mix_output_pos.trans hmixle)
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have hcov : (gatesOf I.c .guess).card = 0 →
      ∀ j : Fin (digitWidth I.rs),
        ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun hGg j => by
    have huniv : guessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_guessInIndices I.c hinj hGg, hguessD, Fintype.card_fin])
    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    have hNotObsHigh : 1 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .guess).card →
        ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 4 ≤ k.val := fun h_obs_or_guess k hk => by
      by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
      · rw [hobsEq5 h4, mem_lowBits] at hk
        omega
      · have h_obs_ge_four : 4 ≤ (outputsOf I.c .obs).card := by omega
        rw [Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega), mem_lowBits] at hk
        omega
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
        obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
          rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j, rfl⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
        obtain ⟨m, hmS, hm⟩ := hcov hGg j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have hPairHigh : 4 ≤ a.val ∨ 4 ≤ m.val := by
          by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
          · have ha_notLow5 : ¬ a.val < 5 := by rw [← mem_lowBits, ← hobsEq5 h4]; exact haO
            exact Or.inl (by omega)
          · by_contra hcon
            push Not at hcon
            have hsub : insert a (insert m (outputsOf I.c .obs)) ⊆ lowBits 4 := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.1
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.2
              exact hobsSub4 h4 hk
            have haM : a ∉ insert m (outputsOf I.c .obs) := by
              rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4card] at hcard
            have h_need_four_mix : 4 ≤ (gatesOf I.c .mix).card := by omega
            omega
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits I.hobs i a m hPairHigh fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have h4 := hNotObsHigh (by omega)
        have h_no_const : (gatesOf I.c .const).card = 0 := by omega
        have hGg_le1 : (gatesOf I.c .guess).card ≤ 1 := by omega
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit h.prod_eq
          (Finset.card_eq_zero.mp h_no_const) 1 hGg_le1 le_rfl uGuess huGuess
        have hGuessHigh : ∀ k ∈ S, 4 ≤ k.val := fun k hk =>
          h4 k (fun h => by
            have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        exact I.hobs.obs_bin_zeroOnLow_ne_highBit (h4 a haO) isXor (fun w => I.tr w uGuess)
          S hScard hGuessHigh hZ
          (fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs])
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hobsLe1 : (gatesOf I.c .obs).card ≤ 1 := by omega
      have hGo1 : (gatesOf I.c .obs).card = 1 :=
        le_antisymm hobsLe1 (Finset.card_pos.mpr ⟨r', hr'O⟩)
      have hGg : (gatesOf I.c .guess).card = 0 := by omega
      have h4 := hNotObsHigh (by omega)
      obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
      have hmO : m ∉ outputsOf I.c .obs := fun h => by
        have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
      have hmain : ∀ w : u64,
          w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr, hmw w]
      cases isXor
      · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) (fun w => by
          simpa [boolBin_false, Bool.and_comm] using hmain w)
      · exact obsGate_size1_ne_xor_highSeedBits I hr'O hGo1 (h4 a haO) (h4 m hmO) ham fun w => by
          have hw := hmain w
          rw [boolBin_true] at hw
          rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · push Not at h_earliestMix_isOutput
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact h_earliestMix_isOutput k)
    rw [Finset.card_singleton] at h1
    have h4 : (4 : Fin 64) ∉ outputsOf I.c .obs := fun h4 => by
      have h_const_obs := hfourGates h4
      have h_need_four_gates : 4 ≤ I.c.size := by omega
      omega
    have hobsSet : outputsOf I.c .obs = lowBits 4 := by
      have h_mix_le_two : (outputsOf I.c .mix).card ≤ 2 := by omega
      exact Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega)
    have hSobs4 : (outputsOf I.c .obs).card = 4 := by rw [hobsSet]; exact h4card
    have hGmix3 : (gatesOf I.c .mix).card = 3 := by omega
    have hsize3 : I.c.size = 3 := by omega
    have huniv : gatesOf I.c .mix = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
    have hGguess : (gatesOf I.c .guess).card = 0 := by omega
    have hr₀0 : r₀.val = 0 := by
      have hle : r₀.val ≤ 0 :=
        hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
      omega
    let r₁ : Fin I.c.size := ⟨1, by omega⟩
    have hne01 : r₀ ≠ r₁ := fun h => by
      have := congrArg Fin.val h; simp only [r₁] at this; omega
    have hr₁out : ∃ a, I.c.outputs a = .gate r₁ := by
      by_contra hno
      push Not at hno
      have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
        (by rw [huniv]; exact Finset.subset_univ _)
        (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact h_earliestMix_isOutput
                        · rw [Finset.mem_singleton.mp hr]; exact hno)
      rw [Finset.card_pair hne01] at h2
      omega
    obtain ⟨a, ha⟩ := hr₁out
    have hhigh : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
      le_of_hasGuess I.c hobsSet
    have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
    have ha4 : 4 ≤ a.val := hhigh a (by rw [ha, mem_gatesOf.mp hr₁mix])
    have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hm, hmo⟩ := hcov hGguess j
      exact ⟨m, hhigh m (by rw [mem_outputsOf.mp hm]),
        (fun h => by rw [h, ha] at hmo; cases hmo),
        I.digit_of_output hmo⟩
    obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
      gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
    have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
      (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
    obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
    cases isXor with
    | false =>
      cases hshape with
      | gateGate =>
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm₀4 isXor₀ fun w => by
          rw [hval w, boolBin_false, Bool.and_self, hg0, hm₀]
      | gateObs i =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm)
      | gateGuess j =>
        obtain ⟨m, _, hma, hmw⟩ := hU j
        exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_guess, hmw, Bool.and_comm] using hval w)
      | obsGuess i j =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.digit w j) (fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm)
    | true =>
      cases hshape with
      | gateGate =>
        have hw := hval (BitVec.twoPow 64 a.val)
        simp only [boolBin_true, Bool.xor_self, twoPow_getLsbD, decide_true] at hw
        exact Bool.noConfusion hw
      | gateObs i =>
        cases isXor₀
        · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha4 hm₀4 i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
            Bool.not_false, Bool.and_false, Bool.false_xor] at hw
          exact Bool.noConfusion hw
        · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha4 hm₀4
            (Ne.symm hm₀a) fun w => by
              have hw := hval w
              simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
              rw [hw]
              cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                cases w.getLsbD m₀.val <;> rfl
      | gateGuess j =>
        obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j
        cases isXor₀
        · have hw := hval (BitVec.twoPow 64 a.val)
          simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
            decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
            Bool.xor_false] at hw
          exact Bool.noConfusion hw
        · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
            (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha4
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₀4
              · rw [Finset.mem_singleton.mp hp]; exact hm'4)
          have hw := hval w
          simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm',
            hlow a (Finset.mem_insert_self a _),
            hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
            hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
            hi₀, Bool.xor_false] at hw
          exact Bool.noConfusion hw
      | obsGuess i j =>
        obtain ⟨m', hm'4, _, hm'⟩ := hU j
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm'4 true fun w => by
          rw [hval w, I.tr_obs, I.tr_guess, hm']

lemma oneSlack_impossible (I : OddParityInv) (h : OneSlack I.toInvCircuit) : False := by
  have hprod := h.prod_le
  have hobsSet := h.obs_eq
  have hmixCard := h.mix_card
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge4 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
    le_of_hasGuess I.c hobsSet
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  have ha : 4 ≤ a.val := hge4 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 4 ≤ b.val := hge4 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hab : a ≠ b := fun h => by
    subst h; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) (fun w => (hg0 w).symm)).elim
    · rfl
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hge4 m (by rw [mem_outputsOf.mp hmS]),
      (fun h => by rw [h, hob] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 4 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact I.hobs.obs_bin_seedBit_impossible hx (hge4 m (by rw [mem_outputsOf.mp hmS])) true
      fun w => by rw [hval w, I.digit_of_output hmo]; rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  have hJcard : (guessInIndices I.c).card = (outputsOf I.c .guess).card :=
    card_guessInIndices I.c hinj hGguess
  have hM57 : (outputsOf I.c .guess).card = 57 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0c : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    have hobs4 : (outputsOf I.c .obs).card = 4 := by
      rw [hobsSet]; exact card_lowBits (n := 4) (by decide)
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0c hobs4 hmixCard ⊢; omega
  have hAll := I.exists_guess_allTrue
  have hle1 : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard, ← pow_succ']; exact hprod
  -- Guess outputs are high bits other than `a` and `b`.
  have hpos : ∀ x : Fin 64, 4 ≤ x.val → ∀ S ⊆ outputsOf I.c .guess, ∀ p ∈ insert x S, 4 ≤ p.val :=
    fun x hx S hS p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hx
      · exact hge4 p (by rw [mem_outputsOf.mp (hS hp)])
  have hSb : ∀ S ⊆ outputsOf I.c .guess, b ∉ S := fun S hS hbS => by
    have := mem_outputsOf.mp (hS hbS)
    rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this
    simp at this
  -- A second free digit `j ≠ α₀`: by pair forcing, pinning at most one guess output to `1`
  -- forces `α₀` or `j` to `0`.
  have hPair : ∀ j ∉ guessInIndices I.c, j ≠ α₀ → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ((∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false) ∨
        (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false)) := by
    intro j hj hjα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle1 hα₀ hj (Ne.symm hjα)
    refine ⟨S, hS, hSc, ?_⟩
    rcases he with rfl | rfl
    · exact Or.inl hF
    · exact Or.inr hF
  -- `digit α₀ = w[a] ^^ obs[i₀]` is `1` at a seed with `w[a] = 1`, the pins `1` and `obs[i₀] = 0`.
  have hα₀_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 1 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false := by
    intro S hS hSc H
    obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
      ((Finset.card_insert_le a S).trans (by omega)) (hpos a ha S hS)
    have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
    rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
    exact Bool.noConfusion hd
  obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr (I.env w))
  cases hshape with
  | gateGate =>
    exact highBit_ne_boolBin_bits hab hab isXor fun w => by
      rw [hval w, I.tr_gate_of_output hoa]
  | gateObs i =>
    exact I.hobs.obs_bin_seedBit_impossible hb ha isXor fun w => by
      rw [hval w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (I.digit w j) :=
      fun w => by rw [hval w, I.tr_gate_of_output hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, _, hmb, hmw⟩ := hJw j hj
      exact highBit_ne_boolBin_bits hab hmb isXor fun w => by rw [hv w, hmw]
    cases isXor
    · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
    by_cases hjα : j = α₀
    · subst hjα
      obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hb i₀
      have hw := hv w
      rw [boolBin_true, h0, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi', hlow] at hw
      simp at hw
    -- `digit j = w[a] ^^ w[b]` is `1` at the seed whose set bits are `a` and the pins.
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hα₀_free S hS hSc hF
    · let w : u64 := pinSeed (insert a S)
      have hw := hv w
      rw [boolBin_true, pinSeed_getLsbD, pinSeed_getLsbD,
        decide_eq_true (Finset.mem_insert_self a S),
        decide_eq_false (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, hSb S hS⟩),
        hF w fun p hp => by
          rw [pinSeed_getLsbD, decide_eq_true (Finset.mem_insert_of_mem hp)]] at hw
      exact Bool.noConfusion hw
  | obsGuess i j =>
    cases isXor
    · exact I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm
    obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hval w
    by_cases hjα : j = α₀
    · subst hjα
      have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
      exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
        hxor _ _ _ _ ((h0 w).symm.trans (h1 w))
    -- `digit j = w[b] ^^ obs[i]` is `1` at a seed with `w[b] = 1`, the pins `1` and `obs[i] = 0`.
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hα₀_free S hS hSc hF
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert b S) i
        ((Finset.card_insert_le b S).trans (by omega)) (hpos b hb S hS)
      have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [h1 w, hw b (Finset.mem_insert_self b S), hi] at hd
      exact Bool.noConfusion hd

lemma xorXorAny_impossible (I : OddParityInv) (h : XorXorAny I.toInvCircuit) : False := by
  obtain ⟨k, l, i, j, hk, hval⟩ := h.obs_triple_xor
  obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_highBit k l i j hk
  exact hw (hval w)

theorem oddParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : OddParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : OddParityInv := {
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
    hobs := hobs
    hsize := hsize
    hle := hrs ▸ hNle
  }
  rcases classify_circuit I with h | h | h
  · exact covered_impossible I h
  · exact oneSlack_impossible I h
  · exact xorXorAny_impossible I h

end Example_1_0

public theorem example_1_0 :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  Example_1_0.oddParity_3_2pow58_impossible (decorationObs 1 0)
    Example_1_0.decorationSeed_empirical_props

namespace Example_1_1

open Example_1_0

structure EvenParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 5 3 1 1 where
  low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  highBits_zero_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = false
  highBits_one_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 4 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = true
  lowBit_zero_highBits_zero_obs_true : ∀ (b₀ i : Fin 64) (S : Finset (Fin 64)),
    b₀.val < 5 → 5 ≤ i.val → S.card ≤ 4 → (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      w.getLsbD b₀.val = false ∧ (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  lowBit_one_hiObs_false : ∀ (b₀ m i : Fin 64), b₀.val < 5 → 5 ≤ m.val → 5 ≤ i.val → ∃ w : u64,
    w.getLsbD b₀.val = true ∧ w.getLsbD m.val = false ∧ (obs w).getLsbD i.val = false
  lowBit_one_highBits_one_hiObs_false : ∀ (b₀ i : Fin 64) (S : Finset (Fin 64)), b₀.val < 5 →
    5 ≤ i.val → S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      w.getLsbD b₀.val = true ∧ (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  lowBit_one_highAll_one_hiObs_false : ∀ (b₀ i : Fin 64), b₀.val < 5 → 5 ≤ i.val → ∃ w : u64,
    w.getLsbD b₀.val = true ∧ (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false
  highBits_zero_obs_and : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  hiBit_obs_eq : ∀ (b : Bool) (k i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val = b ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_and_zero : ∀ (c : Bool) (k l i : Fin 64), 5 ≤ k.val → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ c) ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = false
  hiBit_ne_obs_and_obs_eq : ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_xor_and_zero : ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
      (obs w).getLsbD i.val = false
  highBits_zero_obs_true_false : ∀ (S : Finset (Fin 64)) (l i : Fin 64), S.card ≤ 2 →
    (∀ p ∈ S, 5 ≤ p.val) → l ≠ i → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD l.val = true ∧ (obs w).getLsbD i.val = false
  highBits_ne_obs_false : ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
    w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false
  highBits_one_obs_zero_zero : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧
        (obs w).getLsbD i.val = false ∧ (obs w).getLsbD j.val = false
  highAll_one_obs_zero_zero : ∀ (i j : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false ∧ (obs w).getLsbD j.val = false
  highAll_one_obs_true : ∀ (i : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = true
  tripleAffine_ne_highBit : ∀ (k i₀ i₁ i₂ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val ^^ c)
  quadAffine_ne_highBit : ∀ (k i₀ i₁ i₂ i₃ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^
        (obs w).getLsbD i₂.val ^^ (obs w).getLsbD i₃.val ^^ c)
  tripleXor_ne_xor_highBits : ∀ (a m i₀ i₁ i₂ : Fin 64), 5 ≤ a.val → 5 ≤ m.val →
    i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → ∃ w : u64,
      (w.getLsbD a.val ^^ w.getLsbD m.val) ≠
        ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val)

lemma decorationObs11_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs 1 1 w).getLsbD j = w.getLsbD j := by
  have h32 : (16 * 1 + 16 * 1 : u64).getLsbD j = false :=
    (by decide : ∀ k : Fin 5, (16 * 1 + 16 * 1 : u64).getLsbD k.val = false) ⟨j, hj⟩
  rw [decorationObs_getLsbD_low 1 1 w j hj, h32, Bool.xor_false]

lemma seed64_getLsbD_lo (r : Fin 64) (hr : r.val < 32) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = r.val.testBit k := by
  simp only [seed64, hr, ↓reduceIte, BitVec.getLsbD_ofNat, show k < 64 by omega,
    decide_true, Bool.true_and]

lemma seed64_getLsbD_lo_hi (r : Fin 64) (hr : 32 ≤ r.val) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = !(r.val - 32).testBit k := by
  simp only [seed64, show ¬ r.val < 32 by omega, ↓reduceIte, BitVec.getLsbD_xor,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, show k < 64 by omega, decide_true,
    Bool.true_and, Bool.true_xor]

def obsTable : Vector u64 64 := #v[
  0xa7b093feab808800#64, 0x85f052765e32b1c1#64, 0xff4313730d9dcc62#64, 0x736ccb7d7e8c6843#64,
  0x2e6a36b6793d3444#64, 0x091f2922fdff7f85#64, 0xdc7e808089bf2326#64, 0x4374c503d90300e7#64,
  0x36b962794f64c488#64, 0xbe946b917436a709#64, 0xa0437bb400f8106a#64, 0x01e793f8011880ab#64,
  0xc911bc4a6b27370c#64, 0xc56dd6371458f08d#64, 0x5e8c79d871d5c9ce#64, 0x0e407956f71fad4f#64,
  0x59de1881162451f0#64, 0xc8f0f26a1f03fe71#64, 0xfa640f7194df72f2#64, 0xca11a811d11d6f53#64,
  0x424e9d2193efe074#64, 0x3f8008200984dcd5#64, 0xf2964b94f96d1096#64, 0x6a848e6b4a16eb97#64,
  0x75865ae21d468258#64, 0x5a866b6fe41f3099#64, 0x86d80a8b1ca8de5a#64, 0x06b295b2357f131b#64,
  0xd789af144512dfbc#64, 0x9899503d364de9bd#64, 0x8a379409942efade#64, 0xfe791cea328539bf#64,
  0x047c8f328c29847f#64, 0x7c9a31040fd6ef9e#64, 0xc2d175876a55ff3d#64, 0x9b481da7e8f78e1c#64,
  0x465cff9cecc7b0bb#64, 0x05abec49f791e7da#64, 0x4f805b8075a0e3d9#64, 0xb991f682c5371918#64,
  0x6f5e0941f1ba3337#64, 0x8a7a0566e34fb376#64, 0xaa49a43528f8e055#64, 0x483efee328fcce74#64,
  0x27bd9e28200d5993#64, 0x4d64ec363ca0df32#64, 0x5c8c3796a6f2c871#64, 0xc02643747a280a70#64,
  0x748a3353a0d8be8f#64, 0x1d14c2dd2a858b2e#64, 0x4329c50e47b906cd#64, 0x5d3120b7d592cacc#64,
  0x41e9c91fa9007fab#64, 0x2c5e65e3a8a51cca#64, 0xef242f8fe5b3db49#64, 0xda0f97327e675988#64,
  0x9e80149f0cc32287#64, 0xc938f0824f0c84a6#64, 0xe959d6ac40814c05#64, 0x2eb31e808e0f8404#64,
  0x06ab6ce64afa1c23#64, 0xa62bc97d417672e2#64, 0xa97ffd06835b10e1#64, 0xaeb59e2ee1f8a540#64
]

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  decide +kernel

lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = obsTable[r] :=
  seed64_table_eq _ _ obsTable_eq_00_16 obsTable_eq_16_32 obsTable_eq_32_48 obsTable_eq_48_64

def neSeeds : Vector u64 48 := #v[
  0x0000000000000000#64, 0x5692161d100b05e5#64, 0xdbd238973a2b148a#64, 0x1e535eede31428f0#64,
  0xb7a4712c74562914#64, 0xb6bf613dbebb45dc#64, 0xd17707977078336c#64, 0x12ae30237b17df14#64,
  0xd56b1fbb9ceba9e8#64, 0x826c6abf7fdd5ad7#64, 0x075c8519a9320579#64, 0x3462d848f53abb6d#64,
  0x37be58e8d7213bbc#64, 0xdcfa9555b5f881d1#64, 0x255c6046f62fbe29#64, 0x0392754934ea1539#64,
  0xd9844bcecca4a8bd#64, 0x302b8631721c51be#64, 0xffcb5c99f6aa8871#64, 0xe34a1ed09841f857#64,
  0x0eb90a3352640af2#64, 0xd633b1846faf2b49#64, 0xfd95fa4db404dd7b#64, 0x378a5760be593ca5#64,
  0xd59eef30db86cab8#64, 0xd7a982c106d3fe38#64, 0xe8a33702fa0a06db#64, 0x32469675332a0efc#64,
  0xdf890a4933721ba2#64, 0x4f7abb7627b74f52#64, 0x0724ea9269d42a72#64, 0x540f172e046ef165#64,
  0xadfb1ebb497fad45#64, 0xb4941eef820868c7#64, 0xc67949c3a864283c#64, 0x43e7cefc06c022be#64,
  0xff96b931ed5510e2#64, 0x499ef488ef760e18#64, 0x5b64875d6615936e#64, 0x271c93c147c4cd83#64,
  0xb74fd707f0b39325#64, 0x66d1ecf1bbb89d25#64, 0xa759ea27d4727622#64, 0x4f0a61d9c798d8ca#64,
  0xfb2bf4996809baf7#64, 0xbdbfb556329aee83#64, 0x6f14aec17cb2794b#64, 0x5a9ff51ba33adc1c#64
]

def neTable : Vector u64 48 := #v[
  0xa7b093feab808800#64, 0x5f4c8dbafa07d0a5#64, 0xa3cb43223497b90a#64, 0x203b92eca06dbcd0#64,
  0x847b51b2a20d0254#64, 0xef3b438fda4192bc#64, 0xdee8b27cec47604c#64, 0x00b603ac9f095d54#64,
  0xc92d022223f5f8e8#64, 0x7bb1092dd5945557#64, 0x1cf66875a0000579#64, 0xd200214a544f168d#64,
  0xb1fafc8a82a982fc#64, 0xcc7879c2ef5e1391#64, 0x02a5ee99534f1e29#64, 0xccd2860b10fa0c19#64,
  0x43b29112531e555d#64, 0x4c2abdc953571c3e#64, 0xb683fe3b0b499af1#64, 0x919dc67d830e4d17#64,
  0x427b63056237ad12#64, 0x7d9261b26686a949#64, 0xb4efaa378cc7e77b#64, 0x1d56e550c5e4c8e5#64,
  0x51612c164f961378#64, 0xa9e83c7d3b3f66b8#64, 0x41cc72ceb58a347b#64, 0xe4ff2a13726d47fc#64,
  0x22122469c8525d22#64, 0x559f3cdb7613a972#64, 0x6c256ae5bc427852#64, 0x903f0cba86334d05#64,
  0xe9bb0ff6a7ae2385#64, 0x04cff07bbeb8a587#64, 0x787b7e6e7c22093c#64, 0x7e29a9bdb92c635e#64,
  0x146e41733316e402#64, 0x35e0398331cebfb8#64, 0x6919074c62f3aa0e#64, 0x8ba7df4fb63c8763#64,
  0x6bca866dacf94565#64, 0x9d4532adf9dea065#64, 0x12c910e8a4730222#64, 0xe770849af762430a#64,
  0xde68a582192713d7#64, 0xa48da6a6dd501603#64, 0x53f0d264f31f768b#64, 0x7ae97739304f417c#64
]

def neBatchIdx (base : ℕ) (hbase : base + 16 ≤ 48) (r : Fin 16) : Fin 48 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma neTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 0 (by decide) r] =
      neTable[neBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma neTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 16 (by decide) r] =
      neTable[neBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma neTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 32 (by decide) r] =
      neTable[neBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma neTable_eq : ∀ r : Fin 48, decorationObs 1 1 neSeeds[r] = neTable[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = neBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [neBatchIdx])
    rw [hr]; exact neTable_eq_00_16 ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = neBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_16_32 ⟨r.val - 16, by omega⟩
    · have hr : r = neBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_32_48 ⟨r.val - 32, by omega⟩

def obsHiMask : u64 := 0xffffffffffffffe0#64

lemma obsHiMask_getLsbD : ∀ i : Fin 64, obsHiMask.getLsbD i.val = decide (5 ≤ i.val) := by
  decide +kernel

def obsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => x) &&
  (List.finRange 5).all (fun b₀ =>
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && !r.val.testBit b₀.val) (fun x => x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && r.val.testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (32 ≤ r.val) && !(r.val - 32).testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask)) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => decide (32 ≤ r.val) && !x.getLsbD l.val) (fun x => ~~~x) &&
    obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => !(x.getLsbD l.val ^^ decide (32 ≤ r.val))) (fun x => ~~~x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64) &&
    ((orMaskAux tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val)
      (fun x => ~~~x) 64 ||| BitVec.twoPow 64 l.val) == BitVec.allOnes 64) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x))

/-- Row `x` keeps the bits that agree with `x_i`, so a set bit `j` marks `x_i = x_j`. -/
def orMaskPairRows (rows : List u64) (i : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun x => if x.getLsbD i.val then x else ~~~x) rows acc

lemma orMaskPairRows_sound (rows : List u64) (i : Fin 64) (acc : u64)
    (h : orMaskPairRows rows i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨
      ∃ x ∈ rows, x.getLsbD i.val = x.getLsbD j.val := by
  rcases orMaskRows_sound _ rows acc h j with hacc | ⟨x, hx, hcur⟩
  · exact Or.inl hacc
  · refine Or.inr ⟨x, hx, ?_⟩
    cases hi : x.getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, j.isLt,
        decide_true, Bool.true_and, Bool.not_eq_true'] at hcur
      exact hcur.symm
    · simp only [hi, ↓reduceIte] at hcur
      exact hcur.symm

def checkNeObsEq (tbl : Vector u64 64) : Bool :=
  (List.finRange 64).all fun l =>
    let rows := ((List.finRange 64).filter fun r =>
      tbl[r].getLsbD l.val ^^ decide (32 ≤ r.val)).map fun r => tbl[r]
    (List.finRange 64).all fun i => orMaskPairRows rows i 0#64

lemma checkNeObsEq_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkNeObsEq tbl = true) :
    ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
      (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val := by
  intro k l i j hk
  simp only [checkNeObsEq, List.all_eq_true, List.mem_finRange, forall_const] at hchk
  rcases orMaskPairRows_sound _ i 0#64 (hchk l i) j with h0 | ⟨x, hx, hij⟩
  · simp at h0
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hne := (List.mem_filter.mp hr).2
    refine ⟨seed64 r, ?_, by rw [heq r]; exact hij⟩
    rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
    exact (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hne

/-- Row `(b, x)` contributes `¬x` only when `x_l ⊕ x_p ≠ b`, so a set bit `i` marks a row with
`x_l ⊕ x_p ≠ b` and `x_i = 0`. -/
def orMaskXorZero (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ^^ q.1 then ~~~q.2 else 0#64)
    rows acc

lemma orMaskXorZero_sound (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64)
    (h : orMaskXorZero rows l p acc = true) (i : Fin 64) :
    acc.getLsbD i.val = true ∨
      ∃ q ∈ rows, (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ≠ q.1 ∧ q.2.getLsbD i.val = false := by
  rcases orMaskRows_sound _ rows acc h i with hacc | ⟨⟨b, x⟩, hq, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(b, x), hq, (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hcond,
        by simpa [BitVec.getLsbD_not, i.isLt] using hcur⟩
    · simp at hcur

def checkXorZero (tbl : Vector u64 64) : Bool :=
  let rows := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun p =>
      if p.val ≤ l.val then true
      else orMaskXorZero rows l p 0#64

lemma checkXorZero_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkXorZero tbl = true) :
    ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
  have hlt : ∀ (k l p i : Fin 64), 5 ≤ k.val → l.val < p.val → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
    intro k l p i hk hlp
    simp only [checkXorZero, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hlp' := hchk l p
    simp only [show ¬ p.val ≤ l.val by omega, ↓reduceIte] at hlp'
    rcases orMaskXorZero_sound _ l p 0#64 hlp' i with h0 | ⟨q, hq, hne, hi0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hi0⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact hne
  intro k l p i hk hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt k l p i hk h
  · obtain ⟨w, hw, hi0⟩ := hlt k p l i hk h
    exact ⟨w, by rwa [Bool.xor_comm], hi0⟩

/-- Row `(s, o)` contributes `¬o` only when the seed bits `s_a` and `s_m` differ, so a set bit
`l` marks a seed with `s_a ≠ s_m` whose observation has `o_l = 0`. -/
def orMaskNeRows (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if q.1.getLsbD a.val ^^ q.1.getLsbD m.val then ~~~q.2 else 0#64) rows acc

lemma orMaskNeRows_sound (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64)
    (h : orMaskNeRows rows a m acc = true) (l : Fin 64) :
    acc.getLsbD l.val = true ∨
      ∃ p ∈ rows, p.1.getLsbD a.val ≠ p.1.getLsbD m.val ∧ p.2.getLsbD l.val = false := by
  rcases orMaskRows_sound _ rows acc h l with hacc | ⟨⟨s, o⟩, hp, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(s, o), hp, (by decide : ∀ x y : Bool, (x ^^ y) = true → x ≠ y) _ _ hcond,
        by simpa [BitVec.getLsbD_not, l.isLt] using hcur⟩
    · simp at hcur

def checkNeTable (seeds tbl : Vector u64 48) : Bool :=
  let rows := (List.finRange 48).map fun r => (seeds[r], tbl[r])
  (List.finRange 64).all fun a =>
    if a.val < 5 then true
    else (List.finRange 64).all fun m =>
      if m.val ≤ a.val then true
      else orMaskNeRows rows a m 0#64

lemma checkNeTable_sound {obs : u64 → u64} {seeds tbl : Vector u64 48}
    (heq : ∀ r : Fin 48, obs seeds[r] = tbl[r])
    (hchk : checkNeTable seeds tbl = true) :
    ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
  have hlt : ∀ (a m l : Fin 64), 5 ≤ a.val → a.val < m.val → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
    intro a m l ha ham
    simp only [checkNeTable, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have ha' := hchk a
    simp only [show ¬ a.val < 5 by omega, ↓reduceIte, List.all_eq_true, List.mem_finRange,
      forall_const] at ha'
    have ham' := ha' m
    simp only [show ¬ m.val ≤ a.val by omega, ↓reduceIte] at ham'
    rcases orMaskNeRows_sound _ a m 0#64 ham' l with h0 | ⟨p, hp, hne, hl0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨seeds[r], hne, by rw [heq r]; exact hl0⟩
  intro a m l ha hm hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt a m l ha h
  · obtain ⟨w, hw, hl0⟩ := hlt m a l hm h
    exact ⟨w, hw.symm, hl0⟩

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def obsBit (i : Fin 64) : ObsAffine := ⟨BitVec.twoPow 64 i.val, false, false⟩

instance : XorOp ObsAffine := ⟨fun a b => ⟨a.mask ^^^ b.mask, a.c1 ^^ b.c1, a.chi ^^ b.chi⟩⟩

def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def maskWeight (f : ObsAffine) : ℕ :=
  (Finset.univ.filter (fun i : Fin 64 => f.mask.getLsbD i.val = true)).card

instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := by
  have hsub : Finset.univ.filter (fun t : Fin 64 =>
      (BitVec.twoPow 64 i.val).getLsbD t.val = true) ⊆ {i} := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      twoPow_getLsbD, decide_eq_true_eq] at ht ⊢
    exact ht
  exact (Finset.card_le_card hsub).trans (by simp)

lemma maskWeight_xor_le (a b : ObsAffine) :
    (a ^^^ b).maskWeight ≤ a.maskWeight + b.maskWeight := by
  have hsub : Finset.univ.filter (fun t : Fin 64 => (a.mask ^^^ b.mask).getLsbD t.val = true) ⊆
      Finset.univ.filter (fun t : Fin 64 => a.mask.getLsbD t.val = true) ∪
      Finset.univ.filter (fun t : Fin 64 => b.mask.getLsbD t.val = true) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      BitVec.getLsbD_xor] at ht ⊢
    exact (by decide : ∀ x y : Bool, (x ^^ y) = true → x = true ∨ y = true) _ _ ht
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end ObsAffine

def dualRows : Vector u64 64 := #v[
  0xba52f6a28a82a2a8#64, 0xef602b6b412691f0#64, 0xd3df82cb98ca8530#64, 0x7b7a1590293ff150#64,
  0x174c4f98e955fb79#64, 0x4049e743876b188c#64, 0xce82eb7e62947ae6#64, 0xe03cdd22ba9808d3#64,
  0x9c39c030a3479a71#64, 0xba2f16a631180685#64, 0x57d29982df8f2363#64, 0x8e66277318101a21#64,
  0x1619bc32511c61cb#64, 0x469729814df8d6c1#64, 0x1900e525507db034#64, 0x772b61fff9ecc55f#64,
  0xc4c10c14fab8ecda#64, 0x4b6c678f06a3837f#64, 0xd7624c22531386b8#64, 0x2c8b72b8317a8c8e#64,
  0x75bee269aaff69ce#64, 0x56a83c9aac909e1c#64, 0x695c44fde5ee6609#64, 0x65f890fcf84f8d76#64,
  0x1d7edc95ef6f7551#64, 0x4860f5b21d78c3fa#64, 0xb5934bca19bc2a94#64, 0xb97c140f10b3afdc#64,
  0xd2a75fc1ca151be2#64, 0x7822c9b0e40bc4e0#64, 0x323bae3c0a9810f0#64, 0x6a6c21dd4f1cc436#64,
  0xaea71b72d9e039f9#64, 0x2ce3215333c5d367#64, 0x47ab549142facfd0#64, 0xe7dbb3c93f61d11c#64,
  0xe2c268b9d44d658c#64, 0x9d6d5341c9f9f1e0#64, 0xd52ba30bd7d60299#64, 0x5d1bb42cc37c4517#64,
  0xe92161a37208a570#64, 0x336eaf092893f805#64, 0xc664da5086e1beff#64, 0xb33d07a4560cd89d#64,
  0x40323f7914d01d50#64, 0x077ca57f72fdc6c2#64, 0x870476b3662d592a#64, 0x95ac5803458b5b4a#64,
  0x6fe3780bd4867b27#64, 0x11a063f389c7c2c5#64, 0xb4d59f43561c35c2#64, 0x8b39719bf4053f8f#64,
  0xefab0f4b94d6e464#64, 0x768f87ba0373f06f#64, 0x5594bc7d1f500342#64, 0x65418b74e41edeff#64,
  0x2e04dd4d9cb1377a#64, 0x2a0677fb6dc95a0a#64, 0x062246c7bab9bd73#64, 0xebc6e2c5e235f619#64,
  0xfacdd8e4d561a3a0#64, 0xbf5b96314fdd204d#64, 0x8a8b532792a41ad7#64, 0x575a39f46b277434#64
]

def u64Cert : u64 := 0x3f5b2c08dc204ae4#64
def u65Cert : u64 := 0x7128f21c65f8eef5#64
def obsVHi : u64 := 0xffffffff00000000#64

def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 =>
    obsRowCombAux tbl d k ^^^
      if h : k < 64 then (if d.getLsbD k then tbl[k] else 0#64) else 0#64

lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2InnerProduct d (BitVec.allOnes 64)) ^^
      (f.chi && gf2InnerProduct d obsVHi)) = false := by
  suffices h : ∀ k ≤ 64, (gf2InnerProduct f.mask (obsRowCombAux tbl d k) ^^
      (f.c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux k d obsVHi)) = false by
    simpa only [gf2InnerProduct] using h 64 le_rfl
  intro k hk
  induction k with
  | zero => simp only [obsRowCombAux, gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false]
  | succ k ih =>
    have hk' : k < 64 := by omega
    simp only [obsRowCombAux, hk', ↓reduceDIte]
    rw [gf2DotAux, gf2DotAux, BitVec.getLsbD_allOnes,
      decide_eq_true hk', obsVHi_getLsbD ⟨k, hk'⟩, gf2Dot_xor_right, gf2Dot_ite_zero_right]
    have hstep : ∀ A B C D E c1 chi h : Bool,
        (A ^^ (c1 && B) ^^ (chi && C)) = false →
        (E ^^ c1 ^^ (chi && h)) = false →
        ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
      decide
    exact hstep _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

def bitWeight (v : u64) : ℕ :=
  (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)).card

structure DualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 = BitVec.twoPow 64 j.val
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = u64c.getLsbD j.val
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65c.getLsbD j.val
  weight_u64 : 5 ≤ bitWeight u64c
  weight_u65 : 5 ≤ bitWeight u65c
  weight_xor : 5 ≤ bitWeight (u64c ^^^ u65c)

def checkDualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Bool :=
  (List.finRange 64).all (fun j =>
    obsRowCombAux tbl rows[j] 64 == BitVec.twoPow 64 j.val &&
      gf2InnerProduct rows[j] (BitVec.allOnes 64) == u64c.getLsbD j.val &&
      gf2InnerProduct rows[j] obsVHi == u65c.getLsbD j.val) &&
  decide (5 ≤ bitWeight u64c) &&
  decide (5 ≤ bitWeight u65c) &&
  decide (5 ≤ bitWeight (u64c ^^^ u65c))

lemma checkDualCert_sound {tbl rows : Vector u64 64} {u64c u65c : u64}
    (h : checkDualCert tbl rows u64c u65c = true) : DualCert tbl rows u64c u65c := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, h64⟩, h65⟩, hx⟩ := h
  exact ⟨fun j => (hj j).1.1, fun j => (hj j).1.2, fun j => (hj j).2, h64, h65, hx⟩

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u64c u65c : u64}
    (hc : DualCert tbl rows u64c u65c) (f : ObsAffine) (hcard : f.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hbit : ∀ j : Fin 64,
      f.mask.getLsbD j.val = ((f.c1 && u64c.getLsbD j.val) ^^ (f.chi && u65c.getLsbD j.val)) := by
    intro j
    have hs := obsLin_swap tbl f h rows[j]
    rw [hc.rowComb j, hc.dot_allOnes j, hc.dot_vHi j, gf2Dot_unit_right f.mask j] at hs
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c)) _ _ _ hs
  have hweight : ∀ V : u64, 5 ≤ bitWeight V →
      (∀ t : Fin 64, f.mask.getLsbD t.val = V.getLsbD t.val) → False := by
    intro V hV hm
    have h5 : 5 ≤ f.maskWeight := by
      unfold ObsAffine.maskWeight
      refine hV.trans (Finset.card_le_card fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [hm t]
    omega
  cases hc1 : f.c1 <;> cases hchi : f.chi
  · apply ObsAffine.ext
    · change f.mask = 0#64
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_zero, hbit ⟨i, hi⟩, hc1, hchi]
      rfl
    · exact hc1
    · exact hchi
  · exact (hweight u65c hc.weight_u65 fun t => by
      rw [hbit t, hc1, hchi, Bool.false_and, Bool.true_and, Bool.false_xor]).elim
  · exact (hweight u64c hc.weight_u64 fun t => by
      rw [hbit t, hc1, hchi, Bool.true_and, Bool.false_and, Bool.xor_false]).elim
  · exact (hweight (u64c ^^^ u65c) hc.weight_xor fun t => by
      rw [hbit t, hc1, hchi, BitVec.getLsbD_xor, Bool.true_and, Bool.true_and]).elim

lemma obsTableCheck_sound {obs : u64 → u64} {tbl rows : Vector u64 64} {u64c u65c : u64}
    {seeds neTbl : Vector u64 48}
    (hlow : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hneEq : ∀ r : Fin 48, obs seeds[r] = neTbl[r])
    (hcov : obsTableCheck tbl = true)
    (hneObsEq : checkNeObsEq tbl = true)
    (hxorZero : checkXorZero tbl = true)
    (hneTbl : checkNeTable seeds neTbl = true)
    (hdual : checkDualCert tbl rows u64c u65c = true) :
    EvenParityObsProps obs := by
  have hnot : ∀ {v : u64} {i : Fin 64}, (~~~v).getLsbD i.val = true → v.getLsbD i.val = false := by
    intro v i hf
    simpa [BitVec.getLsbD_not, i.isLt] using hf
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  have hdual' := checkDualCert_sound hdual
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  obtain ⟨⟨⟨⟨⟨hLo1, hLo0⟩, hHi0⟩, hHi1⟩, hLow5⟩, hPair⟩ := hcov
  refine ⟨⟨fun S i _ hS => ?_, fun S i _ hS => ?_, fun S i j _ hS hij => ?_⟩, hlow,
    fun S i _ hS => ?_, fun S i _ hS => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_, fun b₀ m i hb₀ hm hi => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_, fun b₀ i hb₀ hi => ?_,
    fun S i j _ hS => ?_, fun b k i j hk => ?_, fun c k l i hk => ?_,
    checkNeObsEq_sound heq hneObsEq,
    checkXorZero_sound heq hxorZero,
    fun S l i _ hS hli => ?_,
    checkNeTable_sound hneEq hneTbl,
    fun S i j _ hS => ?_, fun i j => ?_, fun i => ?_, fun k i₀ i₁ i₂ c hk => ?_, fun k i₀ i₁ i₂ i₃ c hk => ?_,
    fun a m i₀ i₁ i₂ ha hm h01 h02 h12 => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo1 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi0 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hnot hb⟩
  · obtain ⟨⟨⟨_, hP6⟩, _⟩, _⟩ := hPair i
    have hbit := congrArg (fun v : u64 => v.getLsbD j.val) hP6
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], ?_⟩
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb; rw [hnot hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo0 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hnot hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hb⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.1
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo_hi r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_true hp.1]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, fun p hp5 => ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo_hi r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, decide_eq_true hp.1]
  · obtain ⟨_, hP8⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP8 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
  · cases b
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, hP2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP2 j
      have hr : r.val < 32 := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_false (by omega)], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (hnot hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hP3⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP3 j
      have hr : 32 ≤ r.val := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_true hr], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (hnot hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
  · cases c
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP4⟩, _⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP4 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt, Bool.xor_false]
      exact hxor_ne _ _ hp
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hP5⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP5 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact (by decide : ∀ x y : Bool, (!(x ^^ y)) = true → (x ^^ true) ≠ y) _ _ hp
  · obtain ⟨⟨_, hP7⟩, _⟩ := hPair l
    have hbit := congrArg (fun v : u64 => v.getLsbD i.val) hP7
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, i.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hli.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact hnot hb⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨hP1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP1 j
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hp.1], by rw [heq r]; exact hp.2, by rw [heq r]; exact hnot hb⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨hP1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP1 j
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    exact ⟨seed64 r, fun p hp5 => by rw [seed64_getLsbD_hi r p.val hp5 p.isLt,
      decide_eq_true hp.1], by rw [heq r]; exact hp.2, by rw [heq r]; exact hnot hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hp5 => by rw [seed64_getLsbD_hi r p.val hp5 p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hb⟩
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, c, true⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁) (ObsAffine.obsBit i₂)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          ObsAffine.obsBit i₂).maskWeight := rfl
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    have hchi := congrArg ObsAffine.chi h0
    exact Bool.noConfusion hchi
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
        BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val, c, true⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₂) (ObsAffine.obsBit i₃)
      have h3 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁)
        (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have := ObsAffine.maskWeight_obsBit i₃
      have hmask : (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)).mask = f.mask := by
        change (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) ^^^
          (BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val) = f.mask
        simp only [f, BitVec.xor_assoc]
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)).maskWeight := by
        simp only [ObsAffine.maskWeight, hmask]
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    have hchi := congrArg ObsAffine.chi h0
    exact Bool.noConfusion hchi
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, false, false⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁) (ObsAffine.obsBit i₂)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          ObsAffine.obsBit i₂).maskWeight := rfl
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r a.val ha a.isLt, seed64_getLsbD_hi r m.val hm m.isLt,
        Bool.xor_self] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.false_and, Bool.xor_false]
      exact hr.symm
    have hm0 := congrArg (fun x : ObsAffine => x.mask.getLsbD i₀.val) h0
    simp only [f, BitVec.getLsbD_xor, twoPow_getLsbD, decide_true,
      decide_eq_false h01, decide_eq_false h02, Bool.xor_false] at hm0
    have hz : (0 : ObsAffine).mask.getLsbD i₀.val = false := BitVec.getLsbD_zero
    rw [hz] at hm0
    exact Bool.noConfusion hm0

lemma decorationSeed11_empirical_props : EvenParityObsProps (decorationObs 1 1) :=
  obsTableCheck_sound decorationObs11_low5 obsTable_eq neTable_eq
    (show obsTableCheck obsTable = true by decide +kernel)
    (show checkNeObsEq obsTable = true by decide +kernel)
    (show checkXorZero obsTable = true by decide +kernel)
    (show checkNeTable neSeeds neTable = true by decide +kernel)
    (show checkDualCert obsTable dualRows u64Cert u65Cert = true by decide +kernel)

structure EvenParityInv extends InvCircuit where
  hobs : EvenParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 7

structure TwoSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 2)
  obs_eq : outputsOf I.c .obs = lowBits 5
  mix_card : (outputsOf I.c .mix).card = 3

lemma EvenParityObsProps.highBit_zero_obs_false {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_false {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma EvenParityObsProps.highBit_one_obs_true {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma not_const_highBit (k : Fin 64) (b : Bool) : ¬ ∀ w : u64, w.getLsbD k.val = b := by
  intro h
  have h0 := h 0#64
  have h1 := h (BitVec.twoPow 64 k.val)
  rw [BitVec.getLsbD_zero] at h0
  rw [twoPow_getLsbD k k, decide_eq_true rfl] at h1
  rw [← h0] at h1
  exact Bool.noConfusion h1

lemma not_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((!(obs w).getLsbD i.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBit_one_obs_true hx i
  have hspec := h w
  rw [hi, hhigh, Bool.not_true, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma obs_xor_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hij⟩ := hobs.hiBit_obs_eq true x i j hx
  have hspec := h w
  rw [hij, Bool.xor_self, Bool.false_and, hhigh] at hspec
  exact Bool.false_ne_true hspec

lemma const_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (c ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  cases c
  · exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa using h w
  · obtain ⟨w, hlow, hi⟩ := hobs.highBit_zero_obs_false hx i
    have hspec := h w
    rw [hi, Bool.false_and, Bool.xor_false, hlow] at hspec
    exact Bool.noConfusion hspec

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (l i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ c) ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_and_zero c x l i hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma obs_xor_obsXor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^
      (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hij⟩ := hobs.hiBit_ne_obs_and_obs_eq x l i j hx
  have hw := h w
  rw [hij, Bool.xor_self, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma obs_xor_obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l p i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ^^
      ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  by_cases hlp : l = p
  · subst hlp
    exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.xor_self] using h w
  · obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_xor_and_zero x l p i hx hlp
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false] at hw
    exact hne hw

/-- With at most one pinned bit, `w[x] ⊕ obs[i]` can still be `1` for a high bit `x` off the pins.
If the pin is high, set it and `x` to `1` with `obs[i] = 0`. A low pin `b₀` with low `i` makes
`obs[i]` the seed bit `w[i]`, so one of the seeds with set bits `{b₀}` or `{b₀, x}` works. A low pin
with high `i` is the clause `lowBit_one_highBits_one_hiObs_false`. -/
lemma EvenParityObsProps.exists_pins_xor_obs {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {S : Finset (Fin 64)} (hS : S.card ≤ 1) {x : Fin 64} (hx : 5 ≤ x.val) (hxS : x ∉ S)
    (i : Fin 64) : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD x.val ^^ (obs w).getLsbD i.val) = true := by
  by_cases hhigh : ∀ p ∈ S, 5 ≤ p.val
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert x S) i
      ((Finset.card_insert_le x S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, hhigh⟩)
    exact ⟨w, fun p hp => hw p (Finset.mem_insert_of_mem hp),
      by rw [hw x (Finset.mem_insert_self x S), hi]; rfl⟩
  push Not at hhigh
  obtain ⟨b₀, hb₀S, hb₀5⟩ := hhigh
  obtain rfl : S = {b₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hb₀S, fun p hp => Finset.card_le_one.mp hS p hp b₀ hb₀S⟩
  simp only [Finset.mem_singleton, forall_eq]
  by_cases hi5 : i.val < 5
  · have hix : i ≠ x := fun h => by subst h; omega
    by_cases hib : i = b₀
    · subst hib
      refine ⟨pinSeed {i}, pinSeed_mem (by simp), ?_⟩
      rw [hobs.low_lt5 _ _ hi5, pinSeed_not_mem (p := x) (by simpa using hix.symm),
        pinSeed_mem (p := i) (by simp)]; rfl
    · refine ⟨pinSeed {x, b₀}, pinSeed_mem (by simp), ?_⟩
      rw [hobs.low_lt5 _ _ hi5, pinSeed_mem (p := x) (by simp),
        pinSeed_not_mem (p := i) (by simp [hib, hix])]; rfl
  · obtain ⟨w, hb, hw, hi⟩ := hobs.lowBit_one_highBits_one_hiObs_false b₀ i {x} hb₀5 (by omega)
      (by simp) (by simpa using hx)
    exact ⟨w, hb, by rw [hw x (by simp), hi]; rfl⟩

lemma and_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i x : Fin 64) (hx : 5 ≤ x.val) (Y₁ Y₂ : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val && Y₁ w) ^^ ((obs w).getLsbD i.val && Y₂ w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hl, hi⟩ := hobs.highBits_one_obs_zero_zero {x} l i (by simp) (by simpa using hx)
  have hw := h w
  rw [hl, hi, Bool.false_and, Bool.false_and, Bool.xor_false, hhigh x (by simp)] at hw
  exact Bool.noConfusion hw

lemma affine1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i 0 0 c hx
  apply hw
  rw [h w]
  exact (by decide : ∀ a b e : Bool, (a ^^ e) = (a ^^ b ^^ b ^^ e)) _ _ _

lemma affine2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j 0 0 c hx
  apply hw
  rw [h w]
  exact (by decide : ∀ a b d e : Bool, (a ^^ b ^^ e) = (a ^^ b ^^ d ^^ d ^^ e)) _ _ _ _

lemma affine3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i j l c hx
  exact hw (h w)

lemma affine4_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l p x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^
        (obs w).getLsbD l.val ^^ (obs w).getLsbD p.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j l p c hx
  exact hw (h w)

lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i a m : Fin 64) (ham : a ≠ m)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hLoHi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
      (∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := by
    intro lo hi hlo hhi h'
    by_cases hio : i = lo
    · subst hio
      have hw := h' (BitVec.twoPow 64 hi.val)
      rw [hobs.low_lt5 _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
        (by simpa using hhi) hio
      have hw := h' w
      rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hobs.low_lt5 _ _ hlo] at hw
      exact hne hw
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hi⟩ := hobs.highPair_flip false ha5 hm5 i
      have hw := h w
      rw [hi, hwa, hwm] at hw
      exact Bool.noConfusion hw
    · exact hLoHi m a (by omega) ha5 fun w => by rw [h w, Bool.xor_comm]
  · by_cases hm5 : 5 ≤ m.val
    · exact hLoHi a m (by omega) hm5 h
    · by_cases hi5 : i.val < 5
      · exact highBit_ne_boolBin_bits (a := a) (b := i) (m := m)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 m.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD m a, twoPow_getLsbD m m,
                decide_eq_false ham, decide_eq_true rfl] at hw; exact Bool.noConfusion hw)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 a.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD a a, twoPow_getLsbD a m,
                decide_eq_true rfl, decide_eq_false ham.symm] at hw; exact Bool.noConfusion hw)
          true (fun w => by rw [← hobs.low_lt5 _ _ hi5, h w]; rfl)
      · have hia : i ≠ a := fun h' => hi5 (h' ▸ by omega)
        have him : i ≠ m := fun h' => hi5 (h' ▸ by omega)
        obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits ⟨5, by decide⟩ ⟨5, by decide⟩
          i a m le_rfl le_rfl hia him ham
        apply hw
        rw [Bool.xor_self, hobs.low_lt5 _ _ (by omega : a.val < 5),
          hobs.low_lt5 _ _ (by omega : m.val < 5), h w]
        exact (by decide : ∀ x y : Bool, false = ((x ^^ y) ^^ x ^^ y)) _ _

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l a m : Fin 64) (ham : a ≠ m) (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val && Y w) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro h
  obtain ⟨w, hne, hl⟩ := hobs.highBits_ne_obs_false a m l ha hm ham
  have hw := h w
  rw [hl, Bool.false_and] at hw
  exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)

/-! ### Case 1: Pure-obs high bit (`5 ≤ k.val`) is impossible for `c.size ≤ 3` -/

inductive ObsDepth1 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (b : Bool) : (∀ w, f w = b) → ObsDepth1 obs f
  | xor2 (i j : Fin 64) : (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) → ObsDepth1 obs f
  | and2 (i j : Fin 64) : (∀ w, f w = ((obs w).getLsbD i.val && (obs w).getLsbD j.val)) → ObsDepth1 obs f

lemma obsGate0_shape (I : EvenParityInv) {r₀ : Fin I.c.size} (hr₀ : r₀.val = 0)
    (hng : (wireClass I.c (.gate r₀)).hasGuess = false) :
    ObsDepth1 I.obs (fun w => I.tr w (.gate r₀)) := by
  by_cases hc : wireClass I.c (.gate r₀) = .const
  · exact .const (I.tr 0#64 (.gate r₀)) fun w =>
      trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64)
  obtain ⟨G⟩ := binGate_of_nonconst I.c r₀ hc
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng)
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r₀) → (wireClass I.c u).hasGuess = false →
      ∃ i : Fin 64, u = .input (Fin.castAdd _ i) := fun u hult hu =>
    (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, _⟩ => by
      have : k.val < r₀.val := hult k hk; omega
  obtain ⟨i, hi⟩ := hleaf G.lhs G.lhs_lt hl
  obtain ⟨j, hj⟩ := hleaf G.rhs G.rhs_lt hr
  cases his : G.isXor
  · exact .and2 i j fun w => by
      rw [InvCircuit.tr, G.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr,
        I.tr_obs, I.tr_obs]
  · exact .xor2 i j fun w => by
      rw [InvCircuit.tr, G.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr,
        I.tr_obs, I.tr_obs]

lemma obsDepth1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) {f : u64 → Bool} (hf : ObsDepth1 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = f w) : False := by
  cases hf with
  | const b hb => exact not_const_highBit k b fun w => (h w).trans (hb w)
  | xor2 i j hij =>
    exact affine2_ne_highBit hobs i j k false hk fun w => by
      rw [h w, hij w, Bool.xor_false]
  | and2 i j hij =>
    exact hobs.obs_and_ne_highBit i k hk (fun w => (obs w).getLsbD j.val) fun w =>
      ((h w).trans (hij w)).symm

/-- Kill `w[k] = boolBin isXor (f w) (g w)` when `f` is a depth-1 gate and `g` is a depth-1 gate or obs input. -/
lemma obsDepth1_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : (∃ i : Fin 64, ∀ w, f w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs f)
    (hg : (∃ i : Fin 64, ∀ w, g w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs g)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (f w) (g w)) : False := by
  have hAnd : ∀ {u v : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, u w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs u) →
      (∀ w : u64, w.getLsbD k.val = (u w && v w)) →
      (∀ w, u w = true) ∨ False := by
    intro u v hu huv
    rcases hu with ⟨i, hi⟩ | hD
    · exact Or.inr (hobs.obs_and_ne_highBit i k hk v fun w => by rw [huv w, hi w])
    · cases hD with
      | const b hb =>
        cases b
        · exact Or.inr (not_const_highBit k false fun w => by rw [huv w, hb w, Bool.false_and])
        · exact Or.inl hb
      | xor2 i j hij =>
        exact Or.inr (obs_xor_obs_and_ne_highBit hobs i j k hk v fun w => by
          rw [huv w, hij w])
      | and2 i j hij =>
        exact Or.inr (hobs.obs_and_ne_highBit i k hk
          (fun w => (obs w).getLsbD j.val && v w) fun w => by rw [huv w, hij w, Bool.and_assoc])
  cases isXor
  · rcases hAnd hf (fun w => by simpa [boolBin_false] using h w) with hf1 | hF
    · rcases hg with ⟨i, hi⟩ | hD
      · exact affine1_ne_highBit hobs i k false hk fun w => by
          rw [h w, boolBin_false, hf1 w, Bool.true_and, hi w, Bool.xor_false]
      · exact obsDepth1_ne_highBit hobs hk hD fun w => by
          rw [h w, boolBin_false, hf1 w, Bool.true_and]
    · exact hF
  · rcases hf with ⟨i, hi⟩ | hfD <;> rcases hg with ⟨j, hj⟩ | hgD
    · exact affine2_ne_highBit hobs i j k false hk fun w => by
        rw [h w, boolBin_true, hi w, hj w, Bool.xor_false]
    · cases hgD with
      | const b hb =>
        exact affine1_ne_highBit hobs i k b hk fun w => by
          rw [h w, boolBin_true, hi w, hb w]
      | xor2 p q hpq =>
        exact affine3_ne_highBit hobs i p q k false hk fun w => by
          rw [h w, boolBin_true, hi w, hpq w]; simp only [Bool.xor_assoc, Bool.xor_false]
      | and2 p q hpq =>
        exact obs_xor_and_ne_highBit hobs false i p k hk
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [h w, boolBin_true, hi w, hpq w, Bool.xor_false]
    · cases hfD with
      | const b hb =>
        exact affine1_ne_highBit hobs j k b hk fun w => by
          rw [h w, boolBin_true, hb w, hj w, Bool.xor_comm]
      | xor2 p q hpq =>
        exact affine3_ne_highBit hobs p q j k false hk fun w => by
          rw [h w, boolBin_true, hpq w, hj w, Bool.xor_false]
      | and2 p q hpq =>
        exact obs_xor_and_ne_highBit hobs false j p k hk
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [h w, boolBin_true, hpq w, hj w, Bool.xor_false, Bool.xor_comm]
    · cases hfD with
      | const b₁ hb₁ =>
        cases hgD with
        | const b₂ hb₂ =>
          exact not_const_highBit k (b₁ ^^ b₂) fun w => by
            rw [h w, boolBin_true, hb₁ w, hb₂ w]
        | xor2 p q hpq =>
          exact affine2_ne_highBit hobs p q k b₁ hk fun w => by
            rw [h w, boolBin_true, hb₁ w, hpq w, Bool.xor_comm]
        | and2 p q hpq =>
          exact const_xor_and_ne_highBit hobs b₁ p k hk
            (fun w => (obs w).getLsbD q.val) fun w => by rw [h w, boolBin_true, hb₁ w, hpq w]
      | xor2 i j hij =>
        cases hgD with
        | const b₂ hb₂ =>
          exact affine2_ne_highBit hobs i j k b₂ hk fun w => by
            rw [h w, boolBin_true, hij w, hb₂ w]
        | xor2 p q hpq =>
          exact affine4_ne_highBit hobs i j p q k false hk fun w => by
            rw [h w, boolBin_true, hij w, hpq w]; simp only [Bool.xor_assoc, Bool.xor_false]
        | and2 p q hpq =>
          exact obs_xor_obs_xor_and_ne_highBit hobs i j p k hk
            (fun w => (obs w).getLsbD q.val) fun w => by rw [h w, boolBin_true, hij w, hpq w]
      | and2 i j hij =>
        cases hgD with
        | const b₂ hb₂ =>
          exact const_xor_and_ne_highBit hobs b₂ i k hk
            (fun w => (obs w).getLsbD j.val) fun w => by
              rw [h w, boolBin_true, hij w, hb₂ w, Bool.xor_comm]
        | xor2 p q hpq =>
          exact obs_xor_obs_xor_and_ne_highBit hobs p q i k hk
            (fun w => (obs w).getLsbD j.val) fun w => by
              rw [h w, boolBin_true, hij w, hpq w, Bool.xor_comm]
        | and2 p q hpq =>
          exact and_xor_and_ne_highBit hobs i p k hk
            (fun w => (obs w).getLsbD j.val) (fun w => (obs w).getLsbD q.val) fun w => by
              rw [h w, boolBin_true, hij w, hpq w]

/-- Every depth-≤2 pure-obs gate (in a circuit of size ≤ 3) falls into one of these shapes. -/
inductive ObsDepth2 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (b : Bool) : (∀ w, f w = b) → ObsDepth2 obs f
  | bit (i : Fin 64) (c : Bool) : (∀ w, f w = ((obs w).getLsbD i.val ^^ c)) → ObsDepth2 obs f
  | xor2 (i j : Fin 64) (c : Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c)) → ObsDepth2 obs f
  | xor3 (i j l : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val)) →
      ObsDepth2 obs f
  | andBit (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val && Y w)) → ObsDepth2 obs f
  | andXor (i j : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) → ObsDepth2 obs f
  | xorBitAnd (l i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f
  | xorConstAnd (c : Bool) (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (c ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f

lemma obsDepth2_of_input_bin {obs : u64 → u64} (isXor : Bool) (i : Fin 64) {g : u64 → Bool}
    (hg : ObsDepth1 obs g) :
    ObsDepth2 obs (fun w => boolBin isXor ((obs w).getLsbD i.val) (g w)) := by
  cases isXor
  · exact .andBit i g fun w => rfl
  · cases hg with
    | const b hb => exact .bit i b fun w => by rw [boolBin_true, hb w]
    | xor2 p q hpq => exact .xor3 i p q fun w => by rw [boolBin_true, hpq w, Bool.xor_assoc]
    | and2 p q hpq =>
      exact .xorBitAnd i p (fun w => (obs w).getLsbD q.val) fun w => by
        rw [boolBin_true, hpq w]

lemma obsDepth2_of_depth1 {obs : u64 → u64} {f : u64 → Bool} (hf : ObsDepth1 obs f) :
    ObsDepth2 obs f := by
  cases hf with
  | const b hb => exact .const b hb
  | xor2 i j hij => exact .xor2 i j false fun w => by rw [hij w, Bool.xor_false]
  | and2 i j hij => exact .andBit i (fun w => (obs w).getLsbD j.val) hij

lemma obsDepth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) {f : u64 → Bool} (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = f w) : False := by
  cases hf with
  | const b hb => exact not_const_highBit k b fun w => (h w).trans (hb w)
  | bit i c hc => exact affine1_ne_highBit hobs i k c hk fun w => (h w).trans (hc w)
  | xor2 i j c hc => exact affine2_ne_highBit hobs i j k c hk fun w => (h w).trans (hc w)
  | xor3 i j l hl =>
    exact affine3_ne_highBit hobs i j l k false hk fun w => by
      rw [h w, hl w, Bool.xor_false]
  | andBit i Y hY => exact hobs.obs_and_ne_highBit i k hk Y fun w => ((h w).trans (hY w)).symm
  | andXor i j Y hY =>
    exact obs_xor_obs_and_ne_highBit hobs i j k hk Y fun w => ((h w).trans (hY w)).symm
  | xorBitAnd l i Y hY =>
    exact obs_xor_and_ne_highBit hobs false l i k hk Y fun w => by rw [h w, hY w, Bool.xor_false]
  | xorConstAnd c i Y hY =>
    exact const_xor_and_ne_highBit hobs c i k hk Y fun w => ((h w).trans (hY w)).symm

/-- Kill `w[k] = boolBin isXor ((obs w)[p]) (f w)` when `f` has `ObsDepth2`. -/
lemma obs_bin_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) (p : Fin 64) {f : u64 → Bool}
    (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor ((obs w).getLsbD p.val) (f w)) : False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit p k hk f fun w => (h w).symm
  · cases hf with
    | const b hb =>
      exact affine1_ne_highBit hobs p k b hk fun w => by rw [h w, boolBin_true, hb w]
    | bit i c hc =>
      exact affine2_ne_highBit hobs p i k c hk fun w => by
        rw [h w, boolBin_true, hc w, Bool.xor_assoc]
    | xor2 i j c hc =>
      exact affine3_ne_highBit hobs p i j k c hk fun w => by
        rw [h w, boolBin_true, hc w]; simp only [Bool.xor_assoc]
    | xor3 i j l hl =>
      exact affine4_ne_highBit hobs p i j l k false hk fun w => by
        rw [h w, boolBin_true, hl w]; simp only [Bool.xor_assoc, Bool.xor_false]
    | andBit i Y hY =>
      exact obs_xor_and_ne_highBit hobs false p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_false]
    | andXor i j Y hY =>
      exact obs_xor_obsXor_and_ne_highBit hobs p i j k hk Y fun w => by
        rw [h w, boolBin_true, hY w]
    | xorBitAnd l i Y hY =>
      exact obs_xor_obs_xor_and_ne_highBit hobs p l i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_assoc]
    | xorConstAnd c i Y hY =>
      exact obs_xor_and_ne_highBit hobs c p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w]; simp only [Bool.xor_assoc]

/-- Kill `w[k] = boolBin isXor (g0 w) (g1 w)` where `g1` is built from `g0` and obs inputs. -/
lemma obs_gate0_bin_gate1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {g0 g1 : u64 → Bool}
    (hg0 : ObsDepth1 obs g0)
    (hg1 : ObsDepth1 obs g1 ∨ ∃ (isXor₁ : Bool) (p : Fin 64),
      ∀ w, g1 w = boolBin isXor₁ ((obs w).getLsbD p.val) (g0 w))
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (g0 w) (g1 w)) : False := by
  rcases hg1 with hg1D | ⟨isXor₁, p, hg1E⟩
  · exact obsDepth1_bin_ne_highBit hobs hk isXor (Or.inr hg0) (Or.inr hg1D) h
  · cases isXor
    · cases hg0 with
      | const b hb =>
        cases b
        · exact not_const_highBit k false fun w => by rw [h w, boolBin_false, hb w, Bool.false_and]
        · exact obsDepth2_ne_highBit hobs hk (obsDepth2_of_input_bin isXor₁ p (.const true hb))
            fun w => by rw [h w, boolBin_false, hb w, Bool.true_and, hg1E w, hb w]
      | xor2 i j hij =>
        exact obs_xor_obs_and_ne_highBit hobs i j k hk g1 fun w => by
          rw [h w, boolBin_false, hij w]
      | and2 i j hij =>
        exact hobs.obs_and_ne_highBit i k hk
          (fun w => (obs w).getLsbD j.val && g1 w) fun w => by
            rw [h w, boolBin_false, hij w, Bool.and_assoc]
    · cases isXor₁
      · have hsimp : ∀ w, w.getLsbD k.val = ((!(obs w).getLsbD p.val) && g0 w) := fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_false]
          exact (by decide : ∀ a b : Bool, (a ^^ (b && a)) = ((!b) && a)) _ _
        exact not_obs_and_ne_highBit hobs p k hk g0 fun w => (hsimp w).symm
      · exact affine1_ne_highBit hobs p k false hk fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_true, Bool.xor_false]
          exact (by decide : ∀ a b : Bool, (a ^^ (b ^^ a)) = b) _ _

/-- Case 1: No circuit of size ≤ 3 can output a high seed bit `w[k]` (`5 ≤ k`) purely from `obs`. -/
lemma high_obs_output_impossible (I : EvenParityInv) {k : Fin 64}
    (hk : k ∈ outputsOf I.c .obs) (hk5 : 5 ≤ k.val) : False := by
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exact affine1_ne_highBit I.hobs i k false hk5 fun w => by
      rw [← I.tr_output w k, hi, I.tr_obs, Bool.xor_false]
  · have := mem_outputsOf.mp hk; rw [hj, wireClass_natAdd] at this; simp at this
  · have hrO : r ∈ gatesOf I.c .obs := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
    have hr3 : r.val < 3 := lt_of_lt_of_le r.isLt I.hsize
    have hng_r : (wireClass I.c (.gate r)).hasGuess = false := by rw [mem_gatesOf.mp hrO]
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
    · exact obsDepth1_ne_highBit I.hobs hk5 (obsGate0_shape I hr0 hng_r)
        fun w => (I.tr_gate_of_output hr w).symm
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (∃ i : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD i.val) ∨
          ObsDepth1 I.obs (fun w => I.tr w u) := fun u hult hu => by
        rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
        · have hj0 : j.val = 0 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          exact Or.inr (obsGate0_shape I hj0 hjng)
      exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
        (harg G.lhs G.lhs_lt hl) (harg G.rhs G.rhs_lt hr')
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      let r₀ : Fin I.c.size := ⟨0, by omega⟩
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hgate1_shape : (wireClass I.c (.gate r₁)).hasGuess = false →
          ObsDepth1 I.obs (fun w => I.tr w (.gate r₁)) ∨
          ((wireClass I.c (.gate r₀)).hasGuess = false ∧
            ∃ (isXor₁ : Bool) (p : Fin 64),
              ∀ w, I.tr w (.gate r₁) = boolBin isXor₁ ((I.obs w).getLsbD p.val) (I.tr w (.gate r₀))) := by
        intro h1ng
        by_cases hc1 : wireClass I.c (.gate r₁) = .const
        · exact Or.inl (.const (I.tr 0#64 (.gate r₁)) fun w =>
            trace_const_of_empty_support I.c _ hc1 (I.env w) (I.env 0#64))
        obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ hc1
        have ⟨hl₁, hr₁⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasGuess G₁.wireClass_eq.symm).trans h1ng)
        have hchild1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ j, u = .gate j → j < r₁) → (wireClass I.c u).hasGuess = false →
            (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
            (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) := fun u hult hu => by
          rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
          · exact Or.inl h
          · have hjeq : j = r₀ := Fin.ext (by have : j.val < r₁.val := hult j rfl; simp [r₀, r₁] at this ⊢; omega)
            subst hjeq
            exact Or.inr ⟨rfl, by rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]⟩
        rcases hchild1 G₁.lhs G₁.lhs_lt hl₁ with ⟨i, hi⟩ | ⟨hL0, h0ng⟩ <;>
          rcases hchild1 G₁.rhs G₁.rhs_lt hr₁ with ⟨j, hj⟩ | ⟨hR0, h0ng'⟩
        · left
          cases his : G₁.isXor
          · exact .and2 i j fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr,
                ← InvCircuit.tr, I.tr_obs, I.tr_obs]
          · exact .xor2 i j fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr,
                ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        · exact Or.inr ⟨h0ng', G₁.isXor, i, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hi, hR0, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs]⟩
        · exact Or.inr ⟨h0ng, G₁.isXor, j, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hL0, hj, boolBin_comm, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs]⟩
        · left
          cases his : G₁.isXor
          · have heq : (fun w => I.tr w (.gate r₁)) = (fun w => I.tr w (.gate r₀)) := funext fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_false, Bool.and_self]
            rw [heq]; exact obsGate0_shape I rfl h0ng
          · exact .const false fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_true, Bool.xor_self]
      have hchild2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
          (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) ∨
          (u = .gate r₁ ∧ (wireClass I.c (.gate r₁)).hasGuess = false) := fun u hult hu => by
        rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
        · exact Or.inl h
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · have : j = r₀ := Fin.ext hj0; subst this; exact Or.inr (Or.inl ⟨rfl, hjng⟩)
          · have : j = r₁ := Fin.ext hj1; subst this; exact Or.inr (Or.inr ⟨rfl, hjng⟩)
      have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
      have hObsGate1 : ∀ (p : Fin 64), (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor ((I.obs w).getLsbD p.val) (I.tr w (.gate r₁))) →
          False := fun p h1ng hp => by
        rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
        · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p (obsDepth2_of_depth1 h1D) hp
        · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p
            (obsDepth2_of_input_bin isXor₁ q (obsGate0_shape I rfl h0ng))
            fun w => by rw [hp w, hq w]
      have hG0G1 : (wireClass I.c (.gate r₀)).hasGuess = false →
          (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor (I.tr w (.gate r₀)) (I.tr w (.gate r₁))) →
          False := fun h0ng h1ng h01 => by
        rcases hgate1_shape h1ng with h1D | ⟨_, isXor₁, q, hq⟩
        · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (obsGate0_shape I rfl h0ng)
            (Or.inl h1D) h01
        · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (obsGate0_shape I rfl h0ng)
            (Or.inr ⟨isXor₁, q, hq⟩) h01
      rcases hchild2 G.lhs G.lhs_lt hl with ⟨p, hL⟩ | ⟨hL, h0ng⟩ | ⟨hL, h1ng⟩ <;>
        rcases hchild2 G.rhs G.rhs_lt hr' with ⟨q, hR⟩ | ⟨hR, h0ng'⟩ | ⟨hR, h1ng'⟩
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inl ⟨p, fun w => by rw [hL, I.tr_obs]⟩) (Or.inl ⟨q, fun w => by rw [hR, I.tr_obs]⟩) hval
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inl ⟨p, fun w => by rw [hL, I.tr_obs]⟩)
          (Or.inr (hR ▸ obsGate0_shape I rfl h0ng')) hval
      · exact hObsGate1 p h1ng' fun w => by rw [hval w, hL, hR, I.tr_obs]
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inr (hL ▸ obsGate0_shape I rfl h0ng))
          (Or.inl ⟨q, fun w => by rw [hR, I.tr_obs]⟩) hval
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inr (hL ▸ obsGate0_shape I rfl h0ng))
          (Or.inr (hR ▸ obsGate0_shape I rfl h0ng')) hval
      · exact hG0G1 h0ng h1ng' fun w => by rw [hval w, hL, hR]
      · exact hObsGate1 q h1ng fun w => by rw [hval w, hL, hR, boolBin_comm, I.tr_obs]
      · exact hG0G1 h0ng' h1ng fun w => by rw [hval w, hL, hR, boolBin_comm]
      · cases his : G.isXor
        · rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
          · exact obsDepth2_ne_highBit I.hobs hk5 (obsDepth2_of_depth1 h1D) fun w => by
              rw [hval w, his, hL, hR, boolBin_false, Bool.and_self]
          · exact obsDepth2_ne_highBit I.hobs hk5
              (obsDepth2_of_input_bin isXor₁ q (obsGate0_shape I rfl h0ng)) fun w => by
                rw [hval w, his, hL, hR, boolBin_false, Bool.and_self, hq w]
        · exact not_const_highBit k false fun w => by
            rw [hval w, his, hL, hR, boolBin_true, Bool.xor_self]

lemma classify_circuit (I : EvenParityInv) :
    Covered I.toInvCircuit ∨ OneSlack I.toInvCircuit ∨ TwoSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk =>
    mem_lowBits.mpr (by
      by_contra hlt
      exact high_obs_output_impossible I hk (by omega))
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hmixLe3 : (outputsOf I.c .mix).card ≤ 3 := by omega
  by_cases h58 : (outputsOf I.c .guess).card = 58
  · exact Or.inl ⟨by rw [h58] at hcap ⊢; exact le_antisymm hle hcap, hobsSub5, by omega⟩
  · by_cases h57 : (outputsOf I.c .guess).card = 57
    · exact Or.inr (Or.inl ⟨by rw [h57]; exact hle, hobsSub5, by omega⟩)
    · have h56 : (outputsOf I.c .guess).card = 56 := by omega
      exact Or.inr (Or.inr ⟨by rw [h56]; exact hle,
        Finset.eq_of_subset_of_card_le hobsSub5 (by omega), by omega⟩)

/-- Kill `I.tr w (.gate r') = (w[a] ^^ w[m])` when `r'` is a pure-obs gate in a cone of ≤ 2 `.obs`/`.const` gates. -/
lemma obsGate_le2_ne_xor_highSeedBits (I : EvenParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true, decide_eq_false ham.symm,
      Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hbitConst : ∀ (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, ((I.obs w).getLsbD p.val ^^ b) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro p b h
    obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip b ha hm p
    have hw := h w
    rw [hwa, hwm, Bool.xor_self, hp] at hw
    cases b <;> simp at hw
  have hxorBitAnd : ∀ (l i : Fin 64) (Y : u64 → Bool),
      ¬ ∀ w : u64, ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val && Y w)) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro l i Y h
    by_cases hli : l = i
    · subst hli
      exact obs_and_ne_xor_highBits I.hobs l a m ham ha hm (fun w => !(Y w)) fun w => by
        rw [← h w]
        exact (by decide : ∀ x y : Bool, (x && !y) = (x ^^ (x && y))) _ _
    · obtain ⟨w, hlow, hl, hi⟩ := I.hobs.highBits_zero_obs_true_false {a, m} l i
        Finset.card_le_two
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha
                        · rw [Finset.mem_singleton.mp hp]; exact hm) hli
      have hw := h w
      rw [hl, hi, Bool.false_and, Bool.xor_false,
        hlow a (Finset.mem_insert_self a {m}),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), Bool.xor_self] at hw
      exact Bool.noConfusion hw
  have hxor3 : ∀ (i j l : Fin 64),
      ¬ ∀ w : u64, ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val ^^ (I.obs w).getLsbD l.val) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro i j l h
    by_cases hij : i = j
    · subst hij
      exact hbitConst l false fun w => by simpa [Bool.xor_self] using h w
    by_cases hil : i = l
    · subst hil
      exact hbitConst j false fun w => by
        have hw := h w
        rw [Bool.xor_comm ((I.obs w).getLsbD i.val), Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false] at hw
        simpa using hw
    by_cases hjl : j = l
    · subst hjl
      exact hbitConst i false fun w => by
        have hw := h w
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hw
        simpa using hw
    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m i j l ha hm hij hil hjl
    exact hw (h w).symm
  have hprev_le1 : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r')).card ≤ 1 := by
    have hrU : r' ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr'O
    have hssub := Finset.card_lt_card
      ((Finset.filter_ssubset (p := fun s => s < r')).mpr ⟨r', hrU, lt_irrefl r'⟩)
    have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
    omega
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
      (∃ i : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD i.val) ∨
      ObsDepth1 I.obs (fun w => I.tr w u) := by
    intro u hult hu
    rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨s, rfl, hsG⟩
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    · right
      have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
        Finset.mem_filter.mpr ⟨hsG, hult s rfl⟩
      by_cases hsc : wireClass I.c (.gate s) = .const
      · exact .const (I.tr 0#64 (.gate s)) fun w =>
          trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
      obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
      have hsng : (wireClass I.c (.gate s)).hasGuess = false := by
        rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
      have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess Gs.wireClass_eq.symm).trans hsng)
      have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, v = .gate j → j < s) → (wireClass I.c v).hasGuess = false →
          ∃ i : Fin 64, v = .input (Fin.castAdd _ i) := fun v hvlt hv =>
        (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
          have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
            Finset.mem_filter.mpr ⟨hjG, lt_trans (hvlt j hj) (hult s rfl)⟩
          exact lt_irrefl _ ((Finset.card_le_one.mp hprev_le1 j hjF s hsF) ▸ hvlt j hj)
      obtain ⟨i, hi⟩ := hsub Gs.lhs Gs.lhs_lt hl
      obtain ⟨j, hj⟩ := hsub Gs.rhs Gs.rhs_lt hr
      cases his : Gs.isXor
      · exact .and2 i j fun w => by
          rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr,
            ← InvCircuit.tr, I.tr_obs, I.tr_obs]
      · exact .xor2 i j fun w => by
          rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr,
            ← InvCircuit.tr, I.tr_obs, I.tr_obs]
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
  have hbin : ∀ w : u64, boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (G.trace_eq (I.env w)).symm.trans (hval w)
  have hkillOne : ∀ {f : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, f w = (I.obs w).getLsbD i.val) ∨ ObsDepth1 I.obs f) →
      (∀ w, f w = (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := by
    intro f hf heq
    rcases hf with ⟨i, hi⟩ | hD
    · exact hbitConst i false fun w => by simpa [hi w] using heq w
    · cases hD with
      | const b hb => exact hnotConst b fun w => (hb w).symm.trans (heq w)
      | xor2 i j hij =>
        exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i j a m ha hm ham fun w =>
          (hij w).symm.trans (heq w)
      | and2 i j hij =>
        exact obs_and_ne_xor_highBits I.hobs i a m ham ha hm
          (fun w => (I.obs w).getLsbD j.val) fun w => (hij w).symm.trans (heq w)
  have hkillInput : ∀ (p : Fin 64) {f : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, f w = (I.obs w).getLsbD i.val) ∨ ObsDepth1 I.obs f) →
      (∀ w, boolBin G.isXor ((I.obs w).getLsbD p.val) (f w) =
        (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := by
    intro p f hf heq
    cases his : G.isXor
    · exact obs_and_ne_xor_highBits I.hobs p a m ham ha hm f fun w => by
        simpa [his, boolBin_false] using heq w
    · rcases hf with ⟨q, hq⟩ | hD
      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
          simpa [his, boolBin_true, hq w] using heq w
      · cases hD with
        | const b hb =>
          exact hbitConst p b fun w => by
            simpa [his, boolBin_true, hb w] using heq w
        | xor2 i j hij =>
          exact hxor3 p i j fun w => by
            have hw := heq w
            rw [his, boolBin_true, hij w] at hw
            rw [Bool.xor_assoc]; exact hw
        | and2 i j hij =>
          exact hxorBitAnd p i (fun w => (I.obs w).getLsbD j.val) fun w => by
            simpa [his, boolBin_true, hij w] using heq w
  rcases wire_cases_guessFree hl with ⟨p, hL⟩ | ⟨s, hL, hsG⟩
  · exact hkillInput p (hleaf G.rhs G.rhs_lt hr) fun w => by
      simpa [hL, I.tr_obs] using hbin w
  rcases wire_cases_guessFree hr with ⟨q, hR⟩ | ⟨s', hR, hs'G⟩
  · exact hkillInput q (hleaf G.lhs G.lhs_lt hl) fun w => by
      rw [boolBin_comm]; simpa [hR, I.tr_obs] using hbin w
  have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
    Finset.mem_filter.mpr ⟨hsG, G.lhs_lt s hL⟩
  have hs'F : s' ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
    Finset.mem_filter.mpr ⟨hs'G, G.rhs_lt s' hR⟩
  obtain rfl : s = s' := Finset.card_le_one.mp hprev_le1 s hsF s' hs'F
  cases his : G.isXor
  · exact hkillOne (hleaf G.lhs G.lhs_lt hl) fun w => by
      simpa [his, hL, hR, boolBin_false, Bool.and_self] using hbin w
  · exact hnotConst false fun w => by
      simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hbin w

/-! ### Case 2a: Covered (`O_g = 58`, `O_o + O_m = 6`, `rs.prod = 2 ^ 58`) -/

lemma covered_impossible (I : EvenParityInv) (h : Covered I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hobsSub5 := h.obs_sub
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have h_mix_output_pos : 1 ≤ (outputsOf I.c .mix).card := by omega
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (h_mix_output_pos.trans hmixle)
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have hcov : (gatesOf I.c .guess).card = 0 →
      ∀ j : Fin (digitWidth I.rs),
        ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun hGg j => by
    have huniv : guessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_guessInIndices I.c hinj hGg, hguessD, Fintype.card_fin])
    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  have hNotObsHigh_of_obs5 : (outputsOf I.c .obs).card = 5 →
      ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val := fun h5 k hk => by
    have heq : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
    rw [heq, mem_lowBits] at hk; omega
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    dsimp only at huObs huGuess
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
        obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
          rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j, rfl⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
        obtain ⟨m, hmS, hm⟩ := hcov hGg j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits I.hobs i a m ham fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs]
        by_cases hGc : (gatesOf I.c .const).card = 0
        · have hGg_le2 : (gatesOf I.c .guess).card ≤ 2 := by omega
          obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
            h.prod_eq (Finset.card_eq_zero.mp hGc) 2 hGg_le2 (by omega) uGuess huGuess
          by_cases hAllHigh : 5 ≤ a.val ∧ ∀ k ∈ S, 5 ≤ k.val
          · exact I.hobs.obs_bin_zeroOnLow_ne_highBit hAllHigh.1 isXor (fun w => I.tr w uGuess)
              S hScard hAllHigh.2 hZ hval
          · -- At least one bit in `insert a S` is < 5, so `(outputsOf .obs).card < 5`, forcing
            -- `(outputsOf .obs).card = 4`, `(outputsOf .mix).card = 2`, `(gatesOf .mix).card = 2`,
            -- `(gatesOf .guess).card = 1`, `(gatesOf .obs).card = 0`.
            have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
              by_contra hge5
              have h5 := hNotObsHigh_of_obs5 (by omega)
              apply hAllHigh
              refine ⟨h5 a haO, fun k hk => h5 k (fun h => by
                have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)⟩
            have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
            have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
            have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
            have hSo4 : (outputsOf I.c .obs).card = 4 := by omega
            have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
            -- Exactly one bit `b₀ < 5` is outside `outputsOf .obs`!
            have huniqLow : ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
                x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y := fun x y hx hy hxO hyO => by
              by_contra hxy
              have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hx
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hy
                · exact hobsSub5 hk
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
                Finset.card_insert_of_notMem hyO, h5card] at hcard
              omega
            have haNotS : a ∉ S := fun haS => by
              have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
            by_cases ha5 : 5 ≤ a.val
            · -- `a ≥ 5`, so some unique `b₀ ∈ S` has `b₀ < 5`, and all other `k ∈ S` have `5 ≤ k`!
              have hS_ex : ∃ b₀ ∈ S, b₀.val < 5 := by
                by_contra hno; push Not at hno; exact hAllHigh ⟨ha5, hno⟩
              obtain ⟨b₀, hb₀S, hb₀5⟩ := hS_ex
              have hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val := fun p hp => by
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact ha5
                · obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
                  by_contra hlt
                  exact hpne (huniqLow p b₀ (by omega) hb₀5
                    (fun h => by have := (mem_outputsOf.mp (hSsub hpS)).symm.trans (mem_outputsOf.mp h); simp at this)
                    (fun h => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h); simp at this))
              cases isXor
              · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
              · by_cases hi5 : i.val < 5
                · by_cases hib : i = b₀
                  · subst hib
                    have hw := hval (BitVec.twoPow 64 a.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD a a, twoPow_getLsbD a i, decide_eq_true rfl,
                      decide_eq_false (fun heq => by subst heq; omega)] at hw
                    exact Bool.noConfusion hw
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false]
                      intro heq; subst heq
                      exact hib (huniqLow k b₀ hi5 hb₀5
                        (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
                        (fun h => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h); simp at this))
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD i i, twoPow_getLsbD i a, decide_eq_true rfl,
                      decide_eq_false (fun heq => by subst heq; omega)] at hw
                    exact Bool.noConfusion hw
                · have hcard' : (insert a (S.erase b₀)).card ≤ 4 := by
                    have h1 := Finset.card_insert_le a (S.erase b₀)
                    have h2 := Finset.card_erase_lt_of_mem hb₀S
                    omega
                  obtain ⟨w, hwb₀, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true b₀ i
                    (insert a (S.erase b₀)) hb₀5 (by omega) hcard' hrestHigh
                  have hZ0 : I.tr w uGuess = false := hZ w fun k hk => by
                    by_cases hkb : k = b₀
                    · exact hkb ▸ hwb₀
                    · exact hwhi k (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkb, hk⟩))
                  have hw := hval w
                  rw [boolBin_true, hZ0, hiT, hwhi a (Finset.mem_insert_self a _)] at hw
                  exact Bool.noConfusion hw
            · -- `a < 5`, so `a` is the unique low bit outside `outputsOf .obs`, hence all `k ∈ S` have `5 ≤ k`!
              have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk => by
                by_contra hlt
                exact haNotS (huniqLow a k (by omega) (by omega) haO
                  (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this) ▸ hk)
              cases isXor
              · by_cases hia : i = a
                · subst hia
                  have hw := hval (BitVec.twoPow 64 i.val)
                  have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                    rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
                  rw [boolBin_false, hZ0, Bool.and_false, twoPow_getLsbD i i, decide_eq_true rfl] at hw
                  exact Bool.noConfusion hw
                · by_cases hi5 : i.val < 5
                  · exact highBit_ne_bit_and hia (fun w => I.tr w uGuess) fun w => by
                      have hw := hval w
                      rw [boolBin_false, I.hobs.low_lt5 w i.val hi5] at hw
                      exact hw
                  · obtain ⟨w, hwa, _, hi0⟩ := I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
                    have hw := hval w
                    rw [boolBin_false, hwa, hi0, Bool.false_and] at hw
                    exact Bool.noConfusion hw
              · by_cases hia : i = a
                · -- `w[a] = obs[a] ^^ uGuess = w[a] ^^ uGuess`, so `uGuess` is identically `false`!
                  have huG0 : ∀ w : u64, I.tr w uGuess = false := fun w => by
                    have hw := hval w
                    rw [hia, boolBin_true, I.hobs.low_lt5 _ _ (by omega : a.val < 5)] at hw
                    exact (by decide : ∀ x y : Bool, x = (x ^^ y) → y = false) _ _ hw
                  -- So `uGuess` cannot be a direct guess input (those are surjective), hence it's the unique guess gate `r_g`,
                  -- and `r_g` is not an output, so all 58 guess outputs are direct inputs!
                  obtain ⟨r_g, hr_g⟩ : ∃ r_g, uGuess = .gate r_g := by
                    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j_g, hj_g⟩ | ⟨r_g, hr_g⟩
                    · exfalso; have hwc : wireClass I.c uGuess = .guess := huGuess
                      rw [hp, wireClass_castAdd] at hwc; simp at hwc
                    · exfalso
                      -- `digit j_g` must take `true` since `digitBits` is surjective on `2^58`
                      -- Even simpler: `outputsOf .guess` has size 58, `gatesOf .guess` has size 1,
                      -- if `j_g ∈ J`, its output `m` has `w[m] = false` for all `w`, impossible!
                      -- If `j_g ∉ J`, `S_guess_local_clear` gave `digitBits` bijective (`Φ` bijective),
                      -- Wait: use `two_pow_outputsOf_guess_le` directly via `I.guess_eval_surjective`!
                      have hsurj := I.guess_eval_surjective
                      -- Actually `digitBits I.rs` has `I.rs.prod = 2 ^ (digitWidth I.rs)`,
                      -- so every `j_g` takes `true` for some `g` — wait, `I.guess` might not hit that `g` unless `g` is in `range I.guess`!
                      -- `I.guess` IS surjective onto `Fin I.rs.prod` because `F ∘ I.guess` is surjective and `F` is bijective!
                      have hD : digitWidth I.rs = (outputsOf I.c .guess).card := hguessD.symm
                      let F : Fin I.rs.prod → (outputsOf I.c .guess → Bool) := fun g k =>
                        I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val)
                      have hFbij : Function.Bijective F :=
                        (Fintype.bijective_iff_surjective_and_card F).mpr ⟨hsurj, by
                          rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
                            Fintype.card_coe, h.prod_eq]⟩
                      have hGsurj : Function.Surjective I.guess := fun g => by
                        let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
                          if hk : k ∈ outputsOf I.c .guess then F g ⟨k, hk⟩ else false
                        refine ⟨w, hFbij.1 (funext fun ⟨k, hk⟩ => ?_)⟩
                        have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by
                          rw [mem_outputsOf.mp hk]
                        have htr' := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
                        change I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = _
                        rw [← htr']
                        have hout := I.tr_output w k
                        dsimp only [InvCircuit.tr, InvCircuit.env] at hout
                        rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
                      -- Now every `g` has `digitBits I.rs g j_g = false`, contradicting `2 ^ 58 = I.rs.prod`!
                      have hzero : ∀ g : Fin I.rs.prod, digitBits I.rs g j_g = false := fun g => by
                        obtain ⟨w, rfl⟩ := hGsurj g
                        have := huG0 w; rwa [hj_g, I.tr_guess] at this
                      have hsub : (Finset.univ.erase j_g : Finset (Fin (digitWidth I.rs))).card = digitWidth I.rs - 1 := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ j_g), Finset.card_univ, Fintype.card_fin]
                      -- `digitBits` is injective because `F` factors through it!
                      have hdigInj : Function.Injective (digitBits I.rs) := fun g₁ g₂ hdig =>
                        hFbij.1 (funext fun k => by simp only [F, inputWires, hdig])
                      have hdigBij : Function.Bijective (digitBits I.rs) :=
                        (Fintype.bijective_iff_injective_and_card (digitBits I.rs)).mpr ⟨hdigInj, by
                          rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
                            Fintype.card_fin]
                          exact h.prod_eq.trans (congrArg (2 ^ ·) hguessD)⟩
                      obtain ⟨g, hg⟩ := hdigBij.2 (fun _ => true)
                      have h1 := congrFun hg j_g
                      rw [hzero g] at h1; exact Bool.noConfusion h1
                    · exact ⟨r_g, hr_g⟩
                  -- Now `r_g` is identically `false`, so `r_g` is not an output, hence every guess output is a direct input!
                  have hr_g_not_out : ∀ k, I.c.outputs k ≠ .gate r_g := fun k hk =>
                    not_const_highBit k false fun w => by
                      rw [← I.tr_gate_of_output hk w, ← hr_g, huG0 w]
                  have hr_g_mem : r_g ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr_g ▸ huGuess)
                  have hcov' : ∀ j : Fin (digitWidth I.rs),
                      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := by
                    have hJeq : (guessInIndices I.c).card = (outputsOf I.c .guess).card := by
                      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                        fun j => .input (Fin.natAdd 64 j)
                      have hφ : Function.Injective φ := fun _ _ h =>
                        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                      have himg : (guessInIndices I.c).image φ = (outputsOf I.c .guess).image I.c.outputs := by
                        ext x
                        simp only [guessInIndices, Finset.mem_image, Finset.mem_filter,
                          Finset.mem_univ, true_and]
                        constructor
                        · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩; exact ⟨k, hk, hkj⟩
                        · rintro ⟨k, hk, rfl⟩
                          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
                          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                          · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
                          · have hqG : q ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)
                            have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q hqG r_g hr_g_mem
                            exact absurd (hqeq ▸ hq) (hr_g_not_out k)
                      calc (guessInIndices I.c).card
                          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                        _ = ((outputsOf I.c .guess).image I.c.outputs).card := congrArg Finset.card himg
                        _ = (outputsOf I.c .guess).card := Finset.card_image_of_injective _ hinj
                    have huniv : guessInIndices I.c = Finset.univ :=
                      Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
                    intro j
                    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
                    exact (Finset.mem_filter.mp hj).2
                  -- Now pick the OTHER `.mix` output `b₁ ≠ a` (`5 ≤ b₁.val`) at gate `r₁ ≠ r₀`!
                  obtain ⟨b₁, hb₁S, hb₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
                  obtain ⟨r₁, hr₁M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
                  have hb₁5 : 5 ≤ b₁.val := by
                    by_contra hlt
                    exact hb₁ne (huniqLow b₁ a (by omega) (by omega)
                      (fun h => by have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h); simp at this) haO)
                  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
                  have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                      (∀ k, u = .gate k → k < r₁) →
                      (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                      (∀ w, I.tr w u = false) ∨
                      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b₁ ∧ ∀ w, I.tr w u = w.getLsbD m.val) := by
                    intro u hult
                    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
                    · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                    · obtain ⟨m, hmS, hmo⟩ := hcov' j
                      have hm5 : 5 ≤ m.val := by
                        by_contra hlt
                        have hma : m = a := huniqLow m a (by omega) (by omega)
                          (fun h => by have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this) haO
                        rw [hma, ha] at hmo; cases hmo
                      exact Or.inr (Or.inr ⟨m, hm5, (fun h => by rw [h, hb₁] at hmo; cases hmo),
                        fun w => by rw [I.tr_guess, I.digit_of_output hmo w]⟩)
                    · have hqlt : q ≠ r₁ := (hult q rfl).ne
                      cases hqc : wireClass I.c (.gate q) with
                      | mk ho hg =>
                        cases ho <;> cases hg
                        · exact absurd (Finset.card_eq_zero.mp hGc ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                        · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr hqc) r_g hr_g_mem
                          exact Or.inr (Or.inl fun w => by rw [hqeq, ← hr_g, huG0 w])
                        · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                        · have hqeq : q = r₀ := by
                            have hr01 : r₀ ≠ r₁ := fun h =>
                              hb₁ne (hinj (hb₁.trans (h.symm ▸ ha.symm)))
                            have hpair : gatesOf I.c .mix = {r₀, r₁} :=
                              (Finset.eq_of_subset_of_card_le
                                (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
                                (by rw [Finset.card_pair hr01, hGm2])).symm
                            have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) := hpair ▸ mem_gatesOf.mpr hqc
                            rcases Finset.mem_insert.mp hqM with rfl | hq1
                            · rfl
                            · exact absurd (Finset.mem_singleton.mp hq1) hqlt
                          exact Or.inl ⟨a, fun w => by
                            rw [hqeq, I.tr_gate_of_output ha w, I.hobs.low_lt5 _ _ (by omega : a.val < 5)]⟩
                  have hval1 : ∀ w, w.getLsbD b₁.val = boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) :=
                    fun w => (I.tr_gate_of_output hb₁ w).symm.trans (G₁.trace_eq (I.env w))
                  rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hp⟩ | hL0 | ⟨m, hm5, hmb, hm⟩ <;>
                    rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hq⟩ | hR0 | ⟨m', hm'5, hm'b, hm'⟩
                  · cases his : G₁.isXor
                    · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5 (fun w => (I.obs w).getLsbD q.val) fun w => by
                        simpa [his, boolBin_false, hp w, hq w] using (hval1 w).symm
                    · exact I.hobs.obs_xor_obs_ne_highBit p q b₁ hb₁5 fun w => by
                        simpa [his, boolBin_true, hp w, hq w] using (hval1 w).symm
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hR0 w, Bool.and_false]
                    · exact affine1_ne_highBit I.hobs p b₁ false hb₁5 fun w => by
                        rw [hval1 w, his, boolBin_true, hp w, hR0 w]
                  · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm'5 G₁.isXor fun w => by
                      rw [hval1 w, hp w, hm' w]
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hL0 w, Bool.false_and]
                    · exact affine1_ne_highBit I.hobs q b₁ false hb₁5 fun w => by
                        rw [hval1 w, his, boolBin_true, hq w, hL0 w, Bool.false_xor, Bool.xor_false]
                  · exact not_const_highBit b₁ false fun w => by
                      rw [hval1 w, hL0 w, hR0 w]; cases G₁.isXor <;> rfl
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hL0 w, Bool.false_and]
                    · exact highBit_ne_boolBin_bits hm'b hm'b false fun w => by
                        rw [hval1 w, his, boolBin_true, boolBin_false, hL0 w, hm' w, Bool.false_xor, Bool.and_self]
                  · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm5 G₁.isXor fun w => by
                      rw [hval1 w, boolBin_comm, hq w, hm w]
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hR0 w, Bool.and_false]
                    · exact highBit_ne_boolBin_bits hmb hmb false fun w => by
                        rw [hval1 w, his, boolBin_true, boolBin_false, hR0 w, hm w, Bool.xor_false, Bool.and_self]
                  · exact highBit_ne_boolBin_bits hmb hm'b G₁.isXor fun w => by
                      rw [hval1 w, hm w, hm' w]
                · by_cases hi5 : i.val < 5
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false (fun heq => by have := hShigh k hk; subst heq; omega)]
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD i i, twoPow_getLsbD i a, decide_eq_true rfl,
                      decide_eq_false (Ne.symm hia)] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hwa, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i S
                      (by omega) (by omega) hScard hShigh
                    have hw := hval w
                    rw [boolBin_true, hZ w hwhi, hwa, hiT, Bool.xor_false] at hw
                    exact Bool.noConfusion hw
        · -- `G_c ≥ 1` and `G_g ≥ 1` and `G_m ≥ 1`, so `G_c = 1, G_g = 1, G_m = 1, G_o = 0`, `O_m = 1, O_o = 5`!
          have hGc1 : (gatesOf I.c .const).card = 1 := by omega
          have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
          have hGm1 : (gatesOf I.c .mix).card = 1 := by omega
          have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
          have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
          have h5 := hNotObsHigh_of_obs5 hSo5
          have ha5 : 5 ≤ a.val := h5 a haO
          have hGuessHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
            h5 m (fun h => by have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h); simp at this)
          obtain ⟨r_c, hr_c⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .const).card)
          obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
          have hrc_val : ∀ w : u64, I.tr w (.gate r_c) = I.tr 0#64 (.gate r_c) := fun w =>
            trace_const_of_empty_support I.c _ (mem_gatesOf.mp hr_c) (I.env w) (I.env 0#64)
          cases isXor
          · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
          · -- `w[a] = obs[i] ^^ tr uGuess`
            -- Case split on whether `r_g` is an output `m ∈ outputsOf .guess`
            by_cases hrg_out : ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .gate r_g
            · obtain ⟨m, hmS, hmg⟩ := hrg_out
              have hm5 : 5 ≤ m.val := hGuessHigh m hmS
              rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
              · by_cases hjJ : j ∈ guessInIndices I.c
                · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hjJ).2
                  exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m' hm'S) true fun w => by
                    rw [hval w, I.tr_guess, I.digit_of_output hm' w]
                · -- `j ∉ J`, so `j` is the unique non-J guess index and must appear in `r_g`!
                  obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
                  have hJ_compl : ∀ j' : Fin (digitWidth I.rs), j' ∉ guessInIndices I.c → j' = j := by
                    have hJcard : (guessInIndices I.c).card = digitWidth I.rs - 1 := by
                      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                        fun j => .input (Fin.natAdd 64 j)
                      have hφ : Function.Injective φ := fun _ _ h =>
                        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                      have himg : (guessInIndices I.c).image φ = ((outputsOf I.c .guess).erase m).image I.c.outputs := by
                        ext x
                        simp only [guessInIndices, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
                          Finset.mem_univ, true_and]
                        constructor
                        · rintro ⟨j', ⟨k, hk, hkj⟩, rfl⟩
                          exact ⟨k, ⟨(fun h => by rw [h, hmg] at hkj; cases hkj), hk⟩, hkj⟩
                        · rintro ⟨k, ⟨hkm, hk⟩, rfl⟩
                          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j', hj'⟩ | ⟨q, hq⟩
                          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                          · exact ⟨j', ⟨k, hk, hj'⟩, hj'.symm⟩
                          · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                              (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) r_g hr_g
                            exact absurd (hinj (hq.trans (hqeq ▸ hmg.symm))) hkm
                      calc (guessInIndices I.c).card
                          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                        _ = (((outputsOf I.c .guess).erase m).image I.c.outputs).card := congrArg Finset.card himg
                        _ = ((outputsOf I.c .guess).erase m).card := Finset.card_image_of_injective _ hinj
                        _ = digitWidth I.rs - 1 := by rw [Finset.card_erase_of_mem hmS, hguessD]
                    intro j' hj'
                    exact eq_of_notMem_of_card_le (by omega) hj' hjJ
                  have hchild_g : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                      (∀ q, u = .gate q → q < r_g) → (wireClass I.c u).hasObs = false →
                      (u = .input (Fin.natAdd 64 j)) ∨
                      (∃ m' : Fin 64, 5 ≤ m'.val ∧ m' ≠ m ∧ ∀ w, I.tr w u = w.getLsbD m'.val) ∨
                      (∃ b : Bool, ∀ w, I.tr w u = b) := fun u hult huO => by
                    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨q, rfl⟩
                    · rw [wireClass_castAdd] at huO; cases huO
                    · by_cases hj'J : j' ∈ guessInIndices I.c
                      · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hj'J).2
                        exact Or.inr (Or.inl ⟨m', hGuessHigh m' hm'S,
                          (fun h => by rw [h, hmg] at hm'; cases hm'),
                          fun w => by rw [I.tr_guess, I.digit_of_output hm' w]⟩)
                      · exact Or.inl (by rw [hJ_compl j' hj'J])
                    · cases hqg : (wireClass I.c (.gate q)).hasGuess
                      · have hqeq : q = r_c := Finset.card_le_one.mp (le_of_eq hGc1) q
                          (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_c hr_c
                        exact Or.inr (Or.inr ⟨I.tr 0#64 (.gate r_c), fun w => by rw [hqeq, hrc_val w]⟩)
                      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                          (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_g hr_g
                        exact absurd (hqeq ▸ hult q rfl) (lt_irrefl _)
                  have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
                    ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
                  have hm_val : ∀ w : u64, w.getLsbD m.val = boolBin Gg.isXor (I.tr w Gg.lhs) (I.tr w Gg.rhs) :=
                    fun w => (I.tr_gate_of_output hmg w).symm.trans (Gg.trace_eq (I.env w))
                  have hkill_j_const : ∀ (b : Bool),
                      (∀ w, w.getLsbD m.val = (I.digit w j ^^ b)) → False := fun b hb => by
                    obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip b ha5 hm5 i
                    have hw := hval w
                    have hmj := hb w
                    rw [I.tr_guess, boolBin_true] at hw
                    rw [hwa, hi] at hw; rw [hwm] at hmj
                    revert hw hmj; cases b <;> cases I.digit w j <;> simp
                  have hkill_j_seed : ∀ (m' : Fin 64), 5 ≤ m'.val →
                      (∀ w, w.getLsbD m.val = (I.digit w j ^^ w.getLsbD m'.val)) → False := fun m' hm'5 hjm => by
                    obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true {a, m, m'} i
                      (by have := Finset.card_insert_le a {m, m'}; have := Finset.card_le_two (a := m) (b := m'); omega)
                      (fun p hp => by
                        rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha5
                        rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact hm5
                        · rw [Finset.mem_singleton.mp hp]; exact hm'5)
                    have hw := hval w
                    have hmj := hjm w
                    rw [I.tr_guess, boolBin_true, hi, hlow a (Finset.mem_insert_self a _)] at hw
                    rw [hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                      hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m')))] at hmj
                    revert hw hmj; cases I.digit w j <;> simp
                  have hkill_seed_const : ∀ (m' : Fin 64), m' ≠ m → ∀ (b : Bool),
                      (∀ w : u64, w.getLsbD m.val = boolBin Gg.isXor (w.getLsbD m'.val) b) → False :=
                    fun m' hm'm b heq => by
                      have h0 := heq 0#64
                      have h1 := heq (BitVec.twoPow 64 m.val)
                      simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true,
                        decide_eq_false hm'm] at h0 h1
                      rw [← h0] at h1; exact Bool.noConfusion h1
                  rcases hchild_g Gg.lhs Gg.lhs_lt hlO with hL | ⟨m₁, hm₁5, hm₁m, hL⟩ | ⟨b₁, hL⟩ <;>
                    rcases hchild_g Gg.rhs Gg.rhs_lt hrO with hR | ⟨m₂, hm₂5, hm₂m, hR⟩ | ⟨b₂, hR⟩
                  · cases his : Gg.isXor
                    · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                        have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.and_self, I.tr_guess] at hmj
                        rw [hval w, I.tr_guess, ← hmj]
                    · exact not_const_highBit m false fun w => by
                        simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hm_val w
                  · cases his : Gg.isXor
                    · exact highBit_ne_bit_and hm₂m (fun w => I.digit w j) fun w => by
                        simpa [his, hL, hR, boolBin_false, I.tr_guess, Bool.and_comm] using hm_val w
                    · exact hkill_j_seed m₂ hm₂5 fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess] using hm_val w
                  · cases his : Gg.isXor
                    · cases b₂
                      · exact not_const_highBit m false fun w => by
                          simpa [his, hR, boolBin_false] using hm_val w
                      · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                          have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.and_true, I.tr_guess] at hmj
                          rw [hval w, I.tr_guess, ← hmj]
                    · exact hkill_j_const b₂ fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess] using hm_val w
                  · cases his : Gg.isXor
                    · exact highBit_ne_bit_and hm₁m (fun w => I.digit w j) fun w => by
                        simpa [his, hL, hR, boolBin_false, I.tr_guess] using hm_val w
                    · exact hkill_j_seed m₁ hm₁5 fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess, Bool.xor_comm] using hm_val w
                  · exact highBit_ne_boolBin_bits hm₁m hm₂m Gg.isXor fun w => by
                      rw [hm_val w, hL w, hR w]
                  · exact hkill_seed_const m₁ hm₁m b₂ fun w => by rw [hm_val w, hL w, hR w]
                  · cases his : Gg.isXor
                    · cases b₁
                      · exact not_const_highBit m false fun w => by
                          simpa [his, hL, boolBin_false] using hm_val w
                      · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                          have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.true_and, I.tr_guess] at hmj
                          rw [hval w, I.tr_guess, ← hmj]
                    · exact hkill_j_const b₁ fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess, Bool.xor_comm] using hm_val w
                  · exact hkill_seed_const m₂ hm₂m b₁ fun w => by
                      rw [hm_val w, hL w, hR w, boolBin_comm]
                  · exact not_const_highBit m (boolBin Gg.isXor b₁ b₂) fun w => by
                      rw [hm_val w, hL w, hR w]
              · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                  (mem_gatesOf.mpr huGuess) r_g hr_g
                exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                  rw [hval w, hqeq, I.tr_gate_of_output hmg w]
            · -- `r_g` is NOT an output, so all 58 guess outputs are direct inputs!
              push Not at hrg_out
              have hcov' : ∀ j : Fin (digitWidth I.rs),
                  ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := by
                have hJeq : (guessInIndices I.c).card = (outputsOf I.c .guess).card := by
                  let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                    fun j => .input (Fin.natAdd 64 j)
                  have hφ : Function.Injective φ := fun _ _ h =>
                    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                  have himg : (guessInIndices I.c).image φ = (outputsOf I.c .guess).image I.c.outputs := by
                    ext x
                    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩; exact ⟨k, hk, hkj⟩
                    · rintro ⟨k, hk, rfl⟩
                      rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
                      · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
                      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                          (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) r_g hr_g
                        exact absurd (hqeq ▸ hq) (hrg_out k hk)
                  calc (guessInIndices I.c).card
                      = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                    _ = ((outputsOf I.c .guess).image I.c.outputs).card := congrArg Finset.card himg
                    _ = (outputsOf I.c .guess).card := Finset.card_image_of_injective _ hinj
                have huniv : guessInIndices I.c = Finset.univ :=
                  Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
                intro j
                have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
                exact (Finset.mem_filter.mp hj).2
              rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
              · obtain ⟨m, hmS, hmo⟩ := hcov' j
                exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m hmS) true fun w => by
                  rw [hval w, I.tr_guess, I.digit_of_output hmo w]
              · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                  (mem_gatesOf.mpr huGuess) r_g hr_g
                subst hqeq
                obtain ⟨Gg⟩ := binGate_of_nonconst I.c q (by simp [mem_gatesOf.mp hr_g])
                have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
                  ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
                have hchild_g : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, u = .gate k → k < q) → (wireClass I.c u).hasObs = false →
                    ∃ (S : Finset (Fin 64)) (b : Bool), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val) ∧
                      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → I.tr w u = b := fun u hult huO => by
                  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
                  · rw [wireClass_castAdd] at huO; cases huO
                  · obtain ⟨m, hmS, hmo⟩ := hcov' j
                    exact ⟨{m}, false, by simp, by simpa using hGuessHigh m hmS, fun w hw => by
                      rw [I.tr_guess, I.digit_of_output hmo w, hw m (Finset.mem_singleton_self m)]⟩
                  · cases hkg : (wireClass I.c (.gate k)).hasGuess
                    · have hkeq : k = r_c := Finset.card_le_one.mp (le_of_eq hGc1) k
                        (mem_gatesOf.mpr (WireClass.ext huO hkg)) r_c hr_c
                      exact ⟨∅, I.tr 0#64 (.gate r_c), by simp, by simp, fun w _ => by rw [hkeq, hrc_val w]⟩
                    · have hkeq : k = q := Finset.card_le_one.mp (le_of_eq hGg1) k
                        (mem_gatesOf.mpr (WireClass.ext huO hkg)) q hr_g
                      exact absurd (hkeq ▸ hult k rfl) (lt_irrefl _)
                obtain ⟨S₁, b₁, hS₁c, hS₁h, hS₁⟩ := hchild_g Gg.lhs Gg.lhs_lt hlO
                obtain ⟨S₂, b₂, hS₂c, hS₂h, hS₂⟩ := hchild_g Gg.rhs Gg.rhs_lt hrO
                let S := insert a (S₁ ∪ S₂)
                have hSc : S.card ≤ 3 := by
                  show (insert a (S₁ ∪ S₂)).card ≤ 3
                  have h1 := Finset.card_insert_le a (S₁ ∪ S₂)
                  have h2 := Finset.card_union_le S₁ S₂
                  omega
                have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => by
                  rcases Finset.mem_insert.mp hp with rfl | hp
                  · exact ha5
                  rcases Finset.mem_union.mp hp with hp | hp
                  · exact hS₁h p hp
                  · exact hS₂h p hp
                cases hb : boolBin Gg.isXor b₁ b₂
                · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true S i (by omega) hSh
                  have hw := hval w
                  rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
                    InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
                    hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
                    hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
                    hb] at hw
                  exact Bool.noConfusion hw
                · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_false S i hSc hSh
                  have hw := hval w
                  rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
                    InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
                    hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
                    hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
                    hb] at hw
                  exact Bool.noConfusion hw
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · -- `uObs = .gate r'` (`r' ∈ gatesOf I.c .obs`)
      have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hGo_pos : 1 ≤ (gatesOf I.c .obs).card := Finset.card_pos.mpr ⟨r', hr'O⟩
      have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2 := by omega
      by_cases hGg : (gatesOf I.c .guess).card = 0
      · have hSo5 : (outputsOf I.c .obs).card = 5 ∨ (outputsOf I.c .obs).card = 4 := by omega
        -- Actually if `O_o = 4`, then `O_m = 2`, so `G_m = 2, G_o = 1, G_c = G_g = 0`!
        -- Wait: handle `5 ≤ a ∧ 5 ≤ m` vs `a < 5 ∨ m < 5`?
        -- If `O_o = 5`, `a, m ≥ 5`! What if `O_o = 4` (`G_m = 2, G_o = 1, G_c = 0, G_g = 0`)?
        -- Then `r'` is a single obs gate (`obs[p] ^^ obs[q]` or `obs[p] && obs[q]`), and `a` or `m` could be `< 5`.
        -- Actually `w[a] ^^ w[m] = tr r'` with `r'` depth 1 (`obs[p] ^^ obs[q]` or `obs[p] && obs[q]`) is impossible for ALL `a ≠ m`!
        obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmain : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hmain w)
        · have hxor_eq : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
            have hw := hmain w; rw [boolBin_true] at hw
            rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          by_cases hboth5 : 5 ≤ a.val ∧ 5 ≤ m.val
          · exact obsGate_le2_ne_xor_highSeedBits I hr'O hSmall hboth5.1 hboth5.2 ham hxor_eq
          · have hSo_lt5 : (outputsOf I.c .obs).card < 5 := by
              by_contra hge5
              have h5 := hNotObsHigh_of_obs5 (by omega)
              exact hboth5 ⟨h5 a haO, h5 m (fun h => by
                have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this)⟩
            have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
            have hGc0 : (gatesOf I.c .const).card = 0 := by omega
            have hSo4 : (outputsOf I.c .obs).card = 4 := by omega
            -- And ONLY ONE of `a, m` can be `< 5` (since `outputsOf .obs ⊆ lowBits 5` has card 4)!
            have hnotBothLow : 5 ≤ a.val ∨ 5 ≤ m.val := by
              by_contra hcon; push Not at hcon
              have hmO : m ∉ outputsOf I.c .obs := fun h => by
                have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
              have hsub : insert a (insert m (outputsOf I.c .obs)) ⊆ lowBits 5 := by
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hcon.1
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hcon.2
                · exact hobsSub5 hk
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩),
                Finset.card_insert_of_notMem hmO, h5card] at hcard
              omega
            obtain ⟨Gr'⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
            have ⟨hl', hr''⟩ := Bool.or_eq_false_iff.mp
              ((congrArg WireClass.hasGuess Gr'.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
            have hleaf' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
                ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hult hu =>
              (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, hkG⟩ => by
                rcases Finset.mem_union.mp hkG with hkC | hkO
                · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ hkC) (Finset.notMem_empty k)
                · exact lt_irrefl _ ((Finset.card_le_one.mp (le_of_eq hGo1) k hkO r' hr'O) ▸ hult k hk)
            obtain ⟨p, hp⟩ := hleaf' Gr'.lhs Gr'.lhs_lt hl'
            obtain ⟨q, hq⟩ := hleaf' Gr'.rhs Gr'.rhs_lt hr''
            have hkill_lo_hi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
                (∀ w : u64, boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) =
                  (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := fun lo hi hlo hhi heq => by
              cases his : Gr'.isXor
              · -- `obs[p] && obs[q] = w[lo] ^^ w[hi]` -> use `hiBit_ne_obs_and_zero` or `obs_and_ne_highBit`!
                -- Wait: `w[hi] = w[lo] ^^ (obs[p] && obs[q]) = obs[lo] ^^ (obs[p] && obs[q])`!
                exact obs_xor_and_ne_highBit I.hobs false lo p hi hhi (fun w => (I.obs w).getLsbD q.val) fun w => by
                  have hw := heq w
                  rw [his, boolBin_false] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ hlo, hw]
                  exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _
              · exact affine3_ne_highBit I.hobs lo p q hi false hhi fun w => by
                  have hw := heq w
                  rw [his, boolBin_true] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ hlo, Bool.xor_assoc, hw]
                  exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _
            have hbin' : ∀ w, boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) =
                (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
              rw [← I.tr_obs w p, ← I.tr_obs w q, ← hp, ← hq, InvCircuit.tr, InvCircuit.tr,
                ← Gr'.trace_eq, ← InvCircuit.tr, hxor_eq w]
            rcases hnotBothLow with ha5 | hm5
            · exact hkill_lo_hi m a (by omega) ha5 fun w => by rw [hbin' w, Bool.xor_comm]
            · exact hkill_lo_hi a m (by omega) hm5 hbin'
      · -- `G_g ≥ 1` and `G_o ≥ 1` and `G_m ≥ 1`, so `G_g = 1, G_o = 1, G_m = 1, G_c = 0, O_m = 1, O_o = 5`!
        have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
        have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
        have hGc0 : (gatesOf I.c .const).card = 0 := by omega
        have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
        have h5 := hNotObsHigh_of_obs5 hSo5
        have ha5 : 5 ≤ a.val := h5 a haO
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
          h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl uGuess huGuess
        have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk =>
          h5 k (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        obtain ⟨Gr'⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
        have ⟨hl', hr''⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasGuess Gr'.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
        have hleaf' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
            ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hult hu =>
          (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, hkG⟩ => by
            rcases Finset.mem_union.mp hkG with hkC | hkO
            · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ hkC) (Finset.notMem_empty k)
            · exact lt_irrefl _ ((Finset.card_le_one.mp (le_of_eq hGo1) k hkO r' hr'O) ▸ hult k hk)
        obtain ⟨p, hp⟩ := hleaf' Gr'.lhs Gr'.lhs_lt hl'
        obtain ⟨q, hq⟩ := hleaf' Gr'.rhs Gr'.rhs_lt hr''
        have hval : ∀ w : u64, w.getLsbD a.val =
            boolBin isXor (boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val))
              (I.tr w uGuess) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, Gr'.trace_eq, hp, hq,
            ← InvCircuit.tr, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        cases isXor
        · cases his' : Gr'.isXor
          · exact I.hobs.obs_and_ne_highBit p a ha5
              (fun w => (I.obs w).getLsbD q.val && I.tr w uGuess) fun w => by
                simpa [his', boolBin_false, Bool.and_assoc] using (hval w).symm
          · exact obs_xor_obs_and_ne_highBit I.hobs p q a ha5 (fun w => I.tr w uGuess) fun w => by
              simpa [his', boolBin_false, boolBin_true] using (hval w).symm
        · have hS'card : (insert a S).card ≤ 3 := (Finset.card_insert_le a S).trans (by omega)
          have hS'high : ∀ k ∈ insert a S, 5 ≤ k.val := fun k hk => by
            rcases Finset.mem_insert.mp hk with rfl | hk
            · exact ha5
            · exact hShigh k hk
          cases his' : Gr'.isXor
          · obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and (insert a S) p q hS'card hS'high
            have hw := hval w
            rw [his', boolBin_true, boolBin_false, hp1, hq1,
              hZ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
              hlow a (Finset.mem_insert_self a S)] at hw
            exact Bool.noConfusion hw
          · by_cases hpq : p = q
            · subst hpq
              have hw := hval (BitVec.twoPow 64 a.val)
              have haNotS : a ∉ S := fun haS => by
                have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
              have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess = false := hZ _ fun k hk => by
                rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
              rw [his', boolBin_true, boolBin_true, Bool.xor_self, hZ0, Bool.xor_false,
                twoPow_getLsbD a a, decide_eq_true rfl] at hw
              exact Bool.noConfusion hw
            · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a S) p q hS'card hS'high hpq
              have hw := hval w
              rw [his', boolBin_true, hZ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                hlow a (Finset.mem_insert_self a S), Bool.xor_false] at hw
              exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
  · -- `r₀` is NOT an output (`O_m + 1 ≤ G_m`, so `G_m ∈ {2, 3}`)
    push Not at h_earliestMix_isOutput
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact h_earliestMix_isOutput k)
    rw [Finset.card_singleton] at h1
    by_cases hGm3 : (gatesOf I.c .mix).card = 3
    · -- All 3 gates are `.mix`, `G_c = G_o = G_g = 0`, `O_m ≤ 2`, so `O_o ≥ 4`!
      have hsize3 : I.c.size = 3 := by omega
      have huniv : gatesOf I.c .mix = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
      have hGguess : (gatesOf I.c .guess).card = 0 := by omega
      have hr₀0 : r₀.val = 0 := by
        have hle : r₀.val ≤ 0 :=
          hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
        omega
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hne01 : r₀ ≠ r₁ := fun h => by
        have := congrArg Fin.val h; simp only [r₁] at this; omega
      by_cases hr₁out : ∃ a, I.c.outputs a = .gate r₁
      · obtain ⟨a, ha⟩ := hr₁out
        have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
        have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
          rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
        obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
          gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
        have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
          (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
        obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov hGguess j₀
        have hm₀a : m₀ ≠ a := fun h => by rw [h, ha] at hm₀o; cases hm₀o
        have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
        -- Notice `O_o ≥ 4`, so at most ONE bit `< 5` is outside `outputsOf .obs`!
        have hSo_ge4 : 4 ≤ (outputsOf I.c .obs).card := by omega
        have hnotBothLow : ∀ x y : Fin 64, x ≠ y →
            x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → 5 ≤ x.val ∨ 5 ≤ y.val :=
          fun x y hxy hxO hyO => by
            by_contra hcon; push Not at hcon
            have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.1
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.2
              · exact hobsSub5 hk
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
              Finset.card_insert_of_notMem hyO, h5card] at hcard
            omega
        have haO : a ∉ outputsOf I.c .obs := fun h => by
          have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hr₁mix] at this; simp at this
        have hm₀O : m₀ ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hm₀S).symm.trans (mem_outputsOf.mp h); simp at this
        cases isXor with
        | false =>
          cases hshape with
          | gateGate =>
            cases isXor₀
            · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val) fun w => by
                simpa [boolBin_false, Bool.and_self, hg0, hm₀, Bool.and_comm] using hval w
            · exact obs_ne_xor_seedBits I.hobs i₀ a m₀ hm₀a.symm fun w => by
                have hw := hval w
                rw [boolBin_false, Bool.and_self, hg0, boolBin_true, hm₀] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          | gateObs i =>
            by_cases ha5 : 5 ≤ a.val
            · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm
            · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
              by_cases hi5 : i.val < 5
              · by_cases hia : i = a
                · subst hia
                  cases isXor₀
                  · exact highBit_ne_bit_and hm₀a
                      (fun w => (I.obs w).getLsbD i₀.val && (I.obs w).getLsbD i.val) fun w => by
                        have hw := hval w
                        simp only [boolBin_false, hg0, hm₀, I.tr_obs] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
                  · by_cases hi₀5 : i₀.val < 5
                    · by_cases hi₀a : i₀ = i
                      · subst i₀
                        have hw := hval (BitVec.twoPow 64 i.val ||| BitVec.twoPow 64 m₀.val)
                        simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                          I.hobs.low_lt5 _ _ hi5, BitVec.getLsbD_or, twoPow_getLsbD, decide_true,
                          decide_eq_false hm₀a.symm, Bool.or_false, Bool.or_true,
                          Bool.xor_self, Bool.false_and] at hw
                        exact Bool.noConfusion hw
                      · have hw := hval (BitVec.twoPow 64 i.val)
                        simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                          I.hobs.low_lt5 _ _ hi5, I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD,
                          decide_true, decide_eq_false hi₀a, decide_eq_false hm₀a,
                          Bool.xor_false, Bool.false_and] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hwa, hwm, hi₀0⟩ :=
                        I.hobs.lowBit_one_hiObs_false i m₀ i₀ hi5 hm₀5 (by omega)
                      have hw := hval w
                      rw [boolBin_false, hg0, boolBin_true, hm₀, I.tr_obs, hwa, hwm, hi₀0] at hw
                      exact Bool.noConfusion hw
                · exact highBit_ne_bit_and hia (fun w => I.tr w (.gate r₀)) fun w => by
                    have hw := hval w
                    rw [boolBin_false, I.tr_obs, I.hobs.low_lt5 w i.val hi5, Bool.and_comm] at hw
                    exact hw
              · obtain ⟨w, hwa, _, hi0⟩ :=
                  I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
                have hw := hval w
                rw [boolBin_false, I.tr_obs, hwa, hi0, Bool.and_false] at hw
                exact Bool.noConfusion hw
          | gateGuess j =>
            obtain ⟨m, _, hmo⟩ := hcov hGguess j
            have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
            exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
              simpa [boolBin_false, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
          | obsGuess i j =>
            obtain ⟨m, _, hmo⟩ := hcov hGguess j
            have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
            exact highBit_ne_bit_and hma (fun w => (I.obs w).getLsbD i.val) fun w => by
              simpa [boolBin_false, I.tr_obs, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
        | true =>
          cases hshape with
          | gateGate =>
            have hw := hval (BitVec.twoPow 64 a.val)
            simp only [boolBin_true, Bool.xor_self, twoPow_getLsbD, decide_true] at hw
            exact Bool.noConfusion hw
          | gateObs i =>
            cases isXor₀
            · by_cases ha5 : 5 ≤ a.val
              · by_cases hm₀5 : 5 ≤ m₀.val
                · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
                  have hw := hval w
                  simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
                    Bool.and_false, Bool.false_xor] at hw
                  exact Bool.noConfusion hw
                · exact obs_xor_and_ne_highBit I.hobs false i i₀ a ha5 (fun w => w.getLsbD m₀.val) fun w => by
                    rw [hval w, boolBin_true, hg0, boolBin_false, hm₀, I.tr_obs, Bool.xor_false, Bool.xor_comm]
              · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                by_cases hi5 : i.val < 5
                · by_cases hia : i = a
                  · subst hia
                    obtain ⟨w, hwm, hi₀1⟩ := I.hobs.highBit_one_obs_true hm₀5 i₀
                    have hw := hval w
                    simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, hwm, hi₀1, Bool.and_true] at hw
                    exact (by decide : ∀ x : Bool, x = (true ^^ x) → False) _ hw
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hne_m0i : m₀ ≠ i := fun h => by subst h; omega
                    simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, twoPow_getLsbD, decide_true,
                      decide_eq_false (Ne.symm hia), decide_eq_false hne_m0i,
                      Bool.and_false, Bool.false_xor] at hw
                    exact Bool.noConfusion hw
                · obtain ⟨w, hwa, hwhi, hi1⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i {m₀}
                    (by omega) (by omega) (by simp) (by simpa using hm₀5)
                  have hw := hval w
                  simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs, hwa,
                    hwhi m₀ (Finset.mem_singleton_self m₀), hi1, Bool.and_false, Bool.false_xor] at hw
                  exact Bool.noConfusion hw
            · by_cases ha5 : 5 ≤ a.val
              · by_cases hm₀5 : 5 ≤ m₀.val
                · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                    have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                    rw [hw]; cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                      cases w.getLsbD m₀.val <;> rfl
                · exact affine3_ne_highBit I.hobs i₀ i m₀ a false ha5 fun w => by
                    have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                    rw [hw, Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : m₀.val < 5)]
                    cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                      cases w.getLsbD m₀.val <;> rfl
              · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                exact affine3_ne_highBit I.hobs i₀ i a m₀ false hm₀5 fun w => by
                  have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : a.val < 5), hw]
                  cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                    cases w.getLsbD m₀.val <;> rfl
          | gateGuess j =>
            obtain ⟨m', hm'S, hm'o⟩ := hcov hGguess j
            have hm'a : m' ≠ a := fun h => by rw [h, ha] at hm'o; cases hm'o
            have hm' : ∀ w : u64, I.digit w j = w.getLsbD m'.val := I.digit_of_output hm'o
            cases isXor₀
            · have hw := hval (BitVec.twoPow 64 a.val)
              simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
                decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · by_cases hm₀m' : m₀ = m'
              · subst hm₀m'
                have hwa_obs : ∀ w : u64, w.getLsbD a.val = (I.obs w).getLsbD i₀.val := fun w => by
                  have hw := hval w
                  simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm', Bool.xor_assoc,
                    Bool.xor_self, Bool.xor_false] at hw
                  exact hw
                by_cases ha5 : 5 ≤ a.val
                · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
                    rw [hwa_obs w, Bool.xor_false]
                · by_cases hi₀a : i₀ = a
                  · subst i₀
                    -- `a < 5` is outside `outputsOf .obs`, so `O_o = 4, O_m = 2`,
                    -- hence `r₂` is the second `.mix` output `b₁ ≥ 5` (`b₁ ≠ a`)!
                    have hSo4 : (outputsOf I.c .obs).card = 4 := by
                      by_contra hne4
                      have h5 := hNotObsHigh_of_obs5 (by omega)
                      exact ha5 (h5 a haO)
                    have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
                    obtain ⟨b₁, hb₁S, hb₁a⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
                    obtain ⟨r₂, hr₂M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
                    have hb₁O : b₁ ∉ outputsOf I.c .obs := fun h => by
                      have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h); simp at this
                    have hb₁5 : 5 ≤ b₁.val := (hnotBothLow a b₁ hb₁a.symm haO hb₁O).resolve_left ha5
                    have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                    have hm₀b₁ : m₀ ≠ b₁ := fun h => by rw [h, hb₁] at hm₀o; cases hm₀o
                    obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp hr₂M])
                    have hval2 : ∀ w, w.getLsbD b₁.val =
                        boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
                      (I.tr_gate_of_output hb₁ w).symm.trans (G₂.trace_eq (I.env w))
                    have harg2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                        (∀ k, u = .gate k → k < r₂) →
                        (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b₁ ∧ ∀ w, I.tr w u = w.getLsbD m.val) ∨
                        (∀ w, I.tr w u = ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val)) := by
                      intro u hult
                      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j₂, rfl⟩ | ⟨q, rfl⟩
                      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                      · obtain ⟨m, hmS, hmo⟩ := hcov hGguess j₂
                        have hmO : m ∉ outputsOf I.c .obs := fun h => by
                          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
                        have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
                        have hm5 : 5 ≤ m.val := (hnotBothLow a m hma.symm haO hmO).resolve_left ha5
                        exact Or.inr (Or.inl ⟨m, hm5, (fun h => by rw [h, hb₁] at hmo; cases hmo),
                          fun w => by rw [I.tr_guess, I.digit_of_output hmo w]⟩)
                      · have hqlt : q.val < r₂.val := hult q rfl
                        have hr₂2 : r₂.val = 2 := by
                          have hne0 : r₂ ≠ r₀ := fun h => h_earliestMix_isOutput b₁ (h ▸ hb₁)
                          have hne1 : r₂ ≠ r₁ := fun h => hb₁a (hinj (hb₁.trans (h ▸ ha.symm)))
                          have hr2lt : r₂.val < 3 := by omega
                          have : r₁.val = 1 := rfl
                          omega
                        have hq01 : q = r₀ ∨ q = r₁ := by
                          rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1
                          · exact Or.inl (Fin.ext (by omega))
                          · exact Or.inr (Fin.ext (by simp [r₁, h1]))
                        rcases hq01 with rfl | rfl
                        · exact Or.inr (Or.inr fun w => by rw [hg0, boolBin_true, hm₀])
                        · exact Or.inl ⟨a, fun w => by rw [I.tr_gate_of_output ha w, hwa_obs w]⟩
                    have hkill_r0_obs : ∀ (p : Fin 64),
                        (∀ w, w.getLsbD b₁.val = boolBin G₂.isXor
                          ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) ((I.obs w).getLsbD p.val)) →
                        False := fun p heq => by
                      cases his : G₂.isXor
                      · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5
                          (fun w => (I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) fun w => by
                            simpa [his, boolBin_false, Bool.and_comm] using (heq w).symm
                      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits a p b₁ m₀ hb₁5 hm₀5 hm₀b₁.symm fun w => by
                          have hw := heq w; rw [his, boolBin_true] at hw
                          rw [hw]
                          exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
                    have hkill_r0_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ b₁ →
                        (∀ w, w.getLsbD b₁.val = boolBin G₂.isXor
                          ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) (w.getLsbD m.val)) →
                        False := fun m hm5 hmb heq => by
                      cases his : G₂.isXor
                      · exact highBit_ne_bit_and hmb
                          (fun w => (I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) fun w => by
                            simpa [his, boolBin_false, Bool.and_comm] using heq w
                      · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {b₁, m₀, m} a
                          (by have := Finset.card_insert_le b₁ {m₀, m}; have := Finset.card_le_two (a := m₀) (b := m); omega)
                          (fun p hp => by
                            rcases Finset.mem_insert.mp hp with rfl | hp
                            · exact hb₁5
                            rcases Finset.mem_insert.mp hp with rfl | hp
                            · exact hm₀5
                            · rw [Finset.mem_singleton.mp hp]; exact hm5)
                        have hw := heq w
                        rw [his, boolBin_true, hlow b₁ (Finset.mem_insert_self b₁ _),
                          hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                          hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))),
                          hi₀] at hw
                        exact Bool.noConfusion hw
                    rcases harg2 G₂.lhs G₂.lhs_lt with ⟨p, hL⟩ | ⟨m, hm5, hmb, hL⟩ | hL <;>
                      rcases harg2 G₂.rhs G₂.rhs_lt with ⟨q, hR⟩ | ⟨m', hm'5, hm'b, hR⟩ | hR
                    · cases his : G₂.isXor
                      · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5 (fun w => (I.obs w).getLsbD q.val) fun w => by
                          simpa [his, boolBin_false, hL w, hR w] using (hval2 w).symm
                      · exact I.hobs.obs_xor_obs_ne_highBit p q b₁ hb₁5 fun w => by
                          simpa [his, boolBin_true, hL w, hR w] using (hval2 w).symm
                    · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm'5 G₂.isXor fun w => by
                        rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_obs p fun w => by rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm5 G₂.isXor fun w => by
                        rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact highBit_ne_boolBin_bits hmb hm'b G₂.isXor fun w => by
                        rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_seed m hm5 hmb fun w => by rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact hkill_r0_obs q fun w => by rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_seed m' hm'5 hm'b fun w => by rw [hval2 w, hL w, hR w]
                    · cases his : G₂.isXor
                      · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm₀5 true fun w => by
                          rw [boolBin_true]; simpa [his, boolBin_false, Bool.and_self, hL w, hR w] using hval2 w
                      · exact not_const_highBit b₁ false fun w => by
                          simpa [his, boolBin_true, Bool.xor_self, hL w, hR w] using hval2 w
                  · by_cases hi₀5 : i₀.val < 5
                    · have hw := hwa_obs (BitVec.twoPow 64 a.val)
                      simp only [I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD,
                        decide_true, decide_eq_false hi₀a] at hw
                      exact Bool.noConfusion hw
                    · obtain ⟨w, hwa, _, hi₀T⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i₀ ∅
                        (by omega) (by omega) (by simp) (by simp)
                      have hw := hwa_obs w; rw [hwa, hi₀T] at hw; exact Bool.noConfusion hw
              · have hm'O : m' ∉ outputsOf I.c .obs := fun h => by
                  have := (mem_outputsOf.mp hm'S).symm.trans (mem_outputsOf.mp h); simp at this
                by_cases h3high : 5 ≤ a.val ∧ 5 ≤ m₀.val ∧ 5 ≤ m'.val
                · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
                    (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
                    (fun p hp => by
                      rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact h3high.1
                      rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact h3high.2.1
                      · rw [Finset.mem_singleton.mp hp]; exact h3high.2.2)
                  have hw := hval w
                  simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm',
                    hlow a (Finset.mem_insert_self a _),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                    hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
                    hi₀, Bool.xor_false] at hw
                  exact Bool.noConfusion hw
                · have hkill_1lo_2hi : ∀ (lo hi₁ hi₂ : Fin 64), lo.val < 5 → 5 ≤ hi₁.val →
                      5 ≤ hi₂.val → hi₁ ≠ hi₂ →
                      (∀ w, (I.obs w).getLsbD i₀.val =
                        (w.getLsbD lo.val ^^ w.getLsbD hi₁.val ^^ w.getLsbD hi₂.val)) → False :=
                    fun lo hi₁ hi₂ hlo h1 h2 h12 heq =>
                      I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ lo hi₁ hi₂ h1 h2 h12 fun w => by
                        rw [heq w, I.hobs.low_lt5 _ _ hlo]
                        exact (by decide : ∀ x y z : Bool, ((x ^^ y ^^ z) ^^ x) = (y ^^ z)) _ _ _
                  have hrew : ∀ w, (I.obs w).getLsbD i₀.val =
                      (w.getLsbD a.val ^^ w.getLsbD m₀.val ^^ w.getLsbD m'.val) := fun w => by
                    have hw := hval w; simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm'] at hw
                    rw [hw]
                    exact (by decide : ∀ x y z : Bool, x = ((x ^^ y ^^ z) ^^ y ^^ z)) _ _ _
                  by_cases ha5 : 5 ≤ a.val
                  · by_cases hm₀5 : 5 ≤ m₀.val
                    · exact hkill_1lo_2hi m' a m₀ (by omega) ha5 hm₀5 hm₀a.symm fun w => by
                        rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ x ^^ y)) _ _ _
                    · have hm'5 : 5 ≤ m'.val := (hnotBothLow m₀ m' hm₀m' hm₀O hm'O).resolve_left hm₀5
                      exact hkill_1lo_2hi m₀ a m' (by omega) ha5 hm'5 hm'a.symm fun w => by
                        rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ x ^^ z)) _ _ _
                  · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                    have hm'5 : 5 ≤ m'.val := (hnotBothLow a m' hm'a.symm haO hm'O).resolve_left ha5
                    exact hkill_1lo_2hi a m₀ m' (by omega) hm₀5 hm'5 hm₀m' hrew
          | obsGuess i j =>
            obtain ⟨m', _, hm'o⟩ := hcov hGguess j
            have hm'a : m' ≠ a := fun h => by rw [h, ha] at hm'o; cases hm'o
            exact obs_ne_xor_seedBits I.hobs i a m' hm'a.symm fun w => by
              have hw := hval w
              rw [boolBin_true, I.tr_obs, I.tr_guess, I.digit_of_output hm'o] at hw
              rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · -- Both `r₀` and `r₁` are unused as outputs, so `O_m = 1, O_o = 5`, and `r₂` is the unique `.mix` output `a ≥ 5`!
        push Not at hr₁out
        have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
          (by rw [huniv]; exact Finset.subset_univ _)
          (fun r hr => by
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact h_earliestMix_isOutput
            · rw [Finset.mem_singleton.mp hr]; exact hr₁out)
        rw [Finset.card_pair hne01] at h2
        have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
        have h5 := hNotObsHigh_of_obs5 hSo5
        let r₂ : Fin I.c.size := ⟨2, by omega⟩
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_a, _, hra⟩ := S_mix_output_is_gate I.c a haS
        have hr₂ : r_a = r₂ := by
          have hne0 : r_a ≠ r₀ := fun h => h_earliestMix_isOutput a (h ▸ hra)
          have hne1 : r_a ≠ r₁ := fun h => hr₁out a (h ▸ hra)
          have hlt : r_a.val < 3 := by omega
          have : r₁.val = 1 := rfl
          exact Fin.ext (show r_a.val = 2 by omega)
        subst hr₂
        have ha5 : 5 ≤ a.val := h5 a (fun h => by
          have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this)
        have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
            ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
          obtain ⟨m, hmS, hmo⟩ := hcov hGguess j
          exact ⟨m, h5 m (fun h => by
              have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this),
            (fun h => by rw [h, hra] at hmo; cases hmo), I.digit_of_output hmo⟩
        obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
        obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
        have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (w.getLsbD m₀.val) := fun w => by
          rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
          exact congrArg _ (hm₀ w)
        have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
          gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
        have hg1 : ∀ w : u64, I.tr w (.gate r₁) = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) :=
          fun w => htr₁ (I.env w)
        obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (huniv ▸ Finset.mem_univ r₂)])
        have hval2 : ∀ w : u64, w.getLsbD a.val =
            boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
          (I.tr_gate_of_output hra w).symm.trans (G₂.trace_eq (I.env w))
        -- Helper: kill `w[a] = u && Y w` whenever `u` is `obs[p]`, `w[m]`, or `r₀`.
        have hkill_and_wire : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size) (Y : u64 → Bool),
            (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ →
            (∀ w, w.getLsbD a.val = (I.tr w u && Y w)) → False := fun u Y hult hne1 heq => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
          · exact I.hobs.obs_and_ne_highBit p a ha5 Y fun w => by simpa [I.tr_obs] using (heq w).symm
          · obtain ⟨m, _, hma, hm⟩ := hU j
            exact highBit_ne_bit_and hma Y fun w => by simpa [I.tr_guess, hm] using heq w
          · have hqlt : q.val < 2 := hult q rfl
            have hq0 : q = r₀ := Fin.ext (by
              have : q ≠ r₁ := fun h => hne1 (congrArg Wire.gate h)
              have : q.val ≠ 1 := fun h => this (Fin.ext h)
              omega)
            subst hq0
            cases isXor₀
            · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val && Y w) fun w => by
                have hw := heq w; rw [hg0, boolBin_false] at hw
                rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
            · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {a, m₀} i₀ (Finset.card_le_two.trans (by norm_num))
                (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                                · exact ha5
                                · rw [Finset.mem_singleton.mp hp]; exact hm₀5)
              have hw := heq w
              rw [hg0, boolBin_true, hi₀1, hhigh a (Finset.mem_insert_self a _),
                hhigh m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                Bool.xor_self, Bool.false_and] at hw
              exact Bool.noConfusion hw
        -- Helper: kill `w[a] = tr r₁` (for `r₂ = r₁ && r₁` or when another term vanishes).
        have hkill_eq_r1 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₁)) → False := fun heq => by
          cases isXor₁ with
          | false =>
            cases hshape₁ with
            | gateGate =>
              exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 isXor₀ fun w => by
                rw [heq w, hg1, boolBin_false, Bool.and_self, hg0]
            | gateObs i =>
              exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [hg1, boolBin_false, I.tr_obs, Bool.and_comm] using (heq w).symm
            | gateGuess j =>
              obtain ⟨m, _, hma, hm⟩ := hU j
              exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [hg1, boolBin_false, I.tr_guess, hm, Bool.and_comm] using heq w
            | obsGuess i j =>
              exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.digit w j) fun w => by
                simpa [hg1, boolBin_false, I.tr_obs, I.tr_guess] using (heq w).symm
          | true =>
            cases hshape₁ with
            | gateGate =>
              exact not_const_highBit a false fun w => by rw [heq w, hg1, boolBin_true, Bool.xor_self]
            | gateObs i =>
              cases isXor₀
              · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
                have hw := heq w
                simp only [hg1, hg0, I.tr_obs, boolBin_true, boolBin_false, hwa, hwm, hi,
                  Bool.and_false, Bool.false_xor] at hw
                exact Bool.noConfusion hw
              · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                  have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                  rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
            | gateGuess j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₀
              · have hw := heq (BitVec.twoPow 64 a.val)
                simp only [hg1, hg0, I.tr_guess, boolBin_true, boolBin_false, hm', twoPow_getLsbD,
                  decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
                  Bool.xor_false] at hw
                exact Bool.noConfusion hw
              · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
                  (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
                  (fun p hp => by
                    rcases Finset.mem_insert.mp hp with rfl | hp
                    · exact ha5
                    rcases Finset.mem_insert.mp hp with rfl | hp
                    · exact hm₀5
                    · rw [Finset.mem_singleton.mp hp]; exact hm'5)
                have hw := heq w
                simp only [hg1, hg0, I.tr_guess, boolBin_true, hm',
                  hlow a (Finset.mem_insert_self a _),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                  hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
                  hi₀, Bool.xor_false] at hw
                exact Bool.noConfusion hw
            | obsGuess i j =>
              obtain ⟨m', hm'5, _, hm'⟩ := hU j
              exact I.hobs.obs_bin_seedBit_impossible ha5 hm'5 true fun w => by
                rw [heq w, hg1, boolBin_true, I.tr_obs, I.tr_guess, hm']; rfl
        cases his2 : G₂.isXor
        · by_cases hL1 : G₂.lhs = .gate r₁
          · by_cases hR1 : G₂.rhs = .gate r₁
            · exact hkill_eq_r1 fun w => by
                simpa [his2, hL1, hR1, boolBin_false, Bool.and_self] using hval2 w
            · exact hkill_and_wire G₂.rhs (fun w => I.tr w G₂.lhs) G₂.rhs_lt hR1 fun w => by
                simpa [his2, boolBin_false, Bool.and_comm] using hval2 w
          · exact hkill_and_wire G₂.lhs (fun w => I.tr w G₂.rhs) G₂.lhs_lt hL1 fun w => by
              simpa [his2, boolBin_false] using hval2 w
        · -- `G₂.isXor = true`: `w[a] = tr lhs ^^ tr rhs`!
          -- Zeroing guess bits used in `r₀, r₁, r₂` collapses `r₀, r₁, r₂` to a small pure-obs formula!
          have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
              I.tr w (.gate r₀) = if isXor₀ then (I.obs w).getLsbD i₀.val else false := fun w hm0 => by
            rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
          -- Helper: on any `S` (`a ∉ S` or `a ∈ S`, all `∈ S` have `≥ 5`), kill collapsed pure-obs formulas!
          have hkill_zero_false : ∀ (Sg : Finset (Fin 64)), a ∉ Sg →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) → w.getLsbD a.val = false) → False :=
            fun Sg haSg h0 => by
              have hw := h0 (BitVec.twoPow 64 a.val) fun m hm => by
                rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haSg hm)]
              rw [twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw; exact Bool.noConfusion hw
          have hkill_zero_bit : ∀ (Sg : Finset (Fin 64)) (p : Fin 64), Sg.card ≤ 4 →
              (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) → w.getLsbD a.val = (I.obs w).getLsbD p.val) →
              False := fun Sg p hSc hSh h0 => by
            obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true (insert a Sg) p
              ((Finset.card_insert_le a Sg).trans (by omega))
              (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                              · exact ha5
                              · exact hSh q hq)
            have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
            rw [hlow a (Finset.mem_insert_self a _), hp1] at hw; exact Bool.noConfusion hw
          have hkill_zero_xor2 : ∀ (Sg : Finset (Fin 64)) (p q : Fin 64), Sg.card ≤ 2 →
              a ∉ Sg → (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) →
                w.getLsbD a.val = ((I.obs w).getLsbD p.val ^^ (I.obs w).getLsbD q.val)) → False :=
            fun Sg p q hSc haSg hSh h0 => by
              by_cases hpq : p = q
              · subst hpq
                exact hkill_zero_false Sg haSg fun w hw => by simpa [Bool.xor_self] using h0 w hw
              · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a Sg) p q
                  ((Finset.card_insert_le a Sg).trans (by omega))
                  (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                  · exact ha5
                                  · exact hSh r hr) hpq
                have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
                rw [hlow a (Finset.mem_insert_self a _)] at hw
                exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
          have hkill_zero_and2 : ∀ (Sg : Finset (Fin 64)) (p q : Fin 64), Sg.card ≤ 2 →
              (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) →
                w.getLsbD a.val = ((I.obs w).getLsbD p.val && (I.obs w).getLsbD q.val)) → False :=
            fun Sg p q hSc hSh h0 => by
              obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and (insert a Sg) p q
                ((Finset.card_insert_le a Sg).trans (by omega))
                (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                · exact ha5
                                · exact hSh r hr)
              have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
              rw [hlow a (Finset.mem_insert_self a _), hp1, hq1] at hw; exact Bool.noConfusion hw
          -- Classify each wire `< r₂` when `r₁` is NOT used vs when `r₁` IS used:
          have hwire_lt : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ k, u = .gate k → k < r₂) →
              (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
              (∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j)) ∨
              u = .gate r₀ ∨ u = .gate r₁ := fun u hult => by
            rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · exact Or.inl ⟨p, rfl⟩
            · exact Or.inr (Or.inl ⟨j, rfl⟩)
            · have hqlt : q.val < 2 := hult q rfl
              rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1
              · exact Or.inr (Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega)))))
              · exact Or.inr (Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by simp [r₁, h1])))))
          -- First: handle `lhs = rhs` (`w[a] = false`)
          by_cases hlr : G₂.lhs = G₂.rhs
          · exact not_const_highBit a false fun w => by
              simpa [his2, hlr, boolBin_true, Bool.xor_self] using hval2 w
          -- Helper: kill `w[a] = tr r₁ ^^ f w` when `f` is `obs[p]`, `w[m]`, or `r₀`!
          have hkill_r1_xor_obs : ∀ (p : Fin 64),
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ (I.obs w).getLsbD p.val)) → False :=
            fun p heq => by
              cases hshape₁ with
              | gateGate =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀} i₀ p (by simp) (by simpa using hm₀a.symm)
                      (by simpa using hm₀5) fun w hw => by
                        have := heq w
                        rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                        simpa using this
                · exact affine1_ne_highBit I.hobs p a false ha5 fun w => by
                    simpa [hg1, boolBin_true, Bool.xor_self, Bool.false_xor, Bool.xor_false] using heq w
              | gateObs i =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa using this
                  · -- `w[a] = ((obs[i₀] ^^ w[m₀]) && obs[i]) ^^ obs[p]`: when `w[m₀] = 0`, `(obs[i₀] && obs[i]) ^^ obs[p]`!
                    by_cases hpi₀ : p = i₀
                    · subst hpi₀
                      by_cases hpi : p = i
                      · subst hpi
                        exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                          have := heq w
                          rw [hg1, boolBin_false, I.tr_obs,
                            hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                          simpa [Bool.and_self, Bool.xor_self] using this
                      · obtain ⟨w, hlow, hp1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i
                          Finset.card_le_two
                          (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                          · exact ha5
                                          · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hpi
                        have hw := heq w
                        rw [hg1, boolBin_false, I.tr_obs,
                          hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                          hlow a (Finset.mem_insert_self a _), hp1, hi0] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hlow, hp1, hi₀0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i₀
                        Finset.card_le_two
                        (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hpi₀
                      have hw := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                        hlow a (Finset.mem_insert_self a _), hp1, hi₀0] at hw
                      exact Bool.noConfusion hw
                · cases isXor₀
                  · exact hkill_zero_xor2 {m₀} i p (by simp) (by simpa using hm₀a.symm)
                      (by simpa using hm₀5) fun w hw => by
                        have := heq w
                        rw [hg1, boolBin_true, I.tr_obs, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                        simpa using this
                  · -- `w[a] = obs[i₀] ^^ w[m₀] ^^ obs[i] ^^ obs[p]`!
                    by_cases h1 : i₀ = i
                    · subst h1
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ x) ^^ z) = (z ^^ y)) _ _ _
                    by_cases h2 : i₀ = p
                    · subst h2
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ z) ^^ x) = (z ^^ y)) _ _ _
                    by_cases h3 : i = p
                    · subst h3
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ z) ^^ z) = (x ^^ y)) _ _ _
                    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m₀ i₀ i p ha5 hm₀5 h1 h2 h3
                    apply hw
                    have h' := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at h'
                    rw [h']; exact (by decide : ∀ x y z u : Bool, ((((x ^^ y) ^^ z) ^^ u) ^^ y) = (x ^^ z ^^ u)) _ _ _ _
              | gateGuess j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_bit {m'} p (by simp) (by simpa using hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (Finset.mem_singleton_self m')] at this
                    simpa using this
                · cases isXor₀
                  · exact hkill_zero_bit {m₀, m'} p (Finset.card_le_two.trans (by omega))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀, m'} i₀ p Finset.card_le_two
                      (by simp [hm₀a.symm, hm'a.symm])
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                      simpa using this
              | obsGuess i j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_bit {m'} p (by simp) (by simpa using hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_singleton_self m')] at this
                    simpa using this
                · exact hkill_zero_xor2 {m'} i p (by simp) (by simpa using hm'a.symm)
                    (by simpa using hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                        hw m' (Finset.mem_singleton_self m')] at this
                      simpa using this
          have hkill_r1_xor_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ a →
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ w.getLsbD m.val)) → False :=
            fun m hm5 hma heq => by
              cases hshape₁ with
              | gateGate =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_bit {m₀, m} i₀ (Finset.card_le_two.trans (by decide))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                · exact hkill_zero_false {m} (by simpa using hma.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, Bool.xor_self, hw m (Finset.mem_singleton_self m)] at this
                    simpa using this
              | gateObs i =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_and2 {m₀, m} i₀ i Finset.card_le_two
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                · cases isXor₀
                  · exact hkill_zero_bit {m₀, m} i (Finset.card_le_two.trans (by decide))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀, m} i₀ i Finset.card_le_two
                      (by simp [hm₀a.symm, hma.symm])
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
              | gateGuess j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_false {m', m} (by simp [hm'a.symm, hma.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m', m} (by simp [hm₀a.symm, hm'a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)))] at this
                      simpa using this
                  · exact hkill_zero_bit {m₀, m', m} i₀
                      (by have := Finset.card_insert_le m₀ {m', m}; have := Finset.card_le_two (a := m') (b := m); omega)
                      (fun q hq => by
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hm₀5
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hm'5
                        · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)))] at this
                      simpa using this
              | obsGuess i j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_false {m', m} (by simp [hm'a.symm, hma.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
                · exact hkill_zero_bit {m', m} i (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm'5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
          have hkill_r1_xor_r0 :
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ I.tr w (.gate r₀))) → False := fun heq => by
            cases hshape₁ with
            | gateGate =>
              cases isXor₁
              · exact not_const_highBit a false fun w => by
                  simpa [hg1, boolBin_false, Bool.and_self, Bool.xor_self] using heq w
              · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 isXor₀ fun w => by
                  simpa [hg1, hg0, boolBin_true, Bool.xor_self, Bool.false_xor] using heq w
            | gateObs i =>
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
                · by_cases hi₀i : i₀ = i
                  · subst hi₀i
                    exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa [Bool.and_self, Bool.xor_self] using this
                  · obtain ⟨w, hlow, hi₀1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} i₀ i
                      Finset.card_le_two
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact ha5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hi₀i
                    have hw := heq w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      hlow a (Finset.mem_insert_self a _), hi₀1, hi0] at hw
                    exact Bool.noConfusion hw
              · exact affine1_ne_highBit I.hobs i a false ha5 fun w => by
                  have hw := heq w; rw [hg1, boolBin_true, I.tr_obs] at hw
                  rw [hw, Bool.xor_false]
                  exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
            | gateGuess j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
                · exact hkill_zero_bit {m₀, m'} i₀ (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
              · exact highBit_ne_boolBin_bits hm'a hm'a false fun w => by
                  have hw := heq w; rw [hg1, boolBin_true, I.tr_guess, hm'] at hw
                  rw [hw, boolBin_false, Bool.and_self]
                  exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
            | obsGuess i j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀, m'} (by simp [hm₀a.symm, hm'a.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
                · exact hkill_zero_bit {m₀, m'} i₀ (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
              · cases isXor₀
                · exact hkill_zero_bit {m₀, m'} i (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
                · exact hkill_zero_xor2 {m₀, m'} i i₀ Finset.card_le_two
                    (by simp [hm₀a.symm, hm'a.symm])
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
          have hkill_r0_xor_obs : ∀ (p : Fin 64),
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ (I.obs w).getLsbD p.val)) → False :=
            fun p heq => by
              cases isXor₀
              · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this; simpa using this
              · exact hkill_zero_xor2 {m₀} i₀ p (by simp) (by simpa using hm₀a.symm)
                  (by simpa using hm₀5) fun w hw => by
                    have := heq w
                    rw [hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this; simpa using this
          have hkill_r0_xor_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ a →
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ w.getLsbD m.val)) → False :=
            fun m hm5 hma heq => by
              cases isXor₀
              · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
              · exact hkill_zero_bit {m₀, m} i₀ (Finset.card_le_two.trans (by decide))
                  (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                  · exact hm₀5
                                  · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
          rcases hwire_lt G₂.lhs G₂.lhs_lt with ⟨p, hL⟩ | ⟨j, hL⟩ | hL | hL <;>
            rcases hwire_lt G₂.rhs G₂.rhs_lt with ⟨q, hR⟩ | ⟨j', hR⟩ | hR | hR
          · exact I.hobs.obs_xor_obs_ne_highBit p q a ha5 fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using (hval2 w).symm
          · obtain ⟨m', hm'5, _, hm'⟩ := hU j'
            exact I.hobs.obs_bin_seedBit_impossible ha5 hm'5 true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, I.tr_guess, hm'] using hval2 w
          · exact hkill_r0_xor_obs p fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval2 w
          · exact hkill_r1_xor_obs p fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval2 w
          · obtain ⟨m, hm5, _, hm⟩ := hU j
            exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · obtain ⟨m, _, hma, hm⟩ := hU j
            obtain ⟨m', _, hm'a, hm'⟩ := hU j'
            exact highBit_ne_boolBin_bits hma hm'a true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, hm'] using hval2 w
          · obtain ⟨m, hm5, hma, hm⟩ := hU j
            exact hkill_r0_xor_seed m hm5 hma fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · obtain ⟨m, hm5, hma, hm⟩ := hU j
            exact hkill_r1_xor_seed m hm5 hma fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · exact hkill_r0_xor_obs q fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using hval2 w
          · obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            exact hkill_r0_xor_seed m' hm'5 hm'a fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm'] using hval2 w
          · exact hlr (hL.trans hR.symm)
          · exact hkill_r1_xor_r0 fun w => by
              simpa [his2, hL, hR, boolBin_true, Bool.xor_comm] using hval2 w
          · exact hkill_r1_xor_obs q fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using hval2 w
          · obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            exact hkill_r1_xor_seed m' hm'5 hm'a fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm'] using hval2 w
          · exact hkill_r1_xor_r0 fun w => by
              simpa [his2, hL, hR, boolBin_true] using hval2 w
          · exact hlr (hL.trans hR.symm)
    · -- `G_m = 2`, `O_m = 1, O_o = 5`, 1 non-mix gate (`G_c = 1` or `G_o = 1` or `G_g = 1`)
      have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
      have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
      have hSm1 : (outputsOf I.c .mix).card = 1 := by omega
      have h5 := hNotObsHigh_of_obs5 hSo5
      obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
      obtain ⟨r₁, hr₁M, ha⟩ := S_mix_output_is_gate I.c a haS
      have ha5 : 5 ≤ a.val := h5 a (fun h => by
        have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this)
      have hne01 : r₀ ≠ r₁ := fun h => h_earliestMix_isOutput a (h ▸ ha)
      have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
          (by rw [Finset.card_pair hne01, hGm2])).symm
      obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
        earliestMixGate_inputs I.c hmin
      have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
          boolBin isXor₀ (I.tr w uObs₀) (I.tr w uGuess₀) := fun w => htr₀ (I.env w)
      obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
      have hval1 : ∀ w : u64, w.getLsbD a.val =
          boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
        (I.tr_gate_of_output ha w).symm.trans (G₁.trace_eq (I.env w))
      by_cases hGg : (gatesOf I.c .guess).card = 0
      · -- `G_g = 0`, so `G_c + G_o = 1`! Every guess wire is a direct seed bit `w[m]` (`5 ≤ m, m ≠ a`).
        have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
            ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
          obtain ⟨m, hmS, hmo⟩ := hcov hGg j
          exact ⟨m, h5 m (fun h => by
              have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this),
            (fun h => by rw [h, ha] at hmo; cases hmo), I.digit_of_output hmo⟩
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 j₀) := by
          rcases wire_cases uGuess₀ with ⟨p, rfl⟩ | ⟨j₀, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess₀; simp at huGuess₀
          · exact ⟨j₀, rfl⟩
          · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr huGuess₀) (Finset.notMem_empty k)
        obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
        have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ (I.tr w uObs₀) (w.getLsbD m₀.val) := fun w => by
          rw [hg0, hj₀, I.tr_guess, hm₀]
        have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 1 := by omega
        -- Every guess-free wire `< r₁` is either `obs[p]` or `ObsDepth1`!
        have hgf_shape : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (wireClass I.c u).hasGuess = false →
            (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
            ObsDepth1 I.obs (fun w => I.tr w u) := fun u hu => by
          rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
          · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
          · right
            by_cases hsc : wireClass I.c (.gate s) = .const
            · exact .const (I.tr 0#64 (.gate s)) fun w =>
                trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
            obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
            have hsng : (wireClass I.c (.gate s)).hasGuess = false := by
              rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
            have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
              ((congrArg WireClass.hasGuess Gs.wireClass_eq.symm).trans hsng)
            have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, v = .gate k → k < s) → (wireClass I.c v).hasGuess = false →
                ∃ p : Fin 64, v = .input (Fin.castAdd _ p) := fun v hvlt hv =>
              (wire_cases_guessFree hv).resolve_right fun ⟨k, hk, hkG⟩ => by
                have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => by
                    have := (mem_gatesOf.mp h1).symm.trans (mem_gatesOf.mp h2); simp at this
                have hcard1 : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
                  rw [Finset.card_union_of_disjoint hdisj]; exact hSmall
                exact lt_irrefl _ ((Finset.card_le_one.mp hcard1 k hkG s hsG) ▸ hvlt k hk)
            obtain ⟨p, hp⟩ := hsub Gs.lhs Gs.lhs_lt hl
            obtain ⟨q, hq⟩ := hsub Gs.rhs Gs.rhs_lt hr
            cases his : Gs.isXor
            · exact .and2 p q fun w => by
                rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_false, hp, hq,
                  ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
            · exact .xor2 p q fun w => by
                rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_true, hp, hq,
                  ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        -- Classify every wire `< r₁` as guess-free, seed bit `w[m]`, or `.gate r₀`!
        have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r₁) →
            ((wireClass I.c u).hasGuess = false ∧
              ((∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                ObsDepth1 I.obs (fun w => I.tr w u))) ∨
            (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w, I.tr w u = w.getLsbD m.val) ∨
            u = .gate r₀ := fun u hult => by
          cases hgu : (wireClass I.c u).hasGuess
          · exact Or.inl ⟨rfl, hgf_shape u hgu⟩
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at hgu; cases hgu
            · exact Or.inr (Or.inl (by
                obtain ⟨m, hm5, hma, hm⟩ := hU j
                exact ⟨m, hm5, hma, fun w => by rw [I.tr_guess, hm]⟩))
            · cases hqo : (wireClass I.c (.gate q)).hasObs
              · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu))
                  (Finset.notMem_empty q)
              · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) :=
                  hGmix_pair ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu)
                rcases Finset.mem_insert.mp hqM with rfl | hq1
                · exact Or.inr (Or.inr rfl)
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
        have huObs₀_shape := hgf_shape uObs₀ (by rw [huObs₀])
        -- Helper: kill `w[a] = f w` where `f` is obs-bit or `ObsDepth1`
        have hkill_gf : ∀ {f : u64 → Bool},
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = f w) → False := fun hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact affine1_ne_highBit I.hobs p a false ha5 fun w => by rw [heq w, hp w, Bool.xor_false]
          · exact obsDepth1_ne_highBit I.hobs ha5 hD heq
        -- Helper: kill `w[a] = f w && Y w` when `f` is obs-bit or `ObsDepth1` (unless `f = const true`)
        have hkill_and_gf : ∀ {f : u64 → Bool} (Y : u64 → Bool),
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = (f w && Y w)) → (∀ w, f w = true) ∨ False := fun Y hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact Or.inr (I.hobs.obs_and_ne_highBit p a ha5 Y fun w => by rw [heq w, hp w])
          · cases hD with
            | const b hb =>
              cases b
              · exact Or.inr (not_const_highBit a false fun w => by rw [heq w, hb w, Bool.false_and])
              · exact Or.inl hb
            | xor2 p q hpq =>
              exact Or.inr (obs_xor_obs_and_ne_highBit I.hobs p q a ha5 Y fun w => by
                rw [heq w, hpq w])
            | and2 p q hpq =>
              exact Or.inr (I.hobs.obs_and_ne_highBit p a ha5
                (fun w => (I.obs w).getLsbD q.val && Y w) fun w => by rw [heq w, hpq w, Bool.and_assoc])
        -- Helper: kill `w[a] = tr r₀`
        have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq => by
          cases isXor₀
          · exact highBit_ne_bit_and hm₀a (fun w => I.tr w uObs₀) fun w => by
              simpa [hg0', boolBin_false, Bool.and_comm] using heq w
          · rcases huObs₀_shape with ⟨p, hp⟩ | hD
            · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                rw [heq w, hg0', boolBin_true, hp w]; rfl
            · cases hD with
              | const b hb =>
                exact not_const_highBit a b fun w => by
                  -- wait `w[a] = b ^^ w[m₀]`: plug `0` and `twoPow a`!
                  have h0 := heq 0#64
                  have h1 := heq (BitVec.twoPow 64 a.val)
                  simp only [hg0', boolBin_true, hb, BitVec.getLsbD_zero, twoPow_getLsbD,
                    decide_true, decide_eq_false hm₀a, Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact (Bool.noConfusion h1 : False).elim
              | xor2 p q hpq =>
                exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                  have hw := heq w; rw [hg0', boolBin_true, hpq w] at hw
                  rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
              | and2 p q hpq =>
                exact obs_and_ne_xor_highBits I.hobs p a m₀ hm₀a.symm ha5 hm₀5
                  (fun w => (I.obs w).getLsbD q.val) fun w => by
                    have hw := heq w; rw [hg0', boolBin_true, hpq w] at hw
                    rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
        -- Helper: kill `w[a] = f w ^^ g w` where `f` is guess-free and `g` is `w[m]`
        have hkill_gf_xor_seed : ∀ {f : u64 → Bool} (m : Fin 64), 5 ≤ m.val → m ≠ a →
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = (f w ^^ w.getLsbD m.val)) → False := fun m hm5 hma hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
              rw [heq w, hp w]; rfl
          · cases hD with
            | const b hb =>
              have h0 := heq 0#64
              have h1 := heq (BitVec.twoPow 64 a.val)
              simp only [hb, BitVec.getLsbD_zero, twoPow_getLsbD, decide_true,
                decide_eq_false hma, Bool.xor_false] at h0 h1
              rw [← h0] at h1; exact Bool.noConfusion h1
            | xor2 p q hpq =>
              exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha5 hm5 hma.symm fun w => by
                have hw := heq w; rw [hpq w] at hw
                rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            | and2 p q hpq =>
              exact obs_and_ne_xor_highBits I.hobs p a m hma.symm ha5 hm5
                (fun w => (I.obs w).getLsbD q.val) fun w => by
                  have hw := heq w; rw [hpq w] at hw
                  rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
        -- Helper: kill `w[a] = f w ^^ tr r₀` where `f` is guess-free!
        -- Notice `G_c + G_o ≤ 1`, so at most ONE non-input obs/const gate exists!
        -- That means if `uObs₀` is a gate `s` AND `f` is a gate `s'`, then `s = s'`!
        -- Even simpler: when `w[m₀] = 0`, `tr r₀` is `0` (if `isXor₀ = false`) or `tr uObs₀` (if `isXor₀ = true`).
        -- Wait: if `isXor₀ = false`, `w[a] = f w` whenever `w[m₀] = 0`!
        -- And if `isXor₀ = true`, `w[a] ^^ w[m₀] = f w ^^ tr uObs₀`!
        have hkill_gf_xor_r0 : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
            (wireClass I.c u).hasGuess = false →
            (∀ w, w.getLsbD a.val = (I.tr w u ^^ I.tr w (.gate r₀))) → False := fun u hu heq => by
          have hfu := hgf_shape u hu
          cases isXor₀
          · -- `w[a] = f w ^^ (tr uObs₀ && w[m₀])`, so when `w[m₀] = 0`, `w[a] = f w`!
            rcases hfu with ⟨p, hp⟩ | hD
            · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m₀} p
                (Finset.card_le_two.trans (by decide))
                (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                · exact ha5
                                · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
              have hw := heq w
              rw [hg0', boolBin_false, hp w, hlow a (Finset.mem_insert_self a _),
                hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                hp1, Bool.and_false, Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · cases hD with
              | const b hb =>
                have h0 := heq 0#64
                have h1 := heq (BitVec.twoPow 64 a.val)
                simp only [hg0', boolBin_false, hb, BitVec.getLsbD_zero, twoPow_getLsbD,
                  decide_true, decide_eq_false hm₀a, Bool.and_false, Bool.xor_false] at h0 h1
                rw [← h0] at h1; exact Bool.noConfusion h1
              | xor2 p q hpq =>
                by_cases hpq' : p = q
                · subst hpq'
                  have hw := heq (BitVec.twoPow 64 a.val)
                  simp only [hg0', boolBin_false, hpq, Bool.xor_self, twoPow_getLsbD,
                    decide_true, decide_eq_false hm₀a, Bool.and_false] at hw
                  exact Bool.noConfusion hw
                · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m₀} p q
                    (Finset.card_le_two.trans (by decide))
                    (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                    · exact ha5
                                    · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                  have hw := heq w
                  rw [hg0', boolBin_false, hpq w, hlow a (Finset.mem_insert_self a _),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                    Bool.and_false, Bool.xor_false] at hw
                  exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
              | and2 p q hpq =>
                obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m₀} p q
                  (Finset.card_le_two.trans (by decide))
                  (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                  · exact ha5
                                  · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                have hw := heq w
                rw [hg0', boolBin_false, hpq w, hlow a (Finset.mem_insert_self a _),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                  hp1, hq1, Bool.and_false, Bool.xor_false] at hw
                exact Bool.noConfusion hw
          · -- `isXor₀ = true`: `w[a] ^^ w[m₀] = tr u ^^ tr uObs₀`!
            -- Since `G_c + G_o ≤ 1`, if BOTH `u` and `uObs₀` are gates, they are the SAME gate (`u = uObs₀`), so `tr u ^^ tr uObs₀ = false`!
            have hxor : ∀ w, (I.tr w u ^^ I.tr w uObs₀) = (w.getLsbD a.val ^^ w.getLsbD m₀.val) := fun w => by
              have hw := heq w; rw [hg0', boolBin_true] at hw
              rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ y) = ((x ^^ (y ^^ z)) ^^ z)) _ _ _
            have hkill_bit_gf : ∀ (p : Fin 64) {f : u64 → Bool},
                ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨ ObsDepth1 I.obs f) →
                (∀ w, ((I.obs w).getLsbD p.val ^^ f w) = (w.getLsbD a.val ^^ w.getLsbD m₀.val)) → False :=
              fun p f hf hfg => by
                rcases hf with ⟨q, hq⟩ | hD
                · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                    simpa [hq w] using hfg w
                · cases hD with
                  | const b hb =>
                    cases b
                    · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hb w, Bool.xor_false] at hw
                        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    · obtain ⟨w, hlow, hp0⟩ := I.hobs.highBits_zero_obs_false {a, m₀} p
                        (Finset.card_le_two.trans (by decide))
                        (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                      have hw := hfg w
                      rw [hb w, hp0, hlow a (Finset.mem_insert_self a _),
                        hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                      exact Bool.noConfusion hw
                  | xor2 q r hqr =>
                    by_cases h1 : p = q
                    · subst h1
                      exact I.hobs.obs_bin_seedBit_impossible (i := r) ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w] at hw
                        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hw
                        rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    by_cases h2 : p = r
                    · subst h2
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w] at hw
                        rw [boolBin_true]
                        have h' : (I.obs w).getLsbD q.val = (w.getLsbD a.val ^^ w.getLsbD m₀.val) := by
                          rw [← hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (y ^^ x))) _ _
                        rw [h']; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    by_cases h3 : q = r
                    · subst h3
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w, Bool.xor_self, Bool.xor_false] at hw
                        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m₀ p q r ha5 hm₀5 h1 h2 h3
                    apply hw
                    have h' := hfg w; rw [hqr w, ← Bool.xor_assoc] at h'; exact h'.symm
                  | and2 q r hqr =>
                    by_cases hpq : p = q
                    · subst hpq
                      by_cases hpr : p = r
                      · subst hpr
                        have hw := hfg (BitVec.twoPow 64 a.val)
                        simp only [hqr, Bool.and_self, Bool.xor_self, twoPow_getLsbD,
                          decide_true, decide_eq_false hm₀a, Bool.xor_false] at hw
                        exact Bool.noConfusion hw
                      · obtain ⟨w, hlow, hp1, hr0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p r
                          Finset.card_le_two
                          (fun s hs => by rcases Finset.mem_insert.mp hs with rfl | hs
                                          · exact ha5
                                          · rw [Finset.mem_singleton.mp hs]; exact hm₀5) hpr
                        have hw := hfg w
                        rw [hqr w, hp1, hr0, hlow a (Finset.mem_insert_self a _),
                          hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hlow, hp1, hq0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p q
                        Finset.card_le_two
                        (fun s hs => by rcases Finset.mem_insert.mp hs with rfl | hs
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hs]; exact hm₀5) hpq
                      have hw := hfg w
                      rw [hqr w, hp1, hq0, hlow a (Finset.mem_insert_self a _),
                        hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                      exact Bool.noConfusion hw
            rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
            · exact hkill_bit_gf p huObs₀_shape fun w => by simpa [I.tr_obs] using hxor w
            · rcases wire_cases_guessFree (by rw [huObs₀] : (wireClass I.c uObs₀).hasGuess = false) with
                ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
              · exact hkill_bit_gf p hfu fun w => by
                  simpa [hp, I.tr_obs, Bool.xor_comm] using hxor w
              · have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => by
                    have := (mem_gatesOf.mp h1).symm.trans (mem_gatesOf.mp h2); simp at this
                have hcard1 : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
                  rw [Finset.card_union_of_disjoint hdisj]; exact hSmall
                have hss : s = s' := Finset.card_le_one.mp hcard1 s hsG s' hs'G
                have hw := hxor (BitVec.twoPow 64 a.val)
                simp only [hs', hss, Bool.xor_self, twoPow_getLsbD, decide_true,
                  decide_eq_false hm₀a, Bool.xor_false] at hw
                exact Bool.noConfusion hw
        -- Now dispatch `G₁.isXor` on `G₁.lhs, G₁.rhs`!
        cases his1 : G₁.isXor
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨_, hL⟩ | ⟨m, _, hma, hL⟩ | hL
          · rcases hkill_and_gf (fun w => I.tr w G₁.rhs) hL
                (fun w => by simpa [his1, boolBin_false] using hval1 w) with hL1 | hF
            · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨_, hR⟩ | ⟨m', _, hm'a, hR⟩ | hR
              · exact hkill_gf hR fun w => by rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and]
              · exact highBit_ne_boolBin_bits hm'a hm'a false fun w => by
                  rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and, hR w, boolBin_false, Bool.and_self]
              · exact hkill_eq_r0 fun w => by
                  rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and, hR]
            · exact hF
          · exact highBit_ne_bit_and hma (fun w => I.tr w G₁.rhs) fun w => by
              simpa [his1, boolBin_false, hL w] using hval1 w
          · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨_, hR⟩ | ⟨m', _, hm'a, hR⟩ | hR
            · rcases hkill_and_gf (fun w => I.tr w G₁.lhs) hR
                  (fun w => by simpa [his1, boolBin_false, Bool.and_comm] using hval1 w) with hR1 | hF
              · exact hkill_eq_r0 fun w => by
                  rw [hval1 w, his1, boolBin_false, hR1 w, Bool.and_true, hL]
              · exact hF
            · exact highBit_ne_bit_and hm'a (fun w => I.tr w G₁.lhs) fun w => by
                simpa [his1, boolBin_false, hR w, Bool.and_comm] using hval1 w
            · exact hkill_eq_r0 fun w => by
                simpa [his1, hL, hR, boolBin_false, Bool.and_self] using hval1 w
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨hLng, hL⟩ | ⟨m, hm5, hma, hL⟩ | hL <;>
            rcases harg1 G₁.rhs G₁.rhs_lt with ⟨hRng, hR⟩ | ⟨m', hm'5, hm'a, hR⟩ | hR
          · exact obsDepth1_bin_ne_highBit I.hobs ha5 true hL hR fun w => by
              simpa [his1] using hval1 w
          · exact hkill_gf_xor_seed m' hm'5 hm'a hL fun w => by
              simpa [his1, boolBin_true, hR w] using hval1 w
          · exact hkill_gf_xor_r0 G₁.lhs hLng fun w => by simpa [his1, hR, boolBin_true] using hval1 w
          · exact hkill_gf_xor_seed m hm5 hma hR fun w => by
              simpa [his1, boolBin_true, hL w, Bool.xor_comm] using hval1 w
          · exact highBit_ne_boolBin_bits hma hm'a true fun w => by
              simpa [his1, boolBin_true, hL w, hR w] using hval1 w
          · cases isXor₀
            · have hw := hval1 (BitVec.twoPow 64 a.val)
              simp only [his1, hR, boolBin_true, hL, hg0', boolBin_false, twoPow_getLsbD,
                decide_true, decide_eq_false hma, decide_eq_false hm₀a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · -- `w[a] = w[m] ^^ tr uObs₀ ^^ w[m₀]`: when `w[m] = w[m₀] = w[a] = 0`, `tr uObs₀ = 0`!
              rcases huObs₀_shape with ⟨p, hp⟩ | hD
              · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m, m₀} p
                  (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                  (fun q hq => by
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact ha5
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact hm5
                    · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                have hw := hval1 w
                rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hp w,
                  hlow a (Finset.mem_insert_self a _),
                  hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                  hp1] at hw
                exact Bool.noConfusion hw
              · cases hD with
                | const b hb =>
                  have h0 := hval1 0#64
                  have h1 := hval1 (BitVec.twoPow 64 a.val)
                  simp only [his1, hR, boolBin_true, hL, hg0', hb, BitVec.getLsbD_zero,
                    twoPow_getLsbD, decide_true, decide_eq_false hma, decide_eq_false hm₀a,
                    Bool.false_xor, Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact Bool.noConfusion h1
                | xor2 p q hpq =>
                  by_cases hpq' : p = q
                  · subst hpq'
                    have hw := hval1 (BitVec.twoPow 64 a.val)
                    simp only [his1, hR, boolBin_true, hL, hg0', hpq, Bool.xor_self,
                      twoPow_getLsbD, decide_true, decide_eq_false hma, decide_eq_false hm₀a] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m, m₀} p q
                      (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                      (fun r hr => by
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact ha5
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact hm5
                        · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                    have hw := hval1 w
                    rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hpq w,
                      hlow a (Finset.mem_insert_self a _),
                      hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                      hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      Bool.false_xor, Bool.xor_false] at hw
                    exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
                | and2 p q hpq =>
                  obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m, m₀} p q
                    (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                    (fun r hr => by
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact ha5
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact hm5
                      · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                  have hw := hval1 w
                  rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hpq w,
                    hlow a (Finset.mem_insert_self a _),
                    hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hp1, hq1] at hw
                  exact Bool.noConfusion hw
          · exact hkill_gf_xor_r0 G₁.rhs hRng fun w => by
              simpa [his1, hL, boolBin_true, Bool.xor_comm] using hval1 w
          · cases isXor₀
            · have hw := hval1 (BitVec.twoPow 64 a.val)
              simp only [his1, hL, boolBin_true, hR, hg0', boolBin_false, twoPow_getLsbD,
                decide_true, decide_eq_false hm'a, decide_eq_false hm₀a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · rcases huObs₀_shape with ⟨p, hp⟩ | hD
              · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m', m₀} p
                  (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                  (fun q hq => by
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact ha5
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact hm'5
                    · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                have hw := hval1 w
                rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hp w,
                  hlow a (Finset.mem_insert_self a _),
                  hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                  hp1] at hw
                exact Bool.noConfusion hw
              · cases hD with
                | const b hb =>
                  have h0 := hval1 0#64
                  have h1 := hval1 (BitVec.twoPow 64 a.val)
                  simp only [his1, hL, boolBin_true, hR, hg0', hb, BitVec.getLsbD_zero,
                    twoPow_getLsbD, decide_true, decide_eq_false hm'a, decide_eq_false hm₀a,
                    Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact Bool.noConfusion h1
                | xor2 p q hpq =>
                  by_cases hpq' : p = q
                  · subst hpq'
                    have hw := hval1 (BitVec.twoPow 64 a.val)
                    simp only [his1, hL, boolBin_true, hR, hg0', hpq, Bool.xor_self,
                      twoPow_getLsbD, decide_true, decide_eq_false hm'a, decide_eq_false hm₀a] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m', m₀} p q
                      (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                      (fun r hr => by
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact ha5
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact hm'5
                        · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                    have hw := hval1 w
                    rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hpq w,
                      hlow a (Finset.mem_insert_self a _),
                      hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                      hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      Bool.xor_false, Bool.xor_false] at hw
                    exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
                | and2 p q hpq =>
                  obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m', m₀} p q
                    (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                    (fun r hr => by
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact ha5
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact hm'5
                      · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                  have hw := hval1 w
                  rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hpq w,
                    hlow a (Finset.mem_insert_self a _),
                    hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hp1, hq1] at hw
                  exact Bool.noConfusion hw
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL, hR, boolBin_true, Bool.xor_self] using hval1 w
      · -- `G_g = 1`, `G_c = G_o = 0`, `G_m = 2`!
        have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
        have hGc0 : (gatesOf I.c .const).card = 0 := by omega
        have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
        have hObs_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            wireClass I.c u = .obs → ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hu => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨p, rfl⟩
          · rw [wireClass_natAdd] at hu; simp at hu
          · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hu) (Finset.notMem_empty k)
        obtain ⟨i₀, hi₀⟩ := hObs_in uObs₀ huObs₀
        have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
          rw [hg0, hi₀, I.tr_obs]
        have hclear : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, wireClass I.c u = .guess →
            ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ a ∉ S ∧ (∀ k ∈ S, 5 ≤ k.val) ∧
              ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w u = false := fun u hu => by
          obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
            h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl u hu
          refine ⟨S, by omega, fun haS' => ?_, fun k hk => h5 k (fun h => by
              have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this), hZ⟩
          have := (mem_outputsOf.mp (hSsub haS')).symm.trans (mem_outputsOf.mp haS); simp at this
        obtain ⟨S₀, hS₀c, haS₀, hS₀h, hZ₀⟩ := hclear uGuess₀ huGuess₀
        have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r₁) →
            (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
            (wireClass I.c u = .guess) ∨
            u = .gate r₀ := fun u hult => by
          cases hcu : wireClass I.c u with
          | mk ho hg =>
            cases ho <;> cases hg
            · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
              · rw [wireClass_castAdd] at hcu; simp at hcu
              · rw [wireClass_natAdd] at hcu; simp at hcu
              · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hcu) (Finset.notMem_empty k)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (hObs_in u hcu)
            · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [wireClass_castAdd] at hcu; simp at hcu
              · rw [wireClass_natAdd] at hcu; simp at hcu
              · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) :=
                  hGmix_pair ▸ mem_gatesOf.mpr hcu
                rcases Finset.mem_insert.mp hqM with rfl | hq1
                · exact Or.inr (Or.inr rfl)
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
        have hkill_and_guess : ∀ u (Y : u64 → Bool), wireClass I.c u = .guess →
            (∀ w, w.getLsbD a.val = (I.tr w u && Y w)) → False := fun u Y hu heq => by
          obtain ⟨S, _, haS, _, hZ⟩ := hclear u hu
          have hw := heq (BitVec.twoPow 64 a.val)
          have hZ0 : I.tr (BitVec.twoPow 64 a.val) u = false := hZ _ fun k hk => by
            rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS hk)]
          rw [hZ0, Bool.false_and, twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
          exact Bool.noConfusion hw
        have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq =>
          I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 isXor₀ (fun w => I.tr w uGuess₀) S₀
            (by omega) hS₀h hZ₀ fun w => (heq w).trans (hg0' w)
        have hkill_r0_xor_obs : ∀ (p : Fin 64),
            (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ (I.obs w).getLsbD p.val)) → False :=
          fun p heq => by
            cases isXor₀
            · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true (insert a S₀) p
                ((Finset.card_insert_le a S₀).trans (by omega))
                (fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk
                                · exact ha5
                                · exact hS₀h k hk)
              have hw := heq w
              rw [hg0', boolBin_false, hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                hlow a (Finset.mem_insert_self a _), hp1, Bool.and_false, Bool.false_xor] at hw
              exact Bool.noConfusion hw
            · by_cases hp : i₀ = p
              · subst hp
                have hw := heq (BitVec.twoPow 64 a.val)
                have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess₀ = false := hZ₀ _ fun k hk => by
                  rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₀ hk)]
                rw [hg0', boolBin_true, hZ0, Bool.xor_false, Bool.xor_self,
                  twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
                exact Bool.noConfusion hw
              · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a S₀) i₀ p
                  ((Finset.card_insert_le a S₀).trans (by omega))
                  (fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk
                                  · exact ha5
                                  · exact hS₀h k hk) hp
                have hw := heq w
                rw [hg0', boolBin_true, hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                  hlow a (Finset.mem_insert_self a _), Bool.xor_false] at hw
                exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
        have hkill_r0_xor_guess : ∀ u, wireClass I.c u = .guess →
            (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ I.tr w u)) → False := fun u hu heq => by
          obtain ⟨S₁, hS₁c, haS₁, hS₁h, hZ₁⟩ := hclear u hu
          cases isXor₀
          · have hw := heq (BitVec.twoPow 64 a.val)
            have h0 : I.tr (BitVec.twoPow 64 a.val) uGuess₀ = false := hZ₀ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₀ hk)]
            have h1 : I.tr (BitVec.twoPow 64 a.val) u = false := hZ₁ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₁ hk)]
            rw [hg0', boolBin_false, h0, h1, Bool.and_false, Bool.xor_false,
              twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true (insert a (S₀ ∪ S₁)) i₀
              ((Finset.card_insert_le a _).trans (by have := Finset.card_union_le S₀ S₁; omega))
              (fun k hk => by
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact ha5
                rcases Finset.mem_union.mp hk with hk | hk
                · exact hS₀h k hk
                · exact hS₁h k hk)
            have hw := heq w
            rw [hg0', boolBin_true,
              hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))),
              hZ₁ w (fun k hk => hlow k (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))),
              hlow a (Finset.mem_insert_self a _), hi₀1] at hw
            exact Bool.noConfusion hw
        cases his1 : G₁.isXor
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hL⟩ | hL | hL
          · exact I.hobs.obs_and_ne_highBit p a ha5 (fun w => I.tr w G₁.rhs) fun w => by
              simpa [his1, hL, boolBin_false, I.tr_obs] using (hval1 w).symm
          · exact hkill_and_guess G₁.lhs (fun w => I.tr w G₁.rhs) hL fun w => by
              simpa [his1, boolBin_false] using hval1 w
          · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hR⟩ | hR | hR
            · exact I.hobs.obs_and_ne_highBit q a ha5 (fun w => I.tr w G₁.lhs) fun w => by
                simpa [his1, hR, boolBin_false, I.tr_obs, Bool.and_comm] using (hval1 w).symm
            · exact hkill_and_guess G₁.rhs (fun w => I.tr w G₁.lhs) hR fun w => by
                simpa [his1, boolBin_false, Bool.and_comm] using hval1 w
            · exact hkill_eq_r0 fun w => by
                simpa [his1, hL, hR, boolBin_false, Bool.and_self] using hval1 w
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hL⟩ | hL | hL <;>
            rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hR⟩ | hR | hR
          · exact I.hobs.obs_xor_obs_ne_highBit p q a ha5 fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs] using (hval1 w).symm
          · obtain ⟨S₁, hS₁c, _, hS₁h, hZ₁⟩ := hclear G₁.rhs hR
            exact I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 true (fun w => I.tr w G₁.rhs) S₁
              (by omega) hS₁h hZ₁ fun w => by simpa [his1, hL, boolBin_true, I.tr_obs] using hval1 w
          · exact hkill_r0_xor_obs p fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval1 w
          · obtain ⟨S₁, hS₁c, _, hS₁h, hZ₁⟩ := hclear G₁.lhs hL
            exact I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 true (fun w => I.tr w G₁.lhs) S₁
              (by omega) hS₁h hZ₁ fun w => by
                simpa [his1, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval1 w
          · obtain ⟨S₁, _, haS₁, _, hZ₁⟩ := hclear G₁.lhs hL
            obtain ⟨S₂, _, haS₂, _, hZ₂⟩ := hclear G₁.rhs hR
            have hw := hval1 (BitVec.twoPow 64 a.val)
            have h1 : I.tr (BitVec.twoPow 64 a.val) G₁.lhs = false := hZ₁ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₁ hk)]
            have h2 : I.tr (BitVec.twoPow 64 a.val) G₁.rhs = false := hZ₂ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₂ hk)]
            rw [his1, boolBin_true, h1, h2, Bool.xor_false, twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
            exact Bool.noConfusion hw
          · exact hkill_r0_xor_guess G₁.lhs hL fun w => by
              simpa [his1, hR, boolBin_true, Bool.xor_comm] using hval1 w
          · exact hkill_r0_xor_obs q fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs] using hval1 w
          · exact hkill_r0_xor_guess G₁.rhs hR fun w => by
              simpa [his1, hL, boolBin_true] using hval1 w
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL, hR, boolBin_true, Bool.xor_self] using hval1 w

/-! ### Shared helpers for `OneSlack` and `TwoSlack` -/

/-- The seed `allOnes ^^^ 2^a` has every bit set except bit `a`. -/
lemma allOnesXorTwoPow_getLsbD (a x : Fin 64) :
    (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD x.val = decide (x ≠ a) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true, twoPow_getLsbD,
    Bool.true_xor]
  by_cases hxa : x = a <;> simp [hxa]

/-- Bits of the all-ones seed with two bits `a ≠ b` cleared. -/
lemma allOnesXorTwoPow₂_getLsbD {a b : Fin 64} (hab : a ≠ b) (x : Fin 64) :
    (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val).getLsbD x.val =
      decide (x ≠ a ∧ x ≠ b) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true, twoPow_getLsbD,
    Bool.true_xor]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

lemma digitBits_forbid_pair_of_allTrue (rs : List ℕ) (M : ℕ)
    (J : Finset (Fin (digitWidth rs))) (hle : rs.prod ≤ 2 ^ (M + 2))
    (hcard : J.card = M) (hW : M + 2 < digitWidth rs)
    {α β : Fin (digitWidth rs)} (hα : α ∉ J) (hβ : β ∉ J) (hαβ : α ≠ β) :
    ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
      ¬ (digitBits rs g α = true ∧ digitBits rs g β = true) := by
  intro g hg ⟨h1, h2⟩
  let S : Finset (Fin (digitWidth rs)) := insert α (insert β J)
  have hScard : S.card = M + 2 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hαβ, hα⟩),
      Finset.card_insert_of_notMem hβ, hcard]
  have hSall : ∀ j ∈ S, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h2
    · exact hg j hj
  have hgt := (digitBits_allTrue_bound rs S g hSall).2 (by omega)
  rw [hScard] at hgt
  omega

/-- A wire expression relative to a high target bit `b` (`5 ≤ b.val`), used to discharge
`w[b] = boolBin isXor (f w) (g w)` uniformly across `OneSlack` and `TwoSlack`. -/
inductive LinTerm (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop
  | const (c : Bool) : (∀ w, f w = c) → LinTerm obs b f
  | obsBit (p : Fin 64) : (∀ w, f w = (obs w).getLsbD p.val) → LinTerm obs b f
  | obsXor (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → LinTerm obs b f
  | obsAnd (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → LinTerm obs b f
  | seedZero (S : Finset (Fin 64)) :
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → LinTerm obs b f
  | seed1XorObs (a p : Fin 64) :
      5 ≤ a.val → a ≠ b →
      (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) → LinTerm obs b f

lemma linTerm_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {f : u64 → Bool} (hf : LinTerm obs b f)
    (heq : ∀ w : u64, w.getLsbD b.val = f w) : False := by
  cases hf with
  | const c hc => exact not_const_highBit b c fun w => (heq w).trans (hc w)
  | obsBit p hp =>
    exact affine1_ne_highBit hobs p b false hb5 fun w => by rw [heq w, hp w, Bool.xor_false]
  | obsXor p q hpq =>
    exact affine2_ne_highBit hobs p q b false hb5 fun w => by rw [heq w, hpq w, Bool.xor_false]
  | obsAnd p q hpq =>
    exact hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val)
      fun w => ((heq w).trans (hpq w)).symm
  | seedZero S _ hbS _ hZ =>
    have hw := heq (BitVec.twoPow 64 b.val)
    rw [hZ _ (fun x hx => by
      rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
      twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
    exact Bool.noConfusion hw
  | seed1XorObs a p ha5 _ hap =>
    exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
      rw [heq w, hap w, boolBin_true, Bool.xor_comm]

lemma linTerm_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : LinTerm obs b f) (hg : LinTerm obs b g)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  have hAnd : ∀ {u v : u64 → Bool}, LinTerm obs b u →
      (∀ w, w.getLsbD b.val = (u w && v w)) → (∀ w, u w = true) ∨ False := by
    intro u v hu huv
    cases hu with
    | const c hc =>
      cases c
      · exact Or.inr (not_const_highBit b false fun w => by rw [huv w, hc w, Bool.false_and])
      · exact Or.inl hc
    | obsBit p hp => exact Or.inr (hobs.obs_and_ne_highBit p b hb5 v fun w => by rw [huv w, hp w])
    | obsXor p q hpq =>
      exact Or.inr (obs_xor_obs_and_ne_highBit hobs p q b hb5 v fun w => by rw [huv w, hpq w])
    | obsAnd p q hpq =>
      exact Or.inr (hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val && v w)
        fun w => by rw [huv w, hpq w, Bool.and_assoc])
    | seedZero S _ hbS _ hZ =>
      right
      have hw := huv (BitVec.twoPow 64 b.val)
      rw [hZ _ (fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
        Bool.false_and, twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
      exact Bool.noConfusion hw
    | seed1XorObs a p ha5 _ hap =>
      right
      obtain ⟨w, hhigh, hp1⟩ := hobs.highBits_one_obs_true {b, a} p (Finset.card_le_two.trans (by norm_num))
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · rw [Finset.mem_singleton.mp hx]; exact ha5)
      have hw := huv w
      rw [hap w, hhigh b (Finset.mem_insert_self b _),
        hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1,
        Bool.xor_self, Bool.false_and] at hw
      exact Bool.noConfusion hw
  have hZeroFalse : ∀ (S : Finset (Fin 64)), b ∉ S →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = false) → False :=
    fun S hbS h0 => by
      have hw := h0 (BitVec.twoPow 64 b.val) fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]
      rw [twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
      exact Bool.noConfusion hw
  have hZeroConst : ∀ (S : Finset (Fin 64)) (c : Bool), b ∉ S →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = c) → False :=
    fun S c hbS hc => by
      have h0 := hc 0#64 (fun _ _ => BitVec.getLsbD_zero)
      have h1 := hc (BitVec.twoPow 64 b.val) fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]
      rw [BitVec.getLsbD_zero] at h0
      rw [twoPow_getLsbD, decide_eq_true (rfl : b = b)] at h1
      rw [← h0] at h1; exact Bool.noConfusion h1
  have hZeroObs : ∀ (S : Finset (Fin 64)) (p : Fin 64), S.card ≤ 4 →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = (obs w).getLsbD p.val) →
      False := fun S p hSc hSh h0 => by
    obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true (insert b S) p
      ((Finset.card_insert_le b S).trans (by omega))
      (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                      · exact hb5
                      · exact hSh x hx)
    have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
    rw [hlow b (Finset.mem_insert_self b _), hp1] at hw
    exact Bool.noConfusion hw
  have hZeroXor2 : ∀ (S : Finset (Fin 64)) (p q : Fin 64), S.card ≤ 2 → b ∉ S →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) →
        w.getLsbD b.val = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → False :=
    fun S p q hSc hbS hSh h0 => by
      by_cases hpq : p = q
      · subst hpq
        exact hZeroFalse S hbS fun w hw => by simpa [Bool.xor_self] using h0 w hw
      · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor (insert b S) p q
          ((Finset.card_insert_le b S).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · exact hSh x hx) hpq
        have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
        rw [hlow b (Finset.mem_insert_self b _)] at hw
        exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
  have hZeroAnd2 : ∀ (S : Finset (Fin 64)) (p q : Fin 64), S.card ≤ 2 →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) →
        w.getLsbD b.val = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → False :=
    fun S p q hSc hSh h0 => by
      obtain ⟨w, hlow, hp1, hq1⟩ := hobs.highBits_zero_obs_and (insert b S) p q
        ((Finset.card_insert_le b S).trans (by omega))
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · exact hSh x hx)
      have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
      rw [hlow b (Finset.mem_insert_self b _), hp1, hq1] at hw
      exact Bool.noConfusion hw
  have hSeed1XorObsAnd : ∀ (a p q r : Fin 64), 5 ≤ a.val → a ≠ b →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^
        ((obs w).getLsbD q.val && (obs w).getLsbD r.val))) → False := fun a p q r ha5 hab h0 => by
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr
        exact hZeroFalse {a} (by simpa using hab.symm) fun w hw => by
          have := h0 w; rw [hw a (Finset.mem_singleton_self a), Bool.false_xor, Bool.and_self,
            Bool.xor_self] at this; exact this
      · obtain ⟨w, hlow, hp1, hr0⟩ := hobs.highBits_zero_obs_true_false {b, a} p r
          Finset.card_le_two
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · rw [Finset.mem_singleton.mp hx]; exact ha5) hpr
        have hw := h0 w
        rw [hlow b (Finset.mem_insert_self b _),
          hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1, hr0] at hw
        exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hp1, hq0⟩ := hobs.highBits_zero_obs_true_false {b, a} p q
        Finset.card_le_two
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · rw [Finset.mem_singleton.mp hx]; exact ha5) hpq
      have hw := h0 w
      rw [hlow b (Finset.mem_insert_self b _),
        hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1, hq0] at hw
      exact Bool.noConfusion hw
  have hSeed1XorObsXor : ∀ (a p q r : Fin 64), 5 ≤ a.val →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^
        ((obs w).getLsbD q.val ^^ (obs w).getLsbD r.val))) → False := fun a p q r ha5 h0 => by
    by_cases h1 : p = q
    · subst h1
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (y ^^ z)) = (z ^^ x)) _ _ _
    by_cases h2 : p = r
    · subst h2
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (z ^^ y)) = (z ^^ x)) _ _ _
    by_cases h3 : q = r
    · subst h3
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (z ^^ z)) = (y ^^ x)) _ _ _
    obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits b a p q r hb5 ha5 h1 h2 h3
    apply hw
    rw [h0 w]
    exact (by decide : ∀ x y z u : Bool, (((x ^^ y) ^^ (z ^^ u)) ^^ x) = (y ^^ z ^^ u)) _ _ _ _
  have hSeed1XorConst : ∀ (a p : Fin 64) (c : Bool), 5 ≤ a.val →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^ c)) → False :=
    fun a p c ha5 h0 => by
      cases c
      · exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
          rw [h0 w, Bool.xor_false, boolBin_true, Bool.xor_comm]
      · obtain ⟨w, hlow, hp0⟩ := hobs.highBits_zero_obs_false {b, a} p
          (Finset.card_le_two.trans (by decide))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · rw [Finset.mem_singleton.mp hx]; exact ha5)
        have hw := h0 w
        rw [hlow b (Finset.mem_insert_self b _),
          hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp0] at hw
        exact Bool.noConfusion hw
  cases isXor
  · rcases hAnd hf (fun w => by simpa [boolBin_false] using heq w) with hf1 | hF
    · exact linTerm_ne_highBit hobs hb5 hg fun w => by
        rw [heq w, boolBin_false, hf1 w, Bool.true_and]
    · exact hF
  · cases hf with
    | const c₁ hc₁ =>
      cases hg with
      | const c₂ hc₂ =>
        exact not_const_highBit b (c₁ ^^ c₂) fun w => by rw [heq w, boolBin_true, hc₁ w, hc₂ w]
      | obsBit p hp =>
        exact affine1_ne_highBit hobs p b c₁ hb5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hp w, Bool.xor_comm]
      | obsXor p q hpq =>
        exact affine2_ne_highBit hobs p q b c₁ hb5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hpq w, Bool.xor_comm]
      | obsAnd p q hpq =>
        exact const_xor_and_ne_highBit hobs c₁ p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by rw [heq w, boolBin_true, hc₁ w, hpq w]
      | seedZero S _ hbS _ hZ =>
        exact hZeroConst S c₁ hbS fun w hw => by
          rw [heq w, boolBin_true, hc₁ w, hZ w hw, Bool.xor_false]
      | seed1XorObs a p ha5 _ hap =>
        exact hSeed1XorConst a p c₁ ha5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hap w, Bool.xor_comm]
    | obsBit p hp =>
      cases hg with
      | const c₂ hc₂ =>
        exact affine1_ne_highBit hobs p b c₂ hb5 fun w => by rw [heq w, boolBin_true, hp w, hc₂ w]
      | obsBit q hq =>
        exact affine2_ne_highBit hobs p q b false hb5 fun w => by
          rw [heq w, boolBin_true, hp w, hq w, Bool.xor_false]
      | obsXor q r hqr =>
        exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
          rw [heq w, boolBin_true, hp w, hqr w, ← Bool.xor_assoc, Bool.xor_false]
      | obsAnd q r hqr =>
        exact obs_xor_and_ne_highBit hobs false p q b hb5
          (fun w => (obs w).getLsbD r.val) fun w => by
            rw [heq w, boolBin_true, hp w, hqr w, Bool.xor_false]
      | seedZero S hSc _ hSh hZ =>
        exact hZeroObs S p (by omega) hSh fun w hw => by
          rw [heq w, boolBin_true, hp w, hZ w hw, Bool.xor_false]
      | seed1XorObs a q ha5 hab haq =>
        exact hZeroXor2 {a} p q (by simp)
          (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
            rw [heq w, boolBin_true, hp w, haq w, hw a (Finset.mem_singleton_self a), Bool.false_xor]
    | obsXor p q hpq =>
      cases hg with
      | const c₂ hc₂ =>
        exact affine2_ne_highBit hobs p q b c₂ hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hc₂ w]
      | obsBit r hr =>
        exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hr w, Bool.xor_false]
      | obsXor r s hrs =>
        exact affine4_ne_highBit hobs p q r s b false hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hrs w, ← Bool.xor_assoc, Bool.xor_false]
      | obsAnd r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs p q r b hb5
          (fun w => (obs w).getLsbD s.val) fun w => by rw [heq w, boolBin_true, hpq w, hrs w]
      | seedZero S hSc hbS hSh hZ =>
        exact hZeroXor2 S p q hSc hbS hSh fun w hw => by
          rw [heq w, boolBin_true, hpq w, hZ w hw, Bool.xor_false]
      | seed1XorObs a r ha5 _ har =>
        exact hSeed1XorObsXor a r p q ha5 fun w => by
          rw [heq w, boolBin_true, hpq w, har w, Bool.xor_comm]
    | obsAnd p q hpq =>
      cases hg with
      | const c₂ hc₂ =>
        exact const_xor_and_ne_highBit hobs c₂ p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hc₂ w, Bool.xor_comm]
      | obsBit r hr =>
        exact obs_xor_and_ne_highBit hobs false r p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hr w, Bool.xor_comm, Bool.xor_false]
      | obsXor r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs r s p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hrs w, Bool.xor_comm]
      | obsAnd r s hrs =>
        exact and_xor_and_ne_highBit hobs p r b hb5
          (fun w => (obs w).getLsbD q.val) (fun w => (obs w).getLsbD s.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hrs w]
      | seedZero S hSc _ hSh hZ =>
        exact hZeroAnd2 S p q hSc hSh fun w hw => by
          rw [heq w, boolBin_true, hpq w, hZ w hw, Bool.xor_false]
      | seed1XorObs a r ha5 hab har =>
        exact hSeed1XorObsAnd a r p q ha5 hab fun w => by
          rw [heq w, boolBin_true, hpq w, har w, Bool.xor_comm]
    | seedZero S₁ hS₁c hbS₁ hS₁h hZ₁ =>
      cases hg with
      | const c₂ hc₂ =>
        exact hZeroConst S₁ c₂ hbS₁ fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hc₂ w, Bool.false_xor]
      | obsBit q hq =>
        exact hZeroObs S₁ q (by omega) hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hq w, Bool.false_xor]
      | obsXor q r hqr =>
        exact hZeroXor2 S₁ q r hS₁c hbS₁ hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hqr w, Bool.false_xor]
      | obsAnd q r hqr =>
        exact hZeroAnd2 S₁ q r hS₁c hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hqr w, Bool.false_xor]
      | seedZero S₂ _ hbS₂ _ hZ₂ =>
        exact hZeroFalse (S₁ ∪ S₂) (by rw [Finset.mem_union, not_or]; exact ⟨hbS₁, hbS₂⟩)
          fun w hw => by
            rw [heq w, boolBin_true,
              hZ₁ w (fun x hx => hw x (Finset.mem_union_left _ hx)),
              hZ₂ w (fun x hx => hw x (Finset.mem_union_right _ hx)), Bool.xor_false]
      | seed1XorObs a q ha5 _ haq =>
        exact hZeroObs (insert a S₁) q ((Finset.card_insert_le a S₁).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha5
                          · exact hS₁h x hx) fun w hw => by
          rw [heq w, boolBin_true,
            hZ₁ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
            haq w, hw a (Finset.mem_insert_self a _), Bool.false_xor, Bool.false_xor]
    | seed1XorObs a₁ p ha₁5 ha₁b ha₁p =>
      cases hg with
      | const c₂ hc₂ =>
        exact hSeed1XorConst a₁ p c₂ ha₁5 fun w => by rw [heq w, boolBin_true, ha₁p w, hc₂ w]
      | obsBit q hq =>
        exact hZeroXor2 {a₁} p q (by simp) (by simpa using ha₁b.symm)
          (by simpa using ha₁5) fun w hw => by
            rw [heq w, boolBin_true, ha₁p w, hq w, hw a₁ (Finset.mem_singleton_self a₁), Bool.false_xor]
      | obsXor q r hqr =>
        exact hSeed1XorObsXor a₁ p q r ha₁5 fun w => by rw [heq w, boolBin_true, ha₁p w, hqr w]
      | obsAnd q r hqr =>
        exact hSeed1XorObsAnd a₁ p q r ha₁5 ha₁b fun w => by rw [heq w, boolBin_true, ha₁p w, hqr w]
      | seedZero S₂ hS₂c _ hS₂h hZ₂ =>
        exact hZeroObs (insert a₁ S₂) p ((Finset.card_insert_le a₁ S₂).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha₁5
                          · exact hS₂h x hx) fun w hw => by
          rw [heq w, boolBin_true,
            ha₁p w, hw a₁ (Finset.mem_insert_self a₁ _),
            hZ₂ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
            Bool.false_xor, Bool.xor_false]
      | seed1XorObs a₂ q ha₂5 ha₂b ha₂q =>
        exact hZeroXor2 {a₁, a₂} p q Finset.card_le_two (by simp [ha₁b.symm, ha₂b.symm])
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha₁5
                          · rw [Finset.mem_singleton.mp hx]; exact ha₂5) fun w hw => by
          rw [heq w, boolBin_true, ha₁p w, ha₂q w,
            hw a₁ (Finset.mem_insert_self a₁ _),
            hw a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)),
            Bool.false_xor, Bool.false_xor]

/-! ### Case 3: TwoSlack (`O_g = 56`, `O_o = 5`, `O_m = 3`, `G_m = 3`, `rs.prod ≤ 2 ^ 58`) -/

lemma twoSlack_impossible (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) : False := by
  have hprod := h.prod_le
  have hobsSet := h.obs_eq
  have hmixCard := h.mix_card
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsSet
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have ha : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hc : 5 ≤ c.val := hge5 c (by rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have hM56 : (outputsOf I.c .guess).card = 56 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0c : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    have hobs5 : (outputsOf I.c .obs).card = 5 := by
      rw [hobsSet]; exact card_lowBits (n := 5) (by decide)
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0c hobs5 hmixCard ⊢; omega
  have hJcard : (guessInIndices I.c).card = 56 := by
    rw [card_guessInIndices I.c hinj hGguess, hM56]
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo),
      I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 5 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, _, hm5, _, _, _, hm⟩ := hJw j hj
    exact I.hobs.obs_bin_seedBit_impossible hx hm5 true fun w => by rw [hval w, hm w]; rfl
  -- Gate 0: `w[a] = obs[i₀] ^^ digit α₀`, `α₀ ∉ J`
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  -- Gate 1: must introduce a second non-`J` index `α₁ ≠ α₀`, with either
  -- `digit α₁ = w[b] ^^ obs[i₁]` or `digit α₁ = w[a] ^^ w[b]`!
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  have hα₁_ex : ∃ α₁ : Fin (digitWidth I.rs), α₁ ∉ guessInIndices I.c ∧ α₁ ≠ α₀ ∧
      ((∃ i₁ : Fin 64, ∀ w, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD i₁.val)) ∨
        (∀ w, I.digit w α₁ = (w.getLsbD a.val ^^ w.getLsbD b.val))) := by
    cases hshape₁ with
    | gateGate =>
      exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa]).elim
    | gateObs i =>
      exact (I.hobs.obs_bin_seedBit_impossible hb ha isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]).elim
    | gateGuess j =>
      have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) := fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, _, _, hmb, _, hmw⟩ := hJw j hj
        exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hmw]).elim
      cases isXor₁
      · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
      · by_cases hj0 : j = α₀
        · subst hj0
          exact (affine1_ne_highBit I.hobs i₀ b false hb fun w => by
            have hw := hv w; rw [boolBin_true, h0 w] at hw
            rw [hw, Bool.xor_false]
            exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _).elim
        · exact ⟨j, hj, hj0, Or.inr fun w => by
            have hw := hv w; rw [boolBin_true] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _⟩
    | obsGuess i j =>
      cases isXor₁
      · exact (I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
      · obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
          simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
        by_cases hj0 : j = α₀
        · subst hj0
          have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
          exact (I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
            hxor _ _ _ _ ((h0 w).symm.trans (h1 w))).elim
        · exact ⟨j, hj, hj0, Or.inl ⟨i, h1⟩⟩
  obtain ⟨α₁, hα₁, hα₁₀, hα₁_spec⟩ := hα₁_ex
  -- Helper: classify wires `< r₂` when all non-`J` indices are in `{α₀, α₁}`
  have hLin_of_known : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
      (∀ k, u = .gate k → k < r₂) →
      (∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁) →
      LinTerm I.obs c (fun w => I.tr w u) := fun u hult hjok => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact .obsBit p fun w => I.tr_obs w p
    · rcases hjok j rfl with hj | rfl | rfl
      · obtain ⟨m, _, hm5, _, _, hmc, hm⟩ := hJw j hj
        exact .seedZero {m} (by simp) (by simpa using hmc.symm) (by simpa using hm5) fun w hw => by
          rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
      · exact .seed1XorObs a i₀ ha hac fun w => by rw [I.tr_guess, h0 w]
      · rcases hα₁_spec with ⟨i₁, h1⟩ | h1
        · exact .seed1XorObs b i₁ hb hbc fun w => by rw [I.tr_guess, h1 w]
        · exact .seedZero {a, b} Finset.card_le_two (by simp [hac.symm, hbc.symm])
            (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                            · exact ha
                            · rw [Finset.mem_singleton.mp hx]; exact hb) fun w hw => by
            rw [I.tr_guess, h1 w, hw a (Finset.mem_insert_self a _),
              hw b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Bool.xor_false]
    · have hqlt : q.val < 2 := hult q rfl
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
      · have hqeq : q = r₀ := Fin.ext hq0
        exact .seedZero {a} (by simp) (by simpa using hac.symm) (by simpa using ha) fun w hw => by
          rw [hqeq, I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
      · have hqeq : q = r₁ := Fin.ext hq1
        exact .seedZero {b} (by simp) (by simpa using hbc.symm) (by simpa using hb) fun w hw => by
          rw [hqeq, I.tr_gate_of_output hob w, hw b (Finset.mem_singleton_self b)]
  -- Gate 2 (`I.c.outputs c = .gate r₂`)
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hval2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  -- Two bits of slack: `rs.prod ≤ 2 ^ 58 = 4 * 2 ^ 56`, so triple forcing applies.
  have hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard]; rw [hM56] at hprod; exact hprod.trans (by norm_num)
  -- A pinned guess output is a high bit other than the mix outputs `a, b, c`.
  have hpin : ∀ S ⊆ outputsOf I.c .guess, ∀ p ∈ S, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    intro S hS p hp
    have hpS := mem_outputsOf.mp (hS hp)
    refine ⟨hge5 p (by rw [hpS]), ?_, ?_, ?_⟩ <;> rintro rfl
    · rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at hpS; simp at hpS
    · rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at hpS; simp at hpS
    · rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at hpS; simp at hpS
  -- `digit α₀ = w[a] ^^ obs[i₀]` is `1` at a seed setting `a` and the pins with `obs[i₀] = 0`,
  -- so no small pin set forces it to `0`.
  have hα₀_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 2 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false := by
    intro S hS hSc H
    obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
      ((Finset.card_insert_le a S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨ha, fun p hp => (hpin S hS p hp).1⟩)
    have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
    rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
    exact Bool.noConfusion hd
  -- The same for `α₁`: `w[b] ^^ obs[i₁]` is `1` like `α₀`, and `w[a] ^^ w[b]` is `1` at the seed
  -- whose set bits are `a` and the pins.
  have hα₁_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 2 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₁ = false := by
    intro S hS hSc H
    rcases hα₁_spec with ⟨i₁, h1⟩ | h1
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert b S) i₁
        ((Finset.card_insert_le b S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hb, fun p hp => (hpin S hS p hp).1⟩)
      have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [h1 w, hw b (Finset.mem_insert_self b S), hi] at hd
      exact Bool.noConfusion hd
    · have hd := H (pinSeed (insert a S)) fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp)
      rw [h1, pinSeed_mem (Finset.mem_insert_self a S), pinSeed_not_mem (by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hab, fun hbS => (hpin S hS b hbS).2.2.1 rfl⟩)] at hd
      exact Bool.noConfusion hd
  -- Any digit outside `J ∪ {α₀, α₁}` is forced to `0` by pinning a few guess outputs: triple
  -- forcing pins at most two of them and forces one of `α₀, α₁, γ`, and the first two are free.
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α₀ → γ ≠ α₁ → ∃ S ⊆ outputsOf I.c .guess,
      S.card ≤ 2 ∧ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγ₀ hγ₁
    obtain ⟨S, hS, hSc, e, he, hF⟩ :=
      I.three_forcing hle hα₀ hα₁ hγ hα₁₀.symm (Ne.symm hγ₀) (Ne.symm hγ₁)
    rcases he with rfl | rfl | rfl
    · exact (hα₀_free S hS hSc hF).elim
    · exact (hα₁_free S hS hSc hF).elim
    · exact ⟨S, hS, hSc, hF⟩
  -- Gate 2 cannot read a fresh digit `α₂ ∉ J ∪ {α₀, α₁}`. Pin `S` so that `digit α₂ = 0`. An AND
  -- then vanishes although `w[c] = 1` can be set. An XOR makes the other input `u` copy `w[c]` on
  -- every seed pinning `S`, and each possible `u` differs from `w[c]` on one such seed.
  have hkill_fresh : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size) (α₂ : Fin (digitWidth I.rs)),
      (∀ k, u = .gate k → k < r₂) → α₂ ∉ guessInIndices I.c → α₂ ≠ α₀ → α₂ ≠ α₁ →
      (∀ w, w.getLsbD c.val = boolBin G₂.isXor (I.tr w u) (I.digit w α₂)) → False := by
    intro u α₂ hult hα₂ hα₂₀ hα₂₁ heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce α₂ hα₂ hα₂₀ hα₂₁
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => (hpin S hS p hp).1
    have hcS : c ∉ S := fun hcS => (hpin S hS c hcS).2.2.2 rfl
    have hpins : ∀ T : Finset (Fin 64), ∀ p ∈ S, (pinSeed (T ∪ S)).getLsbD p.val = true :=
      fun T p hp => pinSeed_mem (Finset.mem_union_right T hp)
    let wc : u64 := pinSeed ({c} ∪ S)
    have hwc_c : wc.getLsbD c.val = true := pinSeed_mem (by simp)
    have hwc_off : ∀ x : Fin 64, x ≠ c → x ∉ S → wc.getLsbD x.val = false := fun x hxc hxS =>
      pinSeed_not_mem (by simp [hxc, hxS])
    have hcopy := forcedDigit_copy G₂.isXor hF heq
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨w, hw, hp⟩ := I.hobs.highBits_one_obs_false (insert c S) p
        ((Finset.card_insert_le c S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, hSh⟩)
      have h' := hcopy w fun x hx => hw x (Finset.mem_insert_of_mem hx)
      rw [I.tr_obs, hw c (Finset.mem_insert_self c S), hp] at h'
      exact Bool.noConfusion h'
    · simp only [I.tr_guess] at hcopy
      by_cases hj : j ∈ guessInIndices I.c
      · -- `digit j = w[m]`: set `m` and the pins but not `c`.
        obtain ⟨m, _, _, _, _, hmc, hm⟩ := hJw j hj
        have h' := hcopy (pinSeed ({m} ∪ S)) (hpins {m})
        rw [hm, pinSeed_mem (p := m) (by simp), pinSeed_not_mem (p := c) (by simp [hmc.symm, hcS])] at h'
        exact Bool.noConfusion h'
      by_cases hj0 : j = α₀
      · -- `digit α₀ = w[a] ^^ obs[i₀]`: set `a`, `c` and the pins with `obs[i₀] = 1`.
        subst hj0
        obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert a S)) i₀
          (by have := Finset.card_insert_le c (insert a S); have := Finset.card_insert_le a S
              omega)
          ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, (Finset.forall_mem_insert _ _ _).mpr ⟨ha, hSh⟩⟩)
        have h' := hcopy w fun x hx => hw x (by simp [hx])
        rw [h0 w, hw c (by simp), hw a (by simp), hi] at h'
        exact Bool.noConfusion h'
      by_cases hj1 : j = α₁
      · subst hj1
        rcases hα₁_spec with ⟨i₁, h1⟩ | h1
        · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert b S)) i₁
            (by have := Finset.card_insert_le c (insert b S); have := Finset.card_insert_le b S
                omega)
            ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, (Finset.forall_mem_insert _ _ _).mpr ⟨hb, hSh⟩⟩)
          have h' := hcopy w fun x hx => hw x (by simp [hx])
          rw [h1 w, hw c (by simp), hw b (by simp), hi] at h'
          exact Bool.noConfusion h'
        · have h' := hcopy wc (hpins {c})
          rw [h1, hwc_c, hwc_off a hac fun h => (hpin S hS a h).2.1 rfl,
            hwc_off b hbc fun h => (hpin S hS b h).2.2.1 rfl] at h'
          exact Bool.noConfusion h'
      · -- Another fresh digit is forced to `0` by its own pins `S'`.
        obtain ⟨S', -, -, hF'⟩ := hforce j hj hj0 hj1
        have h' := hcopy (pinSeed ({c} ∪ (S ∪ S'))) fun x hx => pinSeed_mem (by simp [hx])
        rw [hF' _ fun x hx => pinSeed_mem (by simp [hx]), pinSeed_mem (by simp)] at h'
        exact Bool.noConfusion h'
    · -- An earlier gate copies `w[a]` or `w[b]`, which is `0` at `wc`.
      have h' := hcopy wc (hpins {c})
      have hqlt : q.val < 2 := hult q rfl
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
      · rw [show q = r₀ from Fin.ext hq0, I.tr_gate_of_output hoa, hwc_c,
          hwc_off a hac fun h => (hpin S hS a h).2.1 rfl] at h'
        exact Bool.noConfusion h'
      · rw [show q = r₁ from Fin.ext hq1, I.tr_gate_of_output hob, hwc_c,
          hwc_off b hbc fun h => (hpin S hS b h).2.2.1 rfl] at h'
        exact Bool.noConfusion h'
  by_cases hL : ∀ j : Fin (digitWidth I.rs), G₂.lhs = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
  · by_cases hR : ∀ j : Fin (digitWidth I.rs), G₂.rhs = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
    · exact linTerm_bin_ne_highBit I.hobs hc G₂.isXor
        (hLin_of_known G₂.lhs G₂.lhs_lt hL)
        (hLin_of_known G₂.rhs G₂.rhs_lt hR) hval2
    · push Not at hR
      obtain ⟨α₂, hRα₂, hα₂, hα₂₀, hα₂₁⟩ := hR
      exact hkill_fresh G₂.lhs α₂ G₂.lhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
        simpa [hRα₂, I.tr_guess] using hval2 w
  · push Not at hL
    obtain ⟨α₂, hLα₂, hα₂, hα₂₀, hα₂₁⟩ := hL
    exact hkill_fresh G₂.rhs α₂ G₂.rhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
      simpa [hLα₂, I.tr_guess, boolBin_comm] using hval2 w

/-! ### Case 2b: OneSlack (`O_g = 57`, `O_o + O_m = 7`, `rs.prod ≤ 2 ^ 58`) -/

/-- Kill `w[b] = boolBin isXor (f w) (w[a₁] ^^ w[a₂] ^^ obs[p])` when `f` is `obs[q]`,
a `seedZero` of size ≤ 2, or `w[a₃] ^^ obs[p]` (same `p`). -/
lemma linTerm_bin_seed2XorObs_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b a₁ a₂ p : Fin 64} (hb5 : 5 ≤ b.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁b : a₁ ≠ b) (ha₂b : a₂ ≠ b) (isXor : Bool) {f : u64 → Bool}
    (hf : (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)))
    (heq : ∀ w : u64, w.getLsbD b.val =
      boolBin isXor (f w) (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) :
    False := by
  cases isXor
  · obtain ⟨w, hall, hp0⟩ := hobs.highBits_one_obs_false {b, a₁, a₂} p
      (Finset.card_le_three.trans (by norm_num)) (by simp [hb5, ha₁5, ha₂5])
    have hw := heq w
    rw [boolBin_false, hall b (by simp), hall a₁ (by simp), hall a₂ (by simp), hp0, Bool.xor_self,
      Bool.false_xor, Bool.and_false] at hw
    exact Bool.noConfusion hw
  · rcases hf with ⟨q, hq⟩ | ⟨S, hSc, hbS, hSh, hZ⟩ | ⟨a₃, ha₃b, ha₃⟩ | hself
    · by_cases hqp : q = p
      · subst hqp
        have hw := heq (BitVec.twoPow 64 b.val)
        simp only [boolBin_true, hq, twoPow_getLsbD,
          decide_eq_false ha₁b, decide_eq_false ha₂b, Bool.false_xor, Bool.xor_self] at hw
        exact Bool.noConfusion hw
      · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor {b, a₁, a₂} q p
          (by have := Finset.card_insert_le b {a₁, a₂}; have := Finset.card_le_two (a := a₁) (b := a₂); omega)
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hb5
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ha₁5
            · rw [Finset.mem_singleton.mp hx]; exact ha₂5) hqp
        have hw := heq w
        rw [boolBin_true, hq w, hlow b (Finset.mem_insert_self b _),
          hlow a₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)),
          hlow a₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))),
          Bool.false_xor, Bool.false_xor] at hw
        exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
    · let T := insert b (insert a₁ (insert a₂ S))
      have hTc : T.card ≤ 5 := by
        show (insert b (insert a₁ (insert a₂ S))).card ≤ 5
        have h1 := Finset.card_insert_le b (insert a₁ (insert a₂ S))
        have h2 := Finset.card_insert_le a₁ (insert a₂ S)
        have h3 := Finset.card_insert_le a₂ S
        omega
      have hTh : ∀ x ∈ T, 5 ≤ x.val := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb5
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha₁5
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha₂5
        · exact hSh x hx
      obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true T p hTc hTh
      have hw := heq w
      rw [boolBin_true,
        hZ w (fun x hx => hlow x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))),
        hlow b (Finset.mem_insert_self b _),
        hlow a₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)),
        hlow a₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))),
        hp1, Bool.false_xor, Bool.false_xor, Bool.false_xor] at hw
      exact Bool.noConfusion hw
    · have hw := heq (BitVec.twoPow 64 b.val)
      simp only [boolBin_true, ha₃, twoPow_getLsbD,
        decide_eq_false ha₁b, decide_eq_false ha₂b, decide_eq_false ha₃b, Bool.false_xor,
        Bool.xor_self] at hw
      exact Bool.noConfusion hw
    · exact not_const_highBit b false fun w => by
        simpa [boolBin_true, hself w, Bool.xor_self] using heq w

/-- An input of a late gate: an observation bit, a seed bit away from the output `c` and from the
guess outputs, or a guess digit. -/
def LateInput (I : InvCircuit) (c : Fin 64) (f : u64 → Bool) : Prop :=
  (∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨
  (∃ y : Fin 64, 5 ≤ y.val ∧ y ≠ c ∧ y ∉ outputsOf I.c .guess ∧ ∀ w, f w = w.getLsbD y.val) ∨
  (∃ j, ∀ w, f w = I.digit w j)

/-- With one bit of slack and all guess outputs high, a late gate `w[c] = f ∘ g` is impossible
when exactly one free digit `α`, with `digit α = w[x] ⊕ obs[i]`, is known.
* If neither input is another free digit, both inputs are `LinTerm`s.
* Otherwise one input is a further free digit `γ`. Pair forcing pins one guess output and forces
  `α` or `γ` to `0`. Setting `x` and the pin with `obs[i] = 0` makes `α = 1`. If `γ` is forced,
  the gate is an XOR and the other input copies `w[c]` on every pinned seed
  (`forcedDigit_copy`). Each kind of input differs from `w[c]` on one such seed; another free
  digit is forced to `0` by its own pin. -/
lemma lateGate_one_free_digit_impossible (I : EvenParityInv)
    (hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card)
    (hGhigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val)
    {c x i : Fin 64} (hc5 : 5 ≤ c.val) (hcG : c ∉ outputsOf I.c .guess) (hx5 : 5 ≤ x.val)
    (hxc : x ≠ c) {α : Fin (digitWidth I.rs)} (hα : α ∉ guessInIndices I.c)
    (hαv : ∀ w, I.digit w α = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val))
    (isX : Bool) {f g : u64 → Bool} (hf : LateInput I.toInvCircuit c f)
    (hg : LateInput I.toInvCircuit c g)
    (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (g w)) : False := by
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ c ∧
      m ∈ outputsOf I.c .guess ∧ ∀ w, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hGhigh m hmS, fun h => hcG (h ▸ hmS), hmS, I.digit_of_output hmo⟩
  have hLin : ∀ {f : u64 → Bool}, LateInput I.toInvCircuit c f →
      (¬ ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ) → LinTerm I.obs c f := by
    intro f hf hnf
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, -, hy⟩ | ⟨j, hj⟩
    · exact .obsBit p hp
    · exact .seedZero {y} (by simp) (by simpa using hyc.symm) (by simpa using hy5) fun w hw => by
        rw [hy w, hw y (Finset.mem_singleton_self y)]
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact .seedZero {m} (by simp) (by simpa using hmc.symm) (by simpa using hm5) fun w hw => by
          rw [hj w, hm w, hw m (Finset.mem_singleton_self m)]
      · by_cases hjα : j = α
        · subst hjα
          exact .seed1XorObs x i hx5 hxc fun w => by rw [hj w, hαv w]
        · exact (hnf ⟨j, hjJ, hjα, hj⟩).elim
  -- Pair forcing with `α` always forces the other free digit.
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα hγ (Ne.symm hγα)
    rcases he with rfl | rfl
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert x S) i
        ((Finset.card_insert_le x S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hx5, fun p hp => hGhigh p (hS hp)⟩)
      have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [hαv w, hw x (Finset.mem_insert_self x S), hi] at hd
      exact Bool.noConfusion hd
    · exact ⟨S, hS, hSc, hF⟩
  have hfresh : ∀ {f : u64 → Bool} (γ : Fin (digitWidth I.rs)), LateInput I.toInvCircuit c f →
      γ ∉ guessInIndices I.c → γ ≠ α →
      (∀ w, w.getLsbD c.val = boolBin isX (f w) (I.digit w γ)) → False := by
    intro f γ hf hγ hγα heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce γ hγ hγα
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => hGhigh p (hS hp)
    have hcS : c ∉ S := fun h => hcG (hS h)
    have hcopy := forcedDigit_copy isX hF heq
    rcases hf with ⟨p, hp⟩ | ⟨y, -, hyc, hyG, hy⟩ | ⟨j, hj⟩
    · obtain ⟨w, hw, hp0⟩ := I.hobs.highBits_one_obs_false (insert c S) p
        ((Finset.card_insert_le c S).trans (by omega)) ((Finset.forall_mem_insert _ _ _).mpr ⟨hc5, hSh⟩)
      have h' := hcopy w fun q hq => hw q (Finset.mem_insert_of_mem hq)
      rw [hp w, hw c (Finset.mem_insert_self c S), hp0] at h'
      exact Bool.noConfusion h'
    · have h' := hcopy (pinSeed (insert c S)) fun q hq => pinSeed_mem (Finset.mem_insert_of_mem hq)
      rw [hy, pinSeed_mem (p := c) (Finset.mem_insert_self c S), pinSeed_not_mem (p := y) (by
        rw [Finset.mem_insert, not_or]; exact ⟨hyc, fun h => hyG (hS h)⟩)] at h'
      exact Bool.noConfusion h'
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, -, hmc, -, hm⟩ := hJw j hjJ
        have h' := hcopy (pinSeed (insert m S)) fun q hq => pinSeed_mem (Finset.mem_insert_of_mem hq)
        rw [hj, hm, pinSeed_mem (p := m) (Finset.mem_insert_self m S), pinSeed_not_mem (p := c) (by
          rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hmc, hcS⟩)] at h'
        exact Bool.noConfusion h'
      by_cases hjα : j = α
      · subst hjα
        obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert x S)) i
          (by have := Finset.card_insert_le c (insert x S); have := Finset.card_insert_le x S
              omega)
          ((Finset.forall_mem_insert _ _ _).mpr
            ⟨hc5, (Finset.forall_mem_insert _ _ _).mpr ⟨hx5, hSh⟩⟩)
        have h' := hcopy w fun q hq => hw q (by simp [hq])
        rw [hj w, hαv w, hw c (by simp), hw x (by simp), hi] at h'
        exact Bool.noConfusion h'
      · obtain ⟨S', -, -, hF'⟩ := hforce j hjJ hjα
        have h' := hcopy (pinSeed (insert c (S ∪ S'))) fun q hq => pinSeed_mem (by simp [hq])
        rw [hj, hF' _ fun q hq => pinSeed_mem (by simp [hq]), pinSeed_mem (p := c) (by simp)] at h'
        exact Bool.noConfusion h'
  by_cases hfn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hfγ⟩ := hfn
    exact hfresh γ hg hγ hγα fun w => by rw [heq w, hfγ w, boolBin_comm]
  by_cases hgn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, g w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hgγ⟩ := hgn
    exact hfresh γ hf hγ hγα fun w => by rw [heq w, hgγ w]
  exact linTerm_bin_ne_highBit I.hobs hc5 isX (hLin hf hfn) (hLin hg hgn) heq

/-- `OneSlack` subcase `O_o = 4` (`O_m = 3, G_m = 3, G_c = G_o = G_g = 0`). -/
lemma oneSlack_obs4_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) : False := by
  have hprod := h.prod_le
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hmixCard : (outputsOf I.c .mix).card = 3 := by omega
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hJcard : (guessInIndices I.c).card = 57 := by
    rw [card_guessInIndices I.c hinj hGguess, hM57]
  have hnotBothLow : ∀ x y : Fin 64, x ≠ y →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → 5 ≤ x.val ∨ 5 ≤ y.val :=
    fun x y hxy hxO hyO => by
      by_contra hcon; push Not at hcon
      have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.1
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.2
        · exact hobsSub5 hk
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
        Finset.card_insert_of_notMem hyO, h5card] at hcard
      omega
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have haO : a ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this; simp at this
  have hbO : b ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this; simp at this
  have hcO : c ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at this; simp at this
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard]; rw [hM57] at hprod; exact hprod.trans (by norm_num)
  have haG : a ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this
    simp at this
  have hbG : b ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this
    simp at this
  have hcG : c ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at this
    simp at this
  -- Gate 0: `w[a] = boolBin isXor₀ obs[i₀] (digit α₀)`
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hg2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  by_cases ha5 : 5 ≤ a.val
  · have h_isXor₀ : isXor₀ = true := by
      cases isXor₀
      · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
      · rfl
    subst h_isXor₀
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hma, _, _, hm⟩ := hJw α₀ hmem
      exact obs_ne_xor_seedBits I.hobs i₀ a m hma.symm fun w => by
        have hw := hg0 w; rw [boolBin_true, hm w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    by_cases hb5 : 5 ≤ b.val
    · -- Gate 1 cannot read a free digit `j ≠ α₀`: pair forcing pins one guess output and forces
      -- `α₀` or `j` to `0`, and `α₀ = w[a] ⊕ obs[i₀]` stays free under one pin.
      have hforce : ∀ j ∉ guessInIndices I.c, j ≠ α₀ → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
          ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
        intro j hj hjα
        obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα₀ hj (Ne.symm hjα)
        rcases he with rfl | rfl
        · obtain ⟨w, hw, h1⟩ := I.hobs.exists_pins_xor_obs hSc ha5 (fun h => haG (hS h)) i₀
          rw [← h0 w, hF w hw] at h1
          exact Bool.noConfusion h1
        · exact ⟨S, hS, hSc, hF⟩
      cases hshape₁ with
      | gateGate =>
        exact highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa]
      | gateObs i =>
        exact I.hobs.obs_bin_seedBit_impossible hb5 ha5 isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
      | gateGuess j =>
        have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
          fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]
        cases isXor₁
        · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
        by_cases hj0 : j = α₀
        · subst hj0
          exact affine1_ne_highBit I.hobs i₀ b false hb5 fun w => by
            have hw := hv w; rw [boolBin_true, h0 w] at hw
            rw [hw, Bool.xor_false]; exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _
        -- `digit j = w[a] ⊕ w[b]` is `1` at the seed whose set bits are `a` and the pin.
        obtain ⟨S, hS, -, hF⟩ := hforce j hj hj0
        have hw := hv (pinSeed (insert a S))
        rw [boolBin_true, pinSeed_mem (p := a) (Finset.mem_insert_self a S),
          hF _ fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp),
          pinSeed_not_mem (p := b) (by
            rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, fun h => hbG (hS h)⟩)] at hw
        exact Bool.noConfusion hw
      | obsGuess i j =>
        cases isXor₁
        · exact I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
            simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm
        have hj_eq : ∀ w, I.digit w j = (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val) := fun w => by
          have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess] at hw
          rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact obs_ne_xor_seedBits I.hobs i b m hmb.symm fun w => by
            rw [← hm w, hj_eq w]; exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _
        by_cases hj0 : j = α₀
        · subst hj0
          exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha5 hb5 hab fun w => by
            have hw := (h0 w).symm.trans (hj_eq w)
            exact (by decide : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → (y ^^ t) = (x ^^ z)) _ _ _ _ hw
        -- `digit j = w[b] ⊕ obs[i]` stays free under one pin.
        obtain ⟨S, hS, hSc, hF⟩ := hforce j hj hj0
        obtain ⟨w, hw, h1⟩ := I.hobs.exists_pins_xor_obs hSc hb5 (fun h => hbG (hS h)) i
        rw [← hj_eq w, hF w hw] at h1
        exact Bool.noConfusion h1
    · -- `b < 5`, so `5 ≤ c.val` and every guess output is high.
      have hc5 : 5 ≤ c.val := (hnotBothLow b c hbc hbO hcO).resolve_left hb5
      have hGhigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hmS => by
        have hmO : m ∉ outputsOf I.c .obs := fun h' => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this
        exact (hnotBothLow b m (fun h => hbG (h ▸ hmS)) hbO hmO).resolve_left hb5
      have hin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
          LateInput I.toInvCircuit c (fun w => I.tr w u) := fun u hult => by
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
        · exact Or.inr (Or.inr ⟨j, fun w => I.tr_guess w j⟩)
        · have hqlt : q.val < 2 := hult q rfl
          rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
          · rw [show q = r₀ from Fin.ext hq0]
            exact Or.inr (Or.inl ⟨a, ha5, hac, haG, fun w => I.tr_gate_of_output hoa w⟩)
          · rw [show q = r₁ from Fin.ext hq1]
            exact Or.inl ⟨b, fun w =>
              (I.tr_gate_of_output hob w).trans (I.hobs.low_lt5 w b.val (by omega)).symm⟩
      exact lateGate_one_free_digit_impossible I hle hGhigh hc5 hcG ha5 hac hα₀ h0 G₂.isXor
        (hin G₂.lhs G₂.lhs_lt) (hin G₂.rhs G₂.rhs_lt) hg2
  · -- `a < 5`: then `5 ≤ b.val`, `5 ≤ c.val`, and ALL `m ∈ outputsOf .guess` have `5 ≤ m.val`!
    have hb5 : 5 ≤ b.val := (hnotBothLow a b hab haO hbO).resolve_left ha5
    have hc5 : 5 ≤ c.val := (hnotBothLow a c hac haO hcO).resolve_left ha5
    have hAllGHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm => by
      have hmO : m ∉ outputsOf I.c .obs := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this
      have hma : m ≠ a := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀))
        simp at this
      exact (hnotBothLow a m hma.symm haO hmO).resolve_left ha5
    -- Analyze `r₁` (`w[b]`)!
    have hα₁_ex : ∃ (α₁ : Fin (digitWidth I.rs)) (p₁ : Fin 64), α₁ ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD p₁.val) := by
      cases hshape₁ with
      | gateGate =>
        exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa]).elim
      | gateObs i =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => w.getLsbD a.val) fun w => by
            simpa [boolBin_false, I.tr_gate_of_output hoa, I.tr_obs, Bool.and_comm] using (hg1 w).symm).elim
        · exact (affine2_ne_highBit I.hobs a i b false hb5 fun w => by
            rw [hg1 w, boolBin_true, I.tr_gate_of_output hoa, I.tr_obs,
              I.hobs.low_lt5 w a.val (by omega), Bool.xor_false]).elim
      | gateGuess j =>
        have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
          fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]).elim
        cases isXor₁
        · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
        · exact ⟨j, a, hj, fun w => by
            have hw := hv w; rw [boolBin_true, ← I.hobs.low_lt5 w a.val (by omega)] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
      | obsGuess i j =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
            simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
        · by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
            exact (obs_ne_xor_seedBits I.hobs i b m hmb.symm fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _).elim
          · exact ⟨j, i, hj, fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
    obtain ⟨α₁, p₁, hα₁, h1⟩ := hα₁_ex
    have hin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
        LateInput I.toInvCircuit c (fun w => I.tr w u) := fun u hult => by
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
      · exact Or.inr (Or.inr ⟨j, fun w => I.tr_guess w j⟩)
      · have hqlt : q.val < 2 := hult q rfl
        rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
        · rw [show q = r₀ from Fin.ext hq0]
          exact Or.inl ⟨a, fun w =>
            (I.tr_gate_of_output hoa w).trans (I.hobs.low_lt5 w a.val (by omega)).symm⟩
        · rw [show q = r₁ from Fin.ext hq1]
          exact Or.inr (Or.inl ⟨b, hb5, hbc, hbG, fun w => I.tr_gate_of_output hob w⟩)
    exact lateGate_one_free_digit_impossible I hle hAllGHigh hc5 hcG hb5 hbc hα₁ h1 G₂.isXor
      (hin G₂.lhs G₂.lhs_lt) (hin G₂.rhs G₂.rhs_lt) hg2

/-- `OneSlack` subcase `G_g = 1` (`G_m = 2, O_m = 2, O_o = 5, G_c = G_o = 0`). -/
lemma oneSlack_guessGate_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hGg1 : (gatesOf I.c .guess).card = 1) : False := by
  have hprod := h.prod_le
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hGc0 : (gatesOf I.c .const).card = 0 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsEq5
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g := fun q hq =>
    Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g
  have hneMix : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hneMix
  have hmin := (gatesOf I.c .mix).isLeast_min' hneMix
  -- Both `.mix` gates are outputs (since `O_m = G_m = 2`)!
  have hmix_onto : ∀ r ∈ gatesOf I.c .mix, ∃ x, I.c.outputs x = .gate r := fun r hr =>
    exists_output_of_mix_gate I.c hinj (by omega) hr
  obtain ⟨a, hoa⟩ := hmix_onto r₀ hmin.1
  have ha5 : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp hmin.1])
  obtain ⟨r₁, hr₁M, hne01⟩ := Finset.exists_mem_ne (by omega : 1 < (gatesOf I.c .mix).card) r₀
  obtain ⟨b, hob⟩ := hmix_onto r₁ hr₁M
  have hb5 : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp hr₁M])
  have hab : a ≠ b := fun h' => hne01 (Wire.gate.inj (hoa.symm.trans (h' ▸ hob))).symm
  have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
      (by rw [Finset.card_pair hne01.symm, hGm2])).symm
  -- Gate `r_g`: two direct guess-input children `j₁, j₂` (since `G_c = G_o = 0, G_g = 1`)
  obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
  have ⟨hglO, hgrO⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
  have hgChild : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r_g) → (wireClass I.c u).hasObs = false →
      ∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) := fun u hult huO => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at huO; cases huO
    · exact ⟨j, rfl⟩
    · cases hkg : (wireClass I.c (.gate k)).hasGuess
      · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr (WireClass.ext huO hkg))
          (Finset.notMem_empty k)
      · exact absurd (hr_g_uniq k (mem_gatesOf.mpr (WireClass.ext huO hkg)) ▸ hult k rfl) (lt_irrefl _)
  obtain ⟨j₁, hj₁⟩ := hgChild Gg.lhs Gg.lhs_lt hglO
  obtain ⟨j₂, hj₂⟩ := hgChild Gg.rhs Gg.rhs_lt hgrO
  have hrg_val : ∀ w : u64, I.tr w (.gate r_g) =
      boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) := fun w => by
    rw [InvCircuit.tr, Gg.trace_eq, hj₁, hj₂, ← InvCircuit.tr, ← InvCircuit.tr,
      I.tr_guess, I.tr_guess]
  -- Gate `r₀`: `uObs₀` must be a direct obs input `i₀`, `uGuess₀` is either `.input α₀` or `.gate r_g`
  obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
    earliestMixGate_inputs I.c hmin
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 64, uObs₀ = .input (Fin.castAdd _ i₀) := by
    rcases wire_cases uObs₀ with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨p, rfl⟩
    · rw [wireClass_natAdd] at huObs₀; simp at huObs₀
    · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr huObs₀) (Finset.notMem_empty k)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, hi₀, ← InvCircuit.tr, I.tr_obs]
  have h_isXor₀ : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.tr w uGuess₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_isXor₀
  have huG0_eq : ∀ w : u64, I.tr w uGuess₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
    fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  -- Gate `r₁` (`I.c.outputs b = .gate r₁`)
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hg1 : ∀ w : u64, w.getLsbD b.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (G₁.trace_eq (I.env w))
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hAll_J := I.exists_guess_allTrue
  -- Helper: classify wires `< r₁`
  have hwire1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) →
      (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
      (∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j)) ∨
      u = .gate r₀ ∨ u = .gate r_g := fun u hult => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · cases hqc : wireClass I.c (.gate q) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · exact Or.inr (Or.inr (Or.inr (congrArg Wire.gate (hr_g_uniq q (mem_gatesOf.mpr hqc)))))
        · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) := hGmix_pair ▸ mem_gatesOf.mpr hqc
          rcases Finset.mem_insert.mp hqM with rfl | hq1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
  -- Case split on whether `r_g` is an output of `I.c`
  by_cases hrg_out : ∃ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g = .gate r_g
  · -- Subcase 1a: `r_g` IS an output `m_g` (`J.card = 56`, `5 ≤ m_g.val`)
    obtain ⟨m_g, hm_gS, hmg⟩ := hrg_out
    have hmg5 : 5 ≤ m_g.val := hge5 m_g (by rw [mem_outputsOf.mp hm_gS])
    have hmga : m_g ≠ a := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp hmin.1); simp at this
    have hmgb : m_g ≠ b := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hob ▸ mem_gatesOf.mp hr₁M); simp at this
    have hmg_eq : ∀ w : u64, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) :=
      fun w => (I.tr_gate_of_output hmg w).symm.trans (hrg_val w)
    -- A copied digit's output is an input wire, while `m_g` is the output of the gate `r_g`.
    have hJmg : ∀ j ∈ guessInIndices I.c, ∀ m : Fin 64, (∀ w, I.digit w j = w.getLsbD m.val) →
        m ≠ m_g := fun j hj m hm h' => by
      have := I.output_of_digit_eq hj hm
      rw [h', hmg] at this; cases this
    -- Every guess output except `m_g` copies a guess digit, so `J.card = 56`.
    have hJcard : (guessInIndices I.c).card = 56 := by
      have hfilt : ((outputsOf I.c .guess).filter fun k => ∀ q, I.c.outputs k ≠ .gate q) =
          (outputsOf I.c .guess).erase m_g := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hk, hkg⟩; exact ⟨fun h' => hkg r_g (h' ▸ hmg), hk⟩
        · rintro ⟨hkm, hk⟩
          refine ⟨hk, fun q hq => hkm (hinj ?_)⟩
          rw [hq, hr_g_uniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)), hmg]
      rw [card_guessInIndices_eq I.c hinj, hfilt, Finset.card_erase_of_mem hm_gS, hM57]
    -- `uGuess₀` cannot be `.gate r_g` (else `w[a] = obs[i₀] ^^ w[m_g]`), so `uGuess₀ = .input α₀`!
    obtain ⟨α₀, hα₀in⟩ : ∃ α₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 α₀) := by
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀⟩ | ⟨q, hq⟩
      · exfalso; have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · exact ⟨α₀, hα₀⟩
      · exfalso
        have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        exact I.hobs.obs_bin_seedBit_impossible ha5 hmg5 true fun w => by
          have hw := hg0 w; rw [hq, hqeq, I.tr_gate_of_output hmg w] at hw; exact hw
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        have hw := h0 w; rw [hm w] at hw
        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
    have hforbid : 58 < digitWidth I.rs → ∀ {α β : Fin (digitWidth I.rs)},
        α ∉ guessInIndices I.c → β ∉ guessInIndices I.c → α ≠ β →
        ∀ w : u64, (∀ j ∈ guessInIndices I.c, I.digit w j = true) →
          ¬ (I.digit w α = true ∧ I.digit w β = true) := fun hWgt {_ _} hα hβ hαβ w hw =>
      digitBits_forbid_pair_of_allTrue I.rs 56 (guessInIndices I.c)
        (by rw [hM57] at hprod; exact hprod) hJcard hWgt hα hβ hαβ (I.guess w) hw
    -- Analyze `r_g`: at least one of `j₁, j₂` is `∉ J`!
    have hnotBothJ : j₁ ∉ guessInIndices I.c ∨ j₂ ∉ guessInIndices I.c := by
      by_contra hcon; push Not at hcon
      obtain ⟨m₁, _, _, _, _, hm₁⟩ := hJw j₁ hcon.1
      obtain ⟨m₂, _, _, _, _, hm₂⟩ := hJw j₂ hcon.2
      exact highBit_ne_boolBin_bits (hJmg _ hcon.1 m₁ hm₁) (hJmg _ hcon.2 m₂ hm₂) Gg.isXor fun w => by
        rw [hmg_eq w, hm₁ w, hm₂ w]
    -- Helper: kill `w[m_g] = boolBin Gg.isXor (digit u) (digit v)` when `u ∉ J`!
    have hkill_rg : ∀ (u v : Fin (digitWidth I.rs)), u ∉ guessInIndices I.c → (u = α₀ ∨ v ≠ α₀) →
        (∀ w, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w u) (I.digit w v)) → False := by
      intro u v hu hvα huv
      by_cases hu0 : u = α₀
      · subst hu0
        by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw v hvJ
          cases his : Gg.isXor
          · exact highBit_ne_bit_and (hJmg _ hvJ m hm) (fun w => I.digit w u) fun w => by
              simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {m_g, a, m} i₀
              (by have := Finset.card_insert_le m_g {a, m}; have := Finset.card_le_two (a := a) (b := m); omega)
              (fun p hp => by
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact hmg5
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact ha5
                · rw [Finset.mem_singleton.mp hp]; exact hm5)
            have hw := huv w
            rw [his, boolBin_true, h0 w, hm w,
              hlow m_g (Finset.mem_insert_self m_g _),
              hlow a (Finset.mem_insert_of_mem (Finset.mem_insert_self a _)),
              hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))),
              hi₀1] at hw
            exact Bool.noConfusion hw
        · by_cases hvu : v = u
          · subst v
            cases his : Gg.isXor
            · exact I.hobs.obs_bin_seedBit_impossible hmg5 ha5 true fun w => by
                have hw := huv w; rw [his, boolBin_false, Bool.and_self, h0 w] at hw
                rw [hw, boolBin_true, Bool.xor_comm]
            · exact not_const_highBit m_g false fun w => by
                simpa [his, boolBin_true, Bool.xor_self] using huv w
          · -- `v ∉ J, v ≠ α₀`:
            cases his : Gg.isXor
            · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {m_g, a} i₀ (Finset.card_le_two.trans (by norm_num))
                (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                                · exact hmg5
                                · rw [Finset.mem_singleton.mp hp]; exact ha5)
              have hw := huv w
              rw [his, boolBin_false, h0 w, hhigh m_g (Finset.mem_insert_self m_g _),
                hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)),
                hi₀1, Bool.xor_self, Bool.false_and] at hw
              exact Bool.noConfusion hw
            · -- `digit v = w[m_g] ^^ w[a] ^^ obs[i₀]`!
              have hv_eq : ∀ w : u64,
                  I.digit w v = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
                fun w => by
                  have hw := huv w; rw [his, boolBin_true, h0 w] at hw
                  rw [hw]; exact (by decide : ∀ x y z : Bool, z = (((x ^^ y) ^^ z) ^^ x ^^ y)) _ _ _
              -- Kill `r₁` (`w[b] = boolBin G₁.isXor lhs rhs`) when both sides avoid fresh indices!
              have hkill_r1_known :
                  (∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                  (∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                  False := by
                intro hLok hRok
                have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                    (∀ k, w_u = .gate k → k < r₁) →
                    (∀ j, w_u = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                    (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                    (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, I.tr w w_u = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) := by
                  intro w_u hult hjok
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                  · rcases hjok j rfl with hj | rfl | rfl
                    · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
                      exact Or.inr (Or.inl ⟨{m}, by simp, by simpa using hmb.symm,
                        by simpa using hm5, fun w hw => by
                          rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]⟩)
                    · exact Or.inr (Or.inr (Or.inl fun w => by rw [I.tr_guess, h0 w]))
                    · exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hv_eq w]))
                  · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm,
                      by simpa using ha5, fun w hw => by
                        rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
                  · exact Or.inr (Or.inl ⟨{m_g}, by simp, by simpa using hmgb.symm,
                      by simpa using hmg5, fun w hw => by
                        rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]⟩)
                -- Wires below `r₁` are either `LinTerm`s or the seed-2 form `w[m_g] ^^ w[a] ^^ obs[i₀]`.
                have hlin : ∀ {f : u64 → Bool}, ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∀ w, f w = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) → LinTerm I.obs b f := by
                  rintro f (⟨q, hq⟩ | ⟨S, hSc, hbS, hSh, hZ⟩ | h3)
                  · exact .obsBit q hq
                  · exact .seedZero S hSc hbS hSh hZ
                  · exact .seed1XorObs a i₀ ha5 hab h3
                have hL := hclass G₁.lhs G₁.lhs_lt hLok
                have hR := hclass G₁.rhs G₁.rhs_lt hRok
                have hcompat : ∀ {f : u64 → Bool}, ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∀ w, f w = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, f w = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) →
                    ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, f w = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) := by
                  rintro f (h1 | h2 | h3 | h4)
                  exacts [Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl ⟨a, hab, h3⟩)),
                    Or.inr (Or.inr (Or.inr h4))]
                by_cases hR4 : ∀ w, I.tr w G₁.rhs =
                    (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
                · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 hmg5 ha5 hmgb hab G₁.isXor
                    (hcompat hL) fun w => by rw [hg1 w, hR4 w]
                by_cases hL4 : ∀ w, I.tr w G₁.lhs =
                    (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
                · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 hmg5 ha5 hmgb hab G₁.isXor
                    (hcompat hR) fun w => by rw [hg1 w, boolBin_comm, hL4 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hlin (hL.imp_right (·.imp_right (·.resolve_right hL4))))
                  (hlin (hR.imp_right (·.imp_right (·.resolve_right hR4)))) hg1
              by_cases hW : digitWidth I.rs ≤ 58
              · have hcompl : ∀ j : Fin (digitWidth I.rs), j ∈ guessInIndices I.c ∨ j = u ∨ j = v :=
                  mem_or_eq_of_card_le (by rw [hJcard]; omega) hu hvJ (Ne.symm hvu)
                exact hkill_r1_known (fun j _ => hcompl j) (fun j _ => hcompl j)
              · -- `58 < digitWidth I.rs`: if `r₁` uses a fresh `γ ∉ J ∪ {u, v}`, kill it via `hforbid`!
                have hWgt : 58 < digitWidth I.rs := by omega
                have hgamma_zero : ∀ (w : u64) (γ : Fin (digitWidth I.rs)),
                    (∀ j ∈ guessInIndices I.c, I.digit w j = true) → w.getLsbD m_g.val = true →
                    γ ∉ guessInIndices I.c → γ ≠ u → γ ≠ v → I.digit w γ = false := by
                  intro w γ hwJ hwmg hγ hγu hγv
                  cases hd : I.digit w γ
                  · rfl
                  · exfalso
                    have hu0 : I.digit w u = false := by
                      cases hdu : I.digit w u
                      · rfl
                      · exact (hforbid hWgt hu hγ hγu.symm w hwJ ⟨hdu, hd⟩).elim
                    have hv0 : I.digit w v = false := by
                      cases hdv : I.digit w v
                      · rfl
                      · exact (hforbid hWgt hvJ hγ hγv.symm w hwJ ⟨hdv, hd⟩).elim
                    have hmg' := huv w
                    rw [his, boolBin_true, hu0, hv0, hwmg] at hmg'
                    exact Bool.noConfusion hmg'
                have hallOnes_J : ∀ j ∈ guessInIndices I.c, I.digit (BitVec.allOnes 64) j = true := fun j hj => by
                  obtain ⟨m, _, _, _, _, hm⟩ := hJw j hj
                  rw [hm, BitVec.getLsbD_allOnes, decide_eq_true m.isLt]
                let w_b : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 b.val
                have hw_b_bit : ∀ x : Fin 64, w_b.getLsbD x.val = decide (x ≠ b) := fun x =>
                  allOnesXorTwoPow_getLsbD b x
                have hw_b_J : ∀ j ∈ guessInIndices I.c, I.digit w_b j = true := fun j hj => by
                  obtain ⟨m, _, _, _, hmb, hm⟩ := hJw j hj
                  rw [hm, hw_b_bit m, decide_eq_true hmb]
                have hkill_fresh : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size) (γ : Fin (digitWidth I.rs)),
                    (∀ k, w_u = .gate k → k < r₁) → γ ∉ guessInIndices I.c → γ ≠ u → γ ≠ v →
                    (∀ w, w.getLsbD b.val = boolBin G₁.isXor (I.tr w w_u) (I.digit w γ)) → False := by
                  intro w_u γ hult hγ hγu hγv heq
                  cases his1 : G₁.isXor
                  · have hw := heq (BitVec.allOnes 64)
                    rw [his1, boolBin_false, hgamma_zero (BitVec.allOnes 64) γ hallOnes_J
                      (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hγ hγu hγv,
                      Bool.and_false, BitVec.getLsbD_allOnes, decide_eq_true b.isLt] at hw
                    exact Bool.noConfusion hw
                  · rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                    · obtain ⟨w, hall, hi₀0, hp0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ p
                      refine hforbid hWgt hu hγ hγu.symm w (fun j' hj' => ?_) ⟨?_, ?_⟩
                      · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'
                        rw [hm w, hall m hm5]
                      · rw [h0 w, hall a ha5, hi₀0]; rfl
                      · have hw := heq w
                        rw [his1, boolBin_true, I.tr_obs, hall b hb5, hp0, Bool.false_xor] at hw
                        exact hw.symm
                    · by_cases hj : j ∈ guessInIndices I.c
                      · have hw := heq w_b
                        rw [his1, boolBin_true, I.tr_guess, hw_b_J j hj,
                          hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                          Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                        exact Bool.noConfusion hw
                      · by_cases hju : j = u
                        · subst hju
                          obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
                          have hwJ : ∀ j' ∈ guessInIndices I.c, I.digit w j' = true := fun j' hj' => by
                            obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'; rw [hm w, hall m hm5]
                          have hw := heq w
                          rw [his1, boolBin_true, I.tr_guess, h0 w, hall a ha5, hi₀1, Bool.xor_self,
                            hgamma_zero w γ hwJ (hall m_g hmg5) hγ hγu hγv, Bool.xor_false,
                            hall b hb5] at hw
                          exact Bool.noConfusion hw
                        · by_cases hjv : j = v
                          · subst hjv
                            obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                            have hwJ : ∀ j' ∈ guessInIndices I.c, I.digit w j' = true := fun j' hj' => by
                              obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'; rw [hm w, hall m hm5]
                            have hw := heq w
                            rw [his1, boolBin_true, I.tr_guess, hv_eq w, hall m_g hmg5, hall a ha5, hi₀0,
                              Bool.xor_self, Bool.false_xor,
                              hgamma_zero w γ hwJ (hall m_g hmg5) hγ hγu hγv, Bool.xor_false,
                              hall b hb5] at hw
                            exact Bool.noConfusion hw
                          · have hw := heq (BitVec.allOnes 64)
                            rw [his1, boolBin_true, I.tr_guess,
                              hgamma_zero (BitVec.allOnes 64) j hallOnes_J
                                (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hj hju hjv,
                              hgamma_zero (BitVec.allOnes 64) γ hallOnes_J
                                (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hγ hγu hγv,
                              Bool.xor_false, BitVec.getLsbD_allOnes, decide_eq_true b.isLt] at hw
                            exact Bool.noConfusion hw
                    · have hw := heq w_b
                      rw [his1, boolBin_true, I.tr_gate_of_output hoa w_b, hw_b_bit a, decide_eq_true hab,
                        hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                        Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                      exact Bool.noConfusion hw
                    · have hw := heq w_b
                      rw [his1, boolBin_true, I.tr_gate_of_output hmg w_b, hw_b_bit m_g, decide_eq_true hmgb,
                        hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                        Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                      exact Bool.noConfusion hw
                by_cases hL : ∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v
                · by_cases hR : ∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v
                  · exact hkill_r1_known hL hR
                  · push Not at hR
                    obtain ⟨γ, hRγ, hγ, hγu, hγv⟩ := hR
                    exact hkill_fresh G₁.lhs γ G₁.lhs_lt hγ hγu hγv fun w => by
                      simpa [hRγ, I.tr_guess] using hg1 w
                · push Not at hL
                  obtain ⟨γ, hLγ, hγ, hγu, hγv⟩ := hL
                  exact hkill_fresh G₁.rhs γ G₁.rhs_lt hγ hγu hγv fun w => by
                    simpa [hLγ, I.tr_guess, boolBin_comm] using hg1 w
      · -- `u ∉ J, u ≠ α₀`:
        by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw v hvJ
          have hmmg : m ≠ m_g := hJmg _ hvJ m hm
          cases his : Gg.isXor
          · exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
              simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
          · -- `digit u = w[m_g] ^^ w[m]`!
            have hu_eq : ∀ w : u64, I.digit w u = (w.getLsbD m_g.val ^^ w.getLsbD m.val) := fun w => by
              have hw := huv w; rw [his, boolBin_true, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            have hLin_known : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∀ j, w_u = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u) →
                LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hjok => by
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact .obsBit p fun w => I.tr_obs w p
              · rcases hjok j rfl with hj | rfl | rfl
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact .seedZero {m'} (by simp) (by simpa using hm'b.symm)
                    (by simpa using hm'5) fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                · exact .seedZero {m_g, m} Finset.card_le_two (by simp [hmgb.symm, hmb.symm])
                    (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                                    · exact hmg5
                                    · rw [Finset.mem_singleton.mp hx]; exact hm5) fun w hw => by
                    rw [I.tr_guess, hu_eq w, hw m_g (Finset.mem_insert_self m_g _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), Bool.xor_false]
              · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
              · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm) (by simpa using hmg5) fun w hw => by
                  rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]
            by_cases hW : digitWidth I.rs ≤ 58
            · have hcompl : ∀ j : Fin (digitWidth I.rs), j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u :=
                mem_or_eq_of_card_le (by rw [hJcard]; omega) hα₀ hu (Ne.symm hu0)
              exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                (hLin_known G₁.lhs G₁.lhs_lt fun j _ => hcompl j)
                (hLin_known G₁.rhs G₁.rhs_lt fun j _ => hcompl j) hg1
            · have hWgt : 58 < digitWidth I.rs := by omega
              let w_m : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m_g.val
              have hw_m_bit : ∀ x : Fin 64, w_m.getLsbD x.val = decide (x ≠ m_g) := fun x =>
                allOnesXorTwoPow_getLsbD m_g x
              have hw_m_J : ∀ j ∈ guessInIndices I.c, I.digit w_m j = true := fun j hj => by
                obtain ⟨m', _, _, _, _, hm'⟩ := hJw j hj
                have hm'mg : m' ≠ m_g := hJmg _ hj m' hm'
                rw [hm', hw_m_bit m', decide_eq_true hm'mg]
              have hw_m_u : I.digit w_m u = true := by
                rw [hu_eq, hw_m_bit m_g, hw_m_bit m, decide_eq_false (not_not.mpr rfl),
                  decide_eq_true hmmg]; rfl
              have hw_m_zero : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ u →
                  I.digit w_m γ = false := fun γ hγ hγu => by
                cases hd : I.digit w_m γ
                · rfl
                · exact (hforbid hWgt hu hγ hγu.symm w_m hw_m_J ⟨hw_m_u, hd⟩).elim
              let w_mb : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m_g.val ^^^ BitVec.twoPow 64 b.val
              have hw_mb_bit : ∀ x : Fin 64, w_mb.getLsbD x.val = decide (x ≠ m_g ∧ x ≠ b) :=
                allOnesXorTwoPow₂_getLsbD hmgb
              have hw_mb_J : ∀ j ∈ guessInIndices I.c, I.digit w_mb j = true := fun j hj => by
                obtain ⟨m', _, _, _, hm'b, hm'⟩ := hJw j hj
                have hm'mg : m' ≠ m_g := hJmg _ hj m' hm'
                rw [hm', hw_mb_bit m', decide_eq_true ⟨hm'mg, hm'b⟩]
              have hw_mb_u : I.digit w_mb u = true := by
                rw [hu_eq, hw_mb_bit m_g, hw_mb_bit m, decide_eq_false (fun h' => h'.1 rfl),
                  decide_eq_true ⟨hmmg, hmb⟩]; rfl
              have hw_mb_zero : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ u →
                  I.digit w_mb γ = false := fun γ hγ hγu => by
                cases hd : I.digit w_mb γ
                · rfl
                · exact (hforbid hWgt hu hγ hγu.symm w_mb hw_mb_J ⟨hw_mb_u, hd⟩).elim
              have hkill_fresh : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size) (γ : Fin (digitWidth I.rs)),
                  (∀ k, w_u = .gate k → k < r₁) → γ ∉ guessInIndices I.c → γ ≠ α₀ → γ ≠ u →
                  (∀ w, w.getLsbD b.val = boolBin G₁.isXor (I.tr w w_u) (I.digit w γ)) → False := by
                intro w_u γ hult hγ hγα₀ hγu heq
                cases his1 : G₁.isXor
                · have hw := heq w_m
                  rw [his1, boolBin_false, hw_m_zero γ hγ hγu, Bool.and_false,
                    hw_m_bit b, decide_eq_true hmgb.symm] at hw
                  exact Bool.noConfusion hw
                · rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · obtain ⟨w, hall, hi₀0, hp0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ p
                    refine hforbid hWgt hα₀ hγ hγα₀.symm w (fun j' hj' => ?_) ⟨?_, ?_⟩
                    · obtain ⟨m', _, hm'5, _, _, hm'⟩ := hJw j' hj'; rw [hm' w, hall m' hm'5]
                    · rw [h0 w, hall a ha5, hi₀0]; rfl
                    · have hw := heq w
                      rw [his1, boolBin_true, I.tr_obs, hall b hb5, hp0, Bool.false_xor] at hw
                      exact hw.symm
                  · by_cases hj : j ∈ guessInIndices I.c
                    · have hw := heq w_mb
                      rw [his1, boolBin_true, I.tr_guess, hw_mb_J j hj, hw_mb_zero γ hγ hγu,
                        Bool.xor_false, hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                      exact Bool.noConfusion hw
                    · by_cases hju : j = u
                      · subst hju
                        have hw := heq w_mb
                        rw [his1, boolBin_true, I.tr_guess, hw_mb_u, hw_mb_zero γ hγ hγu,
                          Bool.xor_false, hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                        exact Bool.noConfusion hw
                      · have hw := heq w_m
                        rw [his1, boolBin_true, I.tr_guess, hw_m_zero j hj hju, hw_m_zero γ hγ hγu,
                          Bool.xor_false, hw_m_bit b, decide_eq_true hmgb.symm] at hw
                        exact Bool.noConfusion hw
                  · have hw := heq w_mb
                    rw [his1, boolBin_true, I.tr_gate_of_output hoa w_mb, hw_mb_bit a,
                      decide_eq_true ⟨hmga.symm, hab⟩, hw_mb_zero γ hγ hγu, Bool.xor_false,
                      hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                    exact Bool.noConfusion hw
                  · have hw := heq w_m
                    rw [his1, boolBin_true, I.tr_gate_of_output hmg w_m, hw_m_bit m_g,
                      decide_eq_false (not_not.mpr rfl), hw_m_zero γ hγ hγu, Bool.xor_false,
                      hw_m_bit b, decide_eq_true hmgb.symm] at hw
                    exact Bool.noConfusion hw
              by_cases hL : ∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u
              · by_cases hR : ∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u
                · exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                    (hLin_known G₁.lhs G₁.lhs_lt hL) (hLin_known G₁.rhs G₁.rhs_lt hR) hg1
                · push Not at hR
                  obtain ⟨γ, hRγ, hγ, hγα₀, hγu⟩ := hR
                  exact hkill_fresh G₁.lhs γ G₁.lhs_lt hγ hγα₀ hγu fun w => by
                    simpa [hRγ, I.tr_guess] using hg1 w
              · push Not at hL
                obtain ⟨γ, hLγ, hγ, hγα₀, hγu⟩ := hL
                exact hkill_fresh G₁.rhs γ G₁.rhs_lt hγ hγα₀ hγu fun w => by
                  simpa [hLγ, I.tr_guess, boolBin_comm] using hg1 w
        · -- `u ∉ J, u ≠ α₀, v ∉ J`:
          by_cases hvu : v = u
          · subst v
            cases his : Gg.isXor
            · -- `w[m_g] = digit u`, so `J' = insert u J` has size 57!
              have hmg_u : ∀ w : u64, I.digit w u = w.getLsbD m_g.val := fun w => by
                have hw := huv w; rw [his, boolBin_false, Bool.and_self] at hw; exact hw.symm
              let J' : Finset (Fin (digitWidth I.rs)) := insert u (guessInIndices I.c)
              have hJ'card : J'.card = 57 := by rw [Finset.card_insert_of_notMem hu, hJcard]
              have hAll_J' : ∃ g : Fin I.rs.prod, ∀ j ∈ J', digitBits I.rs g j = true := by
                obtain ⟨w, hall, _, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                refine ⟨I.guess w, fun j hj => ?_⟩
                rcases Finset.mem_insert.mp hj with rfl | hj
                · rw [← InvCircuit.digit, hmg_u w, hall m_g hmg5]
                · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj
                  rw [← InvCircuit.digit, hm w, hall m hm5]
              have hα₀J' : α₀ ∉ J' := by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hu0, hα₀⟩
              rcases digitBits_local_forcing I.rs 57 J' (by rw [hM57] at hprod; exact hprod)
                  hJ'card hAll_J' α₀ hα₀J' with hW | ⟨K, hKsub, _, hF⟩
              · have huniq : ∀ j ∉ J', j = α₀ := fun j hj =>
                  eq_of_notMem_of_card_le (by rw [hJ'card]; omega) hj hα₀J'
                have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → LinTerm I.obs b (fun w => I.tr w w_u) := by
                  intro w_u hult
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ J'
                    · rcases Finset.mem_insert.mp hj with rfl | hj
                      · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm)
                          (by simpa using hmg5) fun w hw => by
                            rw [I.tr_guess, hmg_u w, hw m_g (Finset.mem_singleton_self m_g)]
                      · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
                        exact .seedZero {m} (by simp) (by simpa using hmb.symm)
                          (by simpa using hm5) fun w hw => by
                            rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
                    · obtain rfl : j = α₀ := huniq j hj
                      exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm) (by simpa using hmg5) fun w hw => by
                      rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt) (hLin G₁.rhs G₁.rhs_lt) hg1
              · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hF0 : I.digit w α₀ = false := hF (I.guess w) fun j hj => by
                  rcases Finset.mem_insert.mp (hKsub hj) with rfl | hj
                  · rw [← InvCircuit.digit, hmg_u w, hall m_g hmg5]
                  · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [← InvCircuit.digit, hm w, hall m hm5]
                have hdig := h0 w; rw [hF0, hall a ha5, hi₀0] at hdig; exact Bool.noConfusion hdig
            · exact not_const_highBit m_g false fun w => by
                simpa [his, boolBin_true, Bool.xor_self] using huv w
          · by_cases hv0 : v = α₀
            · exact hvα.resolve_left hu0 hv0
            · -- `α₀, u, v` are 3 distinct non-`J` indices, so `58 < digitWidth I.rs`!
              have hWgt : 58 < digitWidth I.rs := by
                have hsub : ({α₀, u, v} : Finset (Fin (digitWidth I.rs))) ⊆ (guessInIndices I.c)ᶜ := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Finset.mem_compl.mpr hα₀
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Finset.mem_compl.mpr hu
                  · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr hvJ
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu0, Ne.symm hv0]),
                  Finset.card_pair (Ne.symm hvu), Finset.card_compl, Fintype.card_fin, hJcard] at hle
                omega
              cases his : Gg.isXor
              · -- `w[m_g] = digit u && digit v`; at an all-high-ones seed both digits are `true`.
                obtain ⟨w, hall, _, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hwJ : ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun j hj => by
                  obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [hm w, hall m hm5]
                have hw := huv w
                rw [his, boolBin_false, hall m_g hmg5] at hw
                exact hforbid hWgt hu hvJ (Ne.symm hvu) w hwJ (Bool.and_eq_true_iff.mp hw.symm)
              · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hwJ : ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun j hj => by
                  obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [hm w, hall m hm5]
                have hα₀1 : I.digit w α₀ = true := by rw [h0 w, hall a ha5, hi₀0]; rfl
                have hu0' : I.digit w u = false := by
                  cases hdu : I.digit w u
                  · rfl
                  · exact (hforbid hWgt hα₀ hu (Ne.symm hu0) w hwJ ⟨hα₀1, hdu⟩).elim
                have hv0' : I.digit w v = false := by
                  cases hdv : I.digit w v
                  · rfl
                  · exact (hforbid hWgt hα₀ hvJ (Ne.symm hv0) w hwJ ⟨hα₀1, hdv⟩).elim
                have hw := huv w
                rw [his, boolBin_true, hu0', hv0', hall m_g hmg5] at hw
                exact Bool.noConfusion hw
    by_cases hj₁0 : j₁ = α₀
    · exact hkill_rg j₁ j₂ (hj₁0 ▸ hα₀) (Or.inl hj₁0) hmg_eq
    · by_cases hj₂0 : j₂ = α₀
      · exact hkill_rg j₂ j₁ (hj₂0 ▸ hα₀) (Or.inl hj₂0) fun w => by rw [hmg_eq w, boolBin_comm]
      · rcases hnotBothJ with hj₁' | hj₂'
        · exact hkill_rg j₁ j₂ hj₁' (Or.inr hj₂0) hmg_eq
        · exact hkill_rg j₂ j₁ hj₂' (Or.inr hj₁0) fun w => by rw [hmg_eq w, boolBin_comm]
  · -- Subcase 1b: `r_g` is NOT an output, so `J.card = 57`!
    push Not at hrg_out
    have hJcard : (guessInIndices I.c).card = 57 := by
      rw [card_guessInIndices_eq I.c hinj, Finset.filter_true_of_mem, hM57]
      intro k hk q hq
      exact hrg_out k hk (hr_g_uniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) ▸ hq)
    have hForce : ∀ α ∉ guessInIndices I.c, digitWidth I.rs ≤ 58 ∨
        ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → I.digit w α = false := by
      intro α hα
      rcases digitBits_local_forcing I.rs 57 (guessInIndices I.c)
          (by rw [hM57] at hprod; exact hprod) hJcard hAll_J α hα with hD | ⟨K, hKsub, _, hF⟩
      · exact Or.inl hD
      · right
        intro w hw
        refine hF (I.guess w) fun j hj => ?_
        obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j (hKsub hj)
        rw [← InvCircuit.digit, hm w, hw m hm5]
    by_cases hW : digitWidth I.rs ≤ 58
    · -- Unique non-`J` index `α₀` (if any exists; if none, every guess input is in `J`)
      -- Wait: `r₀` gives `I.tr w uGuess₀ = w[a] ^^ obs[i₀]`, so `uGuess₀` cannot only depend on `J`!
      have hkill_r1_of_a_m : ∀ (α₀ : Fin (digitWidth I.rs)) (hα₀ : α₀ ∉ guessInIndices I.c),
          (∀ j ∉ guessInIndices I.c, j = α₀) →
          (∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → False := by
        intro α₀ hα₀ huniq h0
        -- Check `r_g = boolBin Gg.isXor (digit j₁) (digit j₂)`:
        -- Either `tr r_g` is a `LinTerm`, OR `tr r_g = w[a] ^^ w[m] ^^ obs[i₀]`!
        have hrg_cases : LinTerm I.obs b (fun w => I.tr w (.gate r_g)) ∨
            ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
              ∀ w, I.tr w (.gate r_g) = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (I.obs w).getLsbD i₀.val) := by
          by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
          · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
            obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
            left
            exact .seedZero {m₁, m₂} Finset.card_le_two (by simp [hm₁b.symm, hm₂b.symm])
              (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                              · exact hm₁5
                              · rw [Finset.mem_singleton.mp hx]; exact hm₂5) fun w hw => by
              rw [hrg_val w, hm₁ w, hm₂ w, hw m₁ (Finset.mem_insert_self m₁ _),
                hw m₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))]
              cases Gg.isXor <;> rfl
          · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
            obtain rfl : j₂ = α₀ := huniq j₂ h2
            cases his : Gg.isXor
            · left
              exact .seedZero {m₁} (by simp) (by simpa using hm₁b.symm) (by simpa using hm₁5) fun w hw => by
                rw [hrg_val w, his, boolBin_false, hm₁ w, hw m₁ (Finset.mem_singleton_self m₁), Bool.false_and]
            · right
              exact ⟨m₁, hm₁5, hm₁b, fun w => by
                rw [hrg_val w, his, boolBin_true, hm₁ w, h0 w]
                exact (by decide : ∀ x y z : Bool, (x ^^ (y ^^ z)) = (y ^^ x ^^ z)) _ _ _⟩
          · obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
            obtain rfl : j₁ = α₀ := huniq j₁ h1
            cases his : Gg.isXor
            · left
              exact .seedZero {m₂} (by simp) (by simpa using hm₂b.symm) (by simpa using hm₂5) fun w hw => by
                rw [hrg_val w, his, boolBin_false, hm₂ w, hw m₂ (Finset.mem_singleton_self m₂), Bool.and_false]
            · right
              exact ⟨m₂, hm₂5, hm₂b, fun w => by
                rw [hrg_val w, his, boolBin_true, hm₂ w, h0 w]
                exact (by decide : ∀ x y z : Bool, ((y ^^ z) ^^ x) = (y ^^ x ^^ z)) _ _ _⟩
          · have e₁ := huniq j₁ h1
            have e₂ := huniq j₂ h2
            subst e₁ e₂
            left
            cases his : Gg.isXor
            · exact .seed1XorObs a i₀ ha5 hab fun w => by
                rw [hrg_val w, his, boolBin_false, Bool.and_self, h0 w]
            · exact .const false fun w => by rw [hrg_val w, his, boolBin_true, Bool.xor_self]
        rcases hrg_cases with hrgLin | ⟨m, hm5, hmb, hrg2⟩
        · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ k, w_u = .gate k → k < r₁) → LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult => by
            rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
            · exact .obsBit p fun w => I.tr_obs w p
            · by_cases hj : j ∈ guessInIndices I.c
              · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                  rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
              · obtain rfl : j = α₀ := huniq j hj
                exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
            · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
            · exact hrgLin
          exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
            (hLin G₁.lhs G₁.lhs_lt) (hLin G₁.rhs G₁.rhs_lt) hg1
        · have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
              (∀ k, w_u = .gate k → k < r₁) →
              (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
              (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
              (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
              (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (I.obs w).getLsbD i₀.val)) := by
            intro w_u hult
            rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
            · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
            · by_cases hj : j ∈ guessInIndices I.c
              · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                  by simpa using hm'5, fun w hw => by
                    rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
              · obtain rfl : j = α₀ := huniq j hj
                exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [I.tr_guess, h0 w]⟩))
            · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
            · exact Or.inr (Or.inr (Or.inr hrg2))
          by_cases hLg : G₁.lhs = .gate r_g
          · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm5 hab hmb G₁.isXor
              (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLg, hrg2 w]
          · by_cases hRg : G₁.rhs = .gate r_g
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm5 hab hmb G₁.isXor
                (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRg, hrg2 w]
            · have hLin_no_rg : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                  (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .gate r_g →
                  LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                · exact .obsBit p fun w => I.tr_obs w p
                · by_cases hj : j ∈ guessInIndices I.c
                  · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                    exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                  · obtain rfl : j = α₀ := huniq j hj
                    exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                    rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                · exact absurd rfl hne
              exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                (hLin_no_rg G₁.lhs G₁.lhs_lt hLg) (hLin_no_rg G₁.rhs G₁.rhs_lt hRg) hg1
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
      · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
        have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
          obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
          exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
            have hw := h0 w; rw [hm w] at hw
            rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
        have huniq : ∀ j ∉ guessInIndices I.c, j = α₀ := fun j hj =>
          eq_of_notMem_of_card_le (by rw [hJcard]; omega) hj hα₀
        exact hkill_r1_of_a_m α₀ hα₀ huniq h0
      · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        have hrg0 : ∀ w : u64, boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) =
            (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          rw [← hrg_val w, ← hqeq, ← hq, huG0_eq w]
        by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁, m₂} i₀
            (by have := Finset.card_insert_le a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha5
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₁5
              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
          have hw := hrg0 w
          rw [hm₁ w, hm₂ w, hlow a (Finset.mem_insert_self a _),
            hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁ _)),
            hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))),
            hi₀1] at hw
          revert hw; cases Gg.isXor <;> decide
        · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
          have huniq : ∀ j ∉ guessInIndices I.c, j = j₂ := fun j hj =>
            eq_of_notMem_of_card_le (by rw [hJcard]; omega) hj h2
          cases his : Gg.isXor
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁} i₀
              (Finset.card_le_two.trans (by decide))
              (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                              · exact ha5
                              · rw [Finset.mem_singleton.mp hp]; exact hm₁5)
            have hw := hrg0 w
            rw [his, boolBin_false, hm₁ w, hlow a (Finset.mem_insert_self a _),
              hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁)),
              hi₀1, Bool.false_and] at hw
            exact Bool.noConfusion hw
          · have hj₂_eq : ∀ w : u64,
                I.digit w j₂ = (w.getLsbD a.val ^^ w.getLsbD m₁.val ^^ (I.obs w).getLsbD i₀.val) :=
              fun w => by
                have hw := hrg0 w; rw [his, boolBin_true, hm₁ w] at hw
                have key : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → y = (z ^^ x ^^ t) := by decide
                exact key _ _ _ _ hw
            have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                  ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m₁.val ^^ (I.obs w).getLsbD i₀.val)) := by
              intro w_u hult
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
              · by_cases hj : j ∈ guessInIndices I.c
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                    by simpa using hm'5, fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
                · obtain rfl : j = j₂ := huniq j hj
                  exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hj₂_eq w]))
              · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [hrg_val w, hrg0 w]⟩))
            by_cases hLj : G₁.lhs = .input (Fin.natAdd 64 j₂)
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₁5 hab hm₁b G₁.isXor
                (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLj, I.tr_guess, hj₂_eq w]
            · by_cases hRj : G₁.rhs = .input (Fin.natAdd 64 j₂)
              · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₁5 hab hm₁b G₁.isXor
                  (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRj, I.tr_guess, hj₂_eq w]
              · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .input (Fin.natAdd 64 j₂) →
                    LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ guessInIndices I.c
                    · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                      exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                        rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                    · exact absurd (congrArg (fun x => Wire.input (Fin.natAdd 64 x)) (huniq j hj)) hne
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [hrg_val w, hrg0 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt hLj) (hLin G₁.rhs G₁.rhs_lt hRj) hg1
        · obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
          have huniq : ∀ j ∉ guessInIndices I.c, j = j₁ := fun j hj =>
            eq_of_notMem_of_card_le (by rw [hJcard]; omega) hj h1
          cases his : Gg.isXor
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₂} i₀
              (Finset.card_le_two.trans (by decide))
              (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                              · exact ha5
                              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
            have hw := hrg0 w
            rw [his, boolBin_false, hm₂ w, hlow a (Finset.mem_insert_self a _),
              hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)),
              hi₀1, Bool.and_false] at hw
            exact Bool.noConfusion hw
          · have hj₁_eq : ∀ w : u64,
                I.digit w j₁ = (w.getLsbD a.val ^^ w.getLsbD m₂.val ^^ (I.obs w).getLsbD i₀.val) :=
              fun w => by
                have hw := hrg0 w; rw [his, boolBin_true, hm₂ w] at hw
                have key : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → x = (z ^^ y ^^ t) := by decide
                exact key _ _ _ _ hw
            have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                  ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m₂.val ^^ (I.obs w).getLsbD i₀.val)) := by
              intro w_u hult
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
              · by_cases hj : j ∈ guessInIndices I.c
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                    by simpa using hm'5, fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
                · obtain rfl : j = j₁ := huniq j hj
                  exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hj₁_eq w]))
              · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [hrg_val w, hrg0 w]⟩))
            by_cases hLj : G₁.lhs = .input (Fin.natAdd 64 j₁)
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₂5 hab hm₂b G₁.isXor
                (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLj, I.tr_guess, hj₁_eq w]
            · by_cases hRj : G₁.rhs = .input (Fin.natAdd 64 j₁)
              · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₂5 hab hm₂b G₁.isXor
                  (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRj, I.tr_guess, hj₁_eq w]
              · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .input (Fin.natAdd 64 j₁) →
                    LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ guessInIndices I.c
                    · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                      exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                        rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                    · exact absurd (congrArg (fun x => Wire.input (Fin.natAdd 64 x)) (huniq j hj)) hne
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [hrg_val w, hrg0 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt hLj) (hLin G₁.rhs G₁.rhs_lt hRj) hg1
        · have huniq : ∀ j ∉ guessInIndices I.c, j = j₁ := fun j hj =>
            eq_of_notMem_of_card_le (by rw [hJcard]; omega) hj h1
          have hj12 : j₂ = j₁ := huniq j₂ h2
          cases his : Gg.isXor
          · exact hkill_r1_of_a_m j₁ h1 huniq fun w => by
              have hw := hrg0 w; rw [his, hj12, boolBin_false, Bool.and_self] at hw; exact hw
          · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
              have hw := hrg0 w; rw [his, hj12, boolBin_true, Bool.xor_self] at hw
              rw [Bool.xor_false]
              exact (by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw
    · -- `58 < digitWidth I.rs`: every `α ∉ J` is forced to `false` whenever `∀ p ≥ 5, w[p] = true`!
      have hF_all : ∀ α ∉ guessInIndices I.c, ∀ w : u64,
          (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → I.digit w α = false :=
        fun α hα => (hForce α hα).resolve_left hW
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
      · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · by_cases hα₀ : α₀ ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hα₀
          exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
            have hw := hg0 w; rw [hα₀in, I.tr_guess, hm w] at hw; exact hw
        · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
          have hw := huG0_eq w
          rw [hα₀in, I.tr_guess, hF_all α₀ hα₀ w hall, hall a ha5, hi₀0] at hw
          exact Bool.noConfusion hw
      · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        have hrg0 : ∀ w : u64, boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) =
            (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          rw [← hrg_val w, ← hqeq, ← hq, huG0_eq w]
        by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁, m₂} i₀
            (by have := Finset.card_insert_le a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha5
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₁5
              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
          have hw := hrg0 w
          rw [hm₁ w, hm₂ w, hlow a (Finset.mem_insert_self a _),
            hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁ _)),
            hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))),
            hi₀1] at hw
          revert hw; cases Gg.isXor <;> decide
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          cases his : Gg.isXor
          · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
            have hw := hrg0 w
            rw [his, boolBin_false, hF_all j₂ h2 w hall, Bool.and_false, hall a ha5, hi₀0] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
            have hw := hrg0 w
            rw [his, boolBin_true, hm₁ w, hall m₁ hm₁5, hF_all j₂ h2 w hall, hall a ha5, hi₀1] at hw
            exact Bool.noConfusion hw
        · obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          cases his : Gg.isXor
          · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
            have hw := hrg0 w
            rw [his, boolBin_false, hF_all j₁ h1 w hall, Bool.false_and, hall a ha5, hi₀0] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
            have hw := hrg0 w
            rw [his, boolBin_true, hm₂ w, hall m₂ hm₂5, hF_all j₁ h1 w hall, hall a ha5, hi₀1] at hw
            exact Bool.noConfusion hw
        · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
          have hw := hrg0 w
          rw [hF_all j₁ h1 w hall, hF_all j₂ h2 w hall, hall a ha5, hi₀0] at hw
          revert hw; cases Gg.isXor <;> decide

/-! ### Case 2b′: OneSlack with `O_o = 5` and no guess gate

Once an output gate pins the missing digit, every input of the later gates is an observation bit,
a high seed bit, the pinned digit, or one more gate over those. The lemmas below kill a target bit
computed from such inputs. -/

/-- Transport a predicate on seed functions along a pointwise equality. -/
lemma pred_of_pointwise {p : (u64 → Bool) → Prop} {f g : u64 → Bool} (hf : p f)
    (h : ∀ w, g w = f w) : p g := by
  rwa [show g = f from funext h]

lemma highPair_ge {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) :
    ∀ p ∈ ({x, y} : Finset (Fin 64)), 5 ≤ p.val := fun p hp => by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hx
  · rw [Finset.mem_singleton.mp hp]; exact hy

lemma highPair_notMem {x y Q : Fin 64} (hxQ : x ≠ Q) (hyQ : y ≠ Q) :
    Q ∉ ({x, y} : Finset (Fin 64)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hxQ.symm, hyQ.symm⟩

/-- A function that vanishes once two high seed bits `x, y ≠ Q` are cleared is a `LinTerm`. -/
lemma LinTerm.seedZero₂ {obs : u64 → u64} {Q x y : Fin 64} (hx5 : 5 ≤ x.val) (hy5 : 5 ≤ y.val)
    (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    LinTerm obs Q f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

/-- An observation bit, or a high seed bit other than the target `Q`. -/
inductive SeedObsAtom (obs : u64 → u64) (Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → SeedObsAtom obs Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ Q → (∀ w, f w = w.getLsbD m.val) → SeedObsAtom obs Q f

/-- A `SeedObsAtom`, or the pinned digit `w[P] ⊕ obs[i]`. -/
def PinAtom (obs : u64 → u64) (P Q i : Fin 64) (f : u64 → Bool) : Prop :=
  SeedObsAtom obs Q f ∨ ∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)

lemma SeedObsAtom.linTerm {obs : u64 → u64} {Q : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : LinTerm obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

lemma PinAtom.linTerm {obs : u64 → u64} {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hPQ : P ≠ Q)
    {f : u64 → Bool} (hf : PinAtom obs P Q i f) : LinTerm obs Q f :=
  hf.elim SeedObsAtom.linTerm fun hp => .seed1XorObs P i hP5 hPQ hp

/-- Two seed/observation atoms XOR to a `LinTerm`: two observation bits give `obsXor`, a seed bit
and an observation bit give `seed1XorObs`, and two seed bits vanish once both are cleared. -/
lemma SeedObsAtom.xor_linTerm {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) :
    LinTerm obs Q (fun w => f w ^^ g w) := by
  cases hf with
  | obsBit s hs =>
    cases hg with
    | obsBit t ht => exact .obsXor s t fun w => by rw [hs w, ht w]
    | seed m hm5 hmQ hm =>
      exact .seed1XorObs m s hm5 hmQ fun w => by rw [hs w, hm w, Bool.xor_comm]
  | seed m hm5 hmQ hm =>
    cases hg with
    | obsBit t ht => exact .seed1XorObs m t hm5 hmQ fun w => by rw [hm w, ht w]
    | seed m' hm'5 hm'Q hm' =>
      exact LinTerm.seedZero₂ hm5 hm'5 hmQ hm'Q fun w h1 h2 => by
        rw [hm w, hm' w, h1, h2, Bool.xor_false]

/-- `w[Q]` is not the XOR of three atoms. Two of them always combine into a `LinTerm`: either two
seed/observation atoms, or two copies of the pinned digit, which cancel. -/
lemma pinAtom_xor3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = (a w ^^ b w ^^ g w)) : False := by
  have hkill : ∀ {x y z : u64 → Bool}, PinAtom obs P Q i x → SeedObsAtom obs Q y →
      SeedObsAtom obs Q z → (∀ w, w.getLsbD Q.val = boolBin true (x w) (y w ^^ z w)) → False :=
    fun hx hy hz => linTerm_bin_ne_highBit hobs hQ5 true (hx.linTerm hP5 hPQ) (hy.xor_linTerm hz)
  have hcancel : ∀ x y : Bool, (x ^^ y ^^ x) = y := by decide
  have hrot : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ (x ^^ y)) := by decide
  have hswap : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ (x ^^ z)) := by decide
  rcases hb with hb | hb <;> rcases hg with hg | hg
  · exact hkill ha hb hg fun w => by rw [heq w, boolBin_true, Bool.xor_assoc]
  · rcases ha with ha | ha
    · exact hkill (Or.inr hg) ha hb fun w => by rw [heq w, boolBin_true, hrot]
    · exact linTerm_ne_highBit hobs hQ5 hb.linTerm fun w => by
        rw [heq w, ha w, hg w, hcancel]
  · rcases ha with ha | ha
    · exact hkill (Or.inr hb) ha hg fun w => by rw [heq w, boolBin_true, hswap]
    · exact linTerm_ne_highBit hobs hQ5 hg.linTerm fun w => by
        rw [heq w, ha w, hb w, Bool.xor_self, Bool.false_xor]
  · exact linTerm_ne_highBit hobs hQ5 (ha.linTerm hP5 hPQ) fun w => by
      rw [heq w, hb w, hg w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- `w[Q]` is not a gate over `a ∘ b` and `g`, for atoms `a, b, g`. If the top gate is AND, set
`g` to `0` while `w[Q] = 1`. XOR over XOR is `pinAtom_xor3_ne_highBit`. XOR over `a ∧ b` splits by
the factors. A seed-bit factor makes `a ∧ b` vanish together with that bit. Two observation bits
give an observation AND, and two pinned factors give `α` itself; both are `LinTerm`s. A mixed
product `obs[s] ∧ α` is killed by an existing observation fact. -/
lemma pinAtom_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (boolBin isX₁ (a w) (b w)) (g w)) : False := by
  -- On a seed with `w[P] = w[Q] = 1` and `obs[i] = 1`, the pinned digit is `0` but `w[Q] = 1`.
  obtain ⟨w₁, hall₁, hi₁⟩ := hobs.highBits_one_obs_true {P, Q} i
    (Finset.card_le_two.trans (by norm_num)) (by simp [hP5, hQ5])
  have hQ₁ : w₁.getLsbD Q.val = true := hall₁ Q (by simp)
  have hpin₁ : ∀ {f : u64 → Bool}, (∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      f w₁ = false := fun hf => by rw [hf w₁, hall₁ P (by simp), hi₁, Bool.xor_self]
  cases isX₂
  · rcases hg with (⟨s, hs⟩ | ⟨m, _, hmQ, hm⟩) | hg
    · exact hobs.obs_and_ne_highBit s Q hQ5 (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hs w, Bool.and_comm]
    · exact highBit_ne_bit_and hmQ (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hm w, Bool.and_comm]
    · have hw := heq w₁
      rw [boolBin_false, hpin₁ hg, Bool.and_false, hQ₁] at hw
      exact Bool.noConfusion hw
  cases isX₁
  swap
  · exact pinAtom_xor3_ne_highBit hobs hP5 hQ5 hPQ ha hb hg fun w => by
      rw [heq w, boolBin_true, boolBin_true]
  have heq' : ∀ w, w.getLsbD Q.val = ((a w && b w) ^^ g w) := fun w => by
    rw [heq w, boolBin_true, boolBin_false]
  -- A seed factor `w[x]` makes `a ∧ b` vanish whenever `w[x] = 0`.
  have hseed : ∀ x : Fin 64, 5 ≤ x.val → x ≠ Q →
      (∀ w : u64, w.getLsbD x.val = false → (a w && b w) = false) → False := by
    intro x hx5 hxQ hZ
    rcases hg with (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩) | hg
    · exact hobs.obs_bin_zeroOnLow_ne_highBit hQ5 true (fun w => a w && b w) {x} (by simp)
        (by simpa using hx5) (fun w hw => hZ w (hw x (Finset.mem_singleton_self x))) fun w => by
          rw [heq' w, hr w, boolBin_true, Bool.xor_comm]
    · have hw := heq' (BitVec.twoPow 64 Q.val)
      rw [hZ _ (by rw [twoPow_getLsbD, decide_eq_false hxQ]), hm, twoPow_getLsbD, twoPow_getLsbD,
        decide_eq_false hmQ, decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {Q, P, x} i
        (Finset.card_le_three.trans (by norm_num)) (fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hQ5
          · exact hP5
          · exact hx5)
      have hw := heq' w
      rw [hZ w (hlow x (by simp)), hg w, hlow Q (by simp), hlow P (by simp), hi] at hw
      exact Bool.noConfusion hw
  -- A product `obs[s] ∧ α`.
  have hobsPin : ∀ (s : Fin 64) {y z : u64 → Bool}, (∀ w, y w = (obs w).getLsbD s.val) →
      (∀ w, z w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      (∀ w, w.getLsbD Q.val = ((y w && z w) ^^ g w)) → False := by
    intro s y z hy hz hyz
    rcases hg with (⟨r, hr⟩ | ⟨m, hm5, hmQ, hm⟩) | hg
    · exact obs_xor_and_ne_highBit hobs false r s Q hQ5 z fun w => by
        rw [hyz w, hr w, hy w, Bool.xor_false, Bool.xor_comm]
    · exact obs_and_ne_xor_highBits hobs s Q m hmQ.symm hQ5 hm5 z fun w => by
        rw [hyz w, hm w, hy w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hw := hyz w₁
      rw [hpin₁ hz, Bool.and_false, hpin₁ hg, hQ₁] at hw
      exact Bool.noConfusion hw
  rcases ha with (⟨s, hs⟩ | ⟨x, hx5, hxQ, hx⟩) | ha
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact linTerm_bin_ne_highBit hobs hQ5 true
        (LinTerm.obsAnd (f := fun w => a w && b w) s t fun w => by rw [hs w, ht w])
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact hobsPin s hs hb heq'
  · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.false_and]
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact hobsPin t ht ha fun w => by rw [heq' w, Bool.and_comm]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact linTerm_bin_ne_highBit hobs hQ5 true (PinAtom.linTerm hP5 hPQ (Or.inr ha))
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true, ha w, hb w, Bool.and_self]

/-- `w[Q]` is not a gate whose inputs are atoms or one fixed gate `a ∘ b` over atoms: two atoms
are `LinTerm`s, one copy of `a ∘ b` is `pinAtom_depth2_ne_highBit`, and two copies collapse to
`0` (XOR) or to `a ∘ b` itself (AND). -/
lemma pinAtom_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b f g : u64 → Bool} (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b)
    (hf : PinAtom obs P Q i f ∨ ∀ w, f w = boolBin isX₁ (a w) (b w))
    (hg : PinAtom obs P Q i g ∨ ∀ w, g w = boolBin isX₁ (a w) (b w))
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hf.linTerm hP5 hPQ) (hg.linTerm hP5 hPQ) heq
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hf fun w => by
      rw [heq w, hg w]; exact boolBin_comm _ _ _
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hg fun w => by
      rw [heq w, hf w]
  · cases isX₂
    · exact linTerm_bin_ne_highBit hobs hQ5 isX₁ (ha.linTerm hP5 hPQ) (hb.linTerm hP5 hPQ)
        fun w => by rw [heq w, hf w, hg w, boolBin_false, Bool.and_self]
    · exact not_const_highBit Q false fun w => by
        rw [heq w, hf w, hg w, boolBin_true, Bool.xor_self]

/-- Inputs that `linTerm_bin_seed2XorObs_ne_highBit` accepts next to `w[a₁] ⊕ w[a₂] ⊕ obs[p]`,
together with that expression itself. -/
inductive Seed2Partner (obs : u64 → u64) (Q a₁ a₂ p : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (q : Fin 64) : (∀ w, f w = (obs w).getLsbD q.val) → Seed2Partner obs Q a₁ a₂ p f
  | seedZero (S : Finset (Fin 64)) : S.card ≤ 2 → Q ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → Seed2Partner obs Q a₁ a₂ p f
  | seed1XorObs (a₃ : Fin 64) : 5 ≤ a₃.val → a₃ ≠ Q →
      (∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) → Seed2Partner obs Q a₁ a₂ p f
  | self : (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) →
      Seed2Partner obs Q a₁ a₂ p f

/-- `w[Q]` is not a gate over two `Seed2Partner`s. If either input is `w[a₁] ⊕ w[a₂] ⊕ obs[p]`
this is `linTerm_bin_seed2XorObs_ne_highBit`; otherwise both inputs are `LinTerm`s. -/
lemma seed2Partner_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {Q a₁ a₂ p : Fin 64} (hQ5 : 5 ≤ Q.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁Q : a₁ ≠ Q) (ha₂Q : a₂ ≠ Q) (isX : Bool) {f g : u64 → Bool}
    (hf : Seed2Partner obs Q a₁ a₂ p f) (hg : Seed2Partner obs Q a₁ a₂ p g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX (f w) (g w)) : False := by
  have hshape : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ Q ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ Q ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inl ⟨q, hq⟩
    | seedZero S hS hQS hS5 hZ => exact Or.inr (Or.inl ⟨S, hS, hQS, hS5, hZ⟩)
    | seed1XorObs a₃ _ ha₃Q ha₃ => exact Or.inr (Or.inr (Or.inl ⟨a₃, ha₃Q, ha₃⟩))
    | self hs => exact Or.inr (Or.inr (Or.inr hs))
  have hlin : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) ∨
        LinTerm obs Q f := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inr (.obsBit q hq)
    | seedZero S hS hQS hS5 hZ => exact Or.inr (.seedZero S hS hQS hS5 hZ)
    | seed1XorObs a₃ ha₃5 ha₃Q ha₃ => exact Or.inr (.seed1XorObs a₃ p ha₃5 ha₃Q ha₃)
    | self hs => exact Or.inl hs
  rcases hlin hg with hg' | hg'
  · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hf)
      fun w => by rw [heq w, hg' w]
  · rcases hlin hf with hf' | hf'
    · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hg)
        fun w => by rw [heq w, hf' w]; exact boolBin_comm _ _ _
    · exact linTerm_bin_ne_highBit hobs hQ5 isX hf' hg' heq

/-- If the first output gate is `w[P] = X ⊕ α` for an observation gate `X = obs[p] ∘ obs[q]`, the
digit is pinned as `α = w[P] ⊕ X`. A later gate `w[Q] = f ∘ α` is impossible when `f` is `α`,
`X`, an observation bit, or a high seed bit. Under AND, `f` alone must copy `w[Q]`, except
`f = α`, where `w[Q] = w[P] ⊕ X`. Under XOR, `f = α` gives `0`, `f = X` gives `w[P]`, a seed bit
gives `w[Q] ⊕ w[P] ⊕ w[m] = X`, which fails when all high bits are `1` and `X = 0`, and an
observation bit gives `w[Q] ⊕ w[P] = obs[r] ⊕ X`, which fails on a seed with `w[Q] = w[P] = 0`. -/
lemma obsGatePin_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (z w)) : False := by
  have hcancel : ∀ x y : Bool, y = ((x ^^ y) ^^ x) := by decide
  have hQPcard : ({Q, P} : Finset (Fin 64)).card ≤ 2 := Finset.card_le_two
  have hQPhigh := highPair_ge hQ5 hP5
  cases isX₂
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩)
    · -- `w[Q] = α = w[P] ⊕ X`
      have hQz : ∀ w : u64, w.getLsbD Q.val = z w := fun w => by
        rw [heq w, boolBin_false, hf w, Bool.and_self]
      cases isX
      · exact obs_and_ne_xor_highBits hobs p Q P hPQ.symm hQ5 hP5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [hQz w, hz w, boolBin_false]; exact hcancel _ _
      · exact hobs.obs_xor_obs_ne_xor_highSeedBits p q Q P hQ5 hP5 hPQ.symm fun w => by
          rw [hQz w, hz w, boolBin_true]; exact hcancel _ _
    · cases isX
      · exact hobs.obs_and_ne_highBit p Q hQ5 (fun w => (obs w).getLsbD q.val && z w) fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_false, Bool.and_assoc]
      · exact obs_xor_obs_and_ne_highBit hobs p q Q hQ5 z fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_true]
    · exact hobs.obs_and_ne_highBit r Q hQ5 z fun w => by rw [heq w, boolBin_false, hr w]
    · exact highBit_ne_bit_and hmQ z fun w => by rw [heq w, boolBin_false, hm w]
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, hm5, _, hm⟩)
    · exact not_const_highBit Q false fun w => by rw [heq w, boolBin_true, hf w, Bool.xor_self]
    · exact highBit_ne_boolBin_bits hPQ hPQ false fun w => by
        rw [heq w, boolBin_true, hf w, hz w, boolBin_false, Bool.and_self]
        exact (by decide : ∀ x y : Bool, (y ^^ (x ^^ y)) = x) _ _
    · -- `w[Q] ⊕ w[P] = obs[r] ⊕ X`
      have hQP : ∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) =
          ((obs w).getLsbD r.val ^^ boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) :=
        fun w => by
          rw [heq w, boolBin_true, hr w, hz w]
          exact (by decide : ∀ x y z : Bool, (x ^^ (y ^^ z) ^^ y) = (x ^^ z)) _ _ _
      have hpair : ∀ t : Fin 64,
          (∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) = (obs w).getLsbD t.val) → False :=
        fun t ht => obs_ne_xor_seedBits hobs t Q P hPQ.symm fun w => (ht w).symm
      have hsame : (∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) = false) → False := fun h0 =>
        highBit_ne_boolBin_bits hPQ hPQ false fun w => by
          rw [boolBin_false, Bool.and_self]
          exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ (h0 w)
      cases isX
      · by_cases hrp : r = p
        · subst hrp
          by_cases hqr : q = r
          · subst hqr
            exact hsame fun w => by rw [hQP w, boolBin_false, Bool.and_self, Bool.xor_self]
          · obtain ⟨w, hlow, h1, h0⟩ :=
              hobs.highBits_zero_obs_true_false {Q, P} r q hQPcard hQPhigh (Ne.symm hqr)
            have hw := hQP w
            rw [hlow Q (by simp), hlow P (by simp), boolBin_false, h1, h0] at hw
            exact Bool.noConfusion hw
        · obtain ⟨w, hlow, h1, h0⟩ :=
            hobs.highBits_zero_obs_true_false {Q, P} r p hQPcard hQPhigh hrp
          have hw := hQP w
          rw [hlow Q (by simp), hlow P (by simp), boolBin_false, h1, h0] at hw
          exact Bool.noConfusion hw
      · by_cases hrp : r = p
        · subst hrp
          exact hpair q fun w => by rw [hQP w, boolBin_true, ← Bool.xor_assoc, Bool.xor_self,
            Bool.false_xor]
        · by_cases hrq : r = q
          · subst hrq
            exact hpair p fun w => by
              rw [hQP w, boolBin_true]
              exact (by decide : ∀ x y : Bool, (x ^^ (y ^^ x)) = y) _ _
          · by_cases hpq : p = q
            · subst hpq
              exact hpair r fun w => by rw [hQP w, boolBin_true, Bool.xor_self, Bool.xor_false]
            · obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits Q P r p q hQ5 hP5 hrp hrq hpq
              exact hw (by rw [hQP w, boolBin_true, Bool.xor_assoc])
    · obtain ⟨w, hall, hp0, hq0⟩ := hobs.highBits_one_obs_zero_zero {Q, m, P} p q
        (Finset.card_le_three) (by simp [hQ5, hm5, hP5])
      have hw := heq w
      rw [boolBin_true, hm w, hz w, hall Q (by simp), hall m (by simp), hall P (by simp), hp0,
        hq0] at hw
      revert hw; cases isX <;> decide

/-- A gate over two seed/observation atoms is a `LinTerm`: XOR is `SeedObsAtom.xor_linTerm`, and an
AND vanishes with any seed-bit factor or is an observation AND. -/
lemma SeedObsAtom.bin_linTerm {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) (isX : Bool) :
    LinTerm obs Q (fun w => boolBin isX (f w) (g w)) := by
  cases isX
  swap
  · simpa only [boolBin_true] using hf.xor_linTerm hg
  have hseed : ∀ m : Fin 64, 5 ≤ m.val → m ≠ Q →
      (∀ w : u64, w.getLsbD m.val = false → (f w && g w) = false) →
      LinTerm obs Q (fun w => boolBin false (f w) (g w)) := fun m hm5 hmQ hZ =>
    .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [boolBin_false]; exact hZ w (hw m (Finset.mem_singleton_self m))
  cases hf with
  | seed m hm5 hmQ hm => exact hseed m hm5 hmQ fun w hw => by rw [hm w, hw, Bool.false_and]
  | obsBit s hs =>
    cases hg with
    | seed m hm5 hmQ hm => exact hseed m hm5 hmQ fun w hw => by rw [hm w, hw, Bool.and_false]
    | obsBit t ht => exact .obsAnd s t fun w => by rw [boolBin_false, hs w, ht w]

/-- `w[T]` is not `x ∧ y` for a seed/observation atom `x`. -/
lemma SeedObsAtom.and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Fin 64}
    (hT5 : 5 ≤ T.val) {x : u64 → Bool} (hx : SeedObsAtom obs T x) (y : u64 → Bool) :
    ¬ ∀ w, w.getLsbD T.val = (x w && y w) := by
  intro h
  cases hx with
  | obsBit s hs => exact hobs.obs_and_ne_highBit s T hT5 y fun w => by rw [h w, hs w]
  | seed m _ hmT hm => exact highBit_ne_bit_and hmT y fun w => by rw [h w, hm w]

lemma SeedObsAtom.seed2Partner {obs : u64 → u64} {Q a₁ a₂ p : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : Seed2Partner obs Q a₁ a₂ p f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

lemma Seed2Partner.seedZero₂ {obs : u64 → u64} {Q a₁ a₂ p x y : Fin 64} (hx5 : 5 ≤ x.val)
    (hy5 : 5 ≤ y.val) (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    Seed2Partner obs Q a₁ a₂ p f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

/-- `obsGatePin_bin_ne_highBit` with the pinned digit `z` as either input, or as neither (then both
inputs are `LinTerm`s). -/
lemma obsGatePin_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f g z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (hg : (∀ w, g w = z w) ∨
      (∀ w, g w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hlin : ∀ {x : u64 → Bool},
      ((∀ w, x w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x) → LinTerm obs Q x := fun hx =>
    hx.elim (pred_of_pointwise ((SeedObsAtom.obsBit p fun _ => rfl).bin_linTerm
      (.obsBit q fun _ => rfl) isX)) SeedObsAtom.linTerm
  rcases hg with hg | hg
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz hf fun w => by rw [heq w, hg w]
  rcases hf with hf | hf
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz (Or.inr hg) fun w => by
      rw [heq w, hf w, boolBin_comm]
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hlin hf) (hlin hg) heq

/-- An input of the decoder other than a missing digit: an observation bit, or a guessed high seed
bit, which is neither of the two target bits `P, Q`. -/
inductive BaseAtom (obs : u64 → u64) (P Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → BaseAtom obs P Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ P → m ≠ Q → (∀ w, f w = w.getLsbD m.val) →
      BaseAtom obs P Q f

lemma BaseAtom.atomP {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs P f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmP _ hm => exact .seed m hm5 hmP hm

lemma BaseAtom.atomQ {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 _ hmQ hm => exact .seed m hm5 hmQ hm

/-- The first mix gate is the output gate `w[P] = L ∘ δ` of `P`, with `L = obs[p] ∘ obs[q]`. An AND
gate is impossible, and so is a guessed seed bit `δ = w[m]`; so the gate is XOR and `δ` is a
missing digit. -/
lemma outputFirst_pin {obs : u64 → u64} (hobs : EvenParityObsProps obs) {P p q : Fin 64}
    (hP5 : 5 ≤ P.val) (isXL isX₀ : Bool) (D : (u64 → Bool) → Prop) {δ : u64 → Bool}
    (hδ : D δ ∨ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ ∀ w, δ w = w.getLsbD m.val)
    (hPeq : ∀ w, w.getLsbD P.val =
      boolBin isX₀ (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) (δ w)) :
    isX₀ = true ∧ D δ := by
  have hxor : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  cases isX₀
  · exfalso
    cases isXL
    · exact hobs.obs_and_ne_highBit p P hP5 (fun w => (obs w).getLsbD q.val && δ w) fun w => by
        rw [hPeq w, boolBin_false, boolBin_false, Bool.and_assoc]
    · exact obs_xor_obs_and_ne_highBit hobs p q P hP5 δ fun w => by
        rw [hPeq w, boolBin_false, boolBin_true]
  rcases hδ with hδ | ⟨m, hm5, hmP, hm⟩
  · exact ⟨rfl, hδ⟩
  exfalso
  cases isXL
  · exact obs_and_ne_xor_highBits hobs p P m hmP.symm hP5 hm5 (fun w => (obs w).getLsbD q.val)
      fun w => by rw [hPeq w, boolBin_true, boolBin_false, hm w]; exact hxor _ _
  · exact hobs.obs_xor_obs_ne_xor_highSeedBits p q P m hP5 hm5 hmP.symm fun w => by
      rw [hPeq w, boolBin_true, boolBin_true, hm w]; exact hxor _ _

/-- The first mix gate is the output gate of `P` and has pinned the missing digit as
`α = w[P] ⊕ L`, for `L = obs[p] ∘ obs[q]`. The other inputs of `Q` are atoms, `α`, `w[P]`, and the
value of the one remaining gate `X`. If `L` is that gate, this is `obsGatePin_gate_ne_highBit`.
Otherwise `L = obs[p]`, `α` is a pinned atom, and `X` is a constant, an observation gate, or a gate
over pinned atoms. -/
lemma outputFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isXL isX₂ : Bool)
    {α X f g : u64 → Bool}
    (hPeq : ∀ w, w.getLsbD P.val =
      (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) ^^ α w))
    (hX : (∀ w, X w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (p = q ∧ isXL = false ∧ (LinTerm obs Q X ∨ ∃ (isXN : Bool) (a b : u64 → Bool),
        (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨ ∀ w, a w = w.getLsbD P.val) ∧
        (BaseAtom obs P Q b ∨ (∀ w, b w = α w) ∨ ∀ w, b w = w.getLsbD P.val) ∧
        ∀ w, X w = boolBin isXN (a w) (b w))))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = w.getLsbD P.val) ∨
      ∀ w, f w = X w)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = w.getLsbD P.val) ∨
      ∀ w, g w = X w)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, BaseAtom obs P Q x → C x) → C α →
      C (fun w => w.getLsbD P.val) → C X → C f ∧ C g := by
    intro C hB hα hP' hX'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = w.getLsbD P.val) ∨ ∀ w, x w = X w) → C x := by
      intro x hx
      rcases hx with hx | hx | hx | hx
      · exact hB x hx
      · exact pred_of_pointwise hα hx
      · exact pred_of_pointwise hP' hx
      · exact pred_of_pointwise hX' hx
    exact ⟨key hf, key hg⟩
  have hαe : ∀ w, α w = (w.getLsbD P.val ^^
      boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := fun w => by
    rw [hPeq w]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  rcases hX with hX | ⟨rfl, rfl, hX⟩
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => (∀ w, x w = α w) ∨
        (∀ w, x w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x)
      (fun x hx => Or.inr (Or.inr hx.atomQ)) (Or.inl fun _ => rfl) (Or.inr (Or.inr hPatom))
      (Or.inr (Or.inl hX))
    exact obsGatePin_gate_ne_highBit hobs hP5 hQ5 hPQ isXL isX₂ hαe hCf hCg hQeq
  have hαpin : PinAtom obs P Q p α := Or.inr fun w => by
    rw [hαe w, boolBin_false, Bool.and_self]
  have hatom : ∀ {a : u64 → Bool}, (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨
      ∀ w, a w = w.getLsbD P.val) → PinAtom obs P Q p a := by
    intro a ha
    rcases ha with ha | ha | ha
    · exact Or.inl ha.atomQ
    · exact pred_of_pointwise hαpin ha
    · exact Or.inl (pred_of_pointwise hPatom ha)
  rcases hX with hX | ⟨isXN, a, b, ha, hb, hXe⟩
  · obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun x hx => hx.atomQ.linTerm)
      (hαpin.linTerm hP5 hPQ) hPatom.linTerm hX
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q p x ∨ ∀ w, x w = boolBin isXN (a w) (b w))
      (fun x hx => Or.inl (Or.inl hx.atomQ)) (Or.inl hαpin) (Or.inl (Or.inl hPatom)) (Or.inr hXe)
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXN isX₂ (hatom ha) (hatom hb) hCf hCg hQeq

/-- The first mix gate `N = obs[i] ∘ δ` is not an output, and the guess width is at most `58`, so
`δ` is the one missing digit `α` or a guessed seed bit. The output gate of `P` reads two inputs among
atoms, `α`, and `N`; the output gate of `Q` may also read `w[P]`. Every way the gate of `P` can
produce `w[P]` either fails outright or pins `α` and `N` to forms for which no gate over the inputs
of `Q` produces `w[Q]`:
* `α` and `N` both become `LinTerm`s;
* `α` and `N` become pinned atoms `w[P] ⊕ obs[s]` or one gate over such atoms;
* or `α` and `N` become partners of a three-term XOR `w[P] ⊕ w[m] ⊕ obs[i]`. -/
lemma mixFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₀ isX₁ isX₂ : Bool)
    {α δ N u v f g : u64 → Bool}
    (hδ : (∀ w, δ w = α w) ∨
      ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧ m₀ ≠ P ∧ m₀ ≠ Q ∧ ∀ w, δ w = w.getLsbD m₀.val)
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (δ w))
    (hu : BaseAtom obs P Q u ∨ (∀ w, u w = α w) ∨ ∀ w, u w = N w)
    (hv : BaseAtom obs P Q v ∨ (∀ w, v w = α w) ∨ ∀ w, v w = N w)
    (hPeq : ∀ w, w.getLsbD P.val = boolBin isX₁ (u w) (v w))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = N w) ∨
      ∀ w, f w = w.getLsbD P.val)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = N w) ∨
      ∀ w, g w = w.getLsbD P.val)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hobsA : ∀ {T : Fin 64} (s : Fin 64), SeedObsAtom obs T (fun w => (obs w).getLsbD s.val) :=
    fun s => .obsBit s fun _ => rfl
  -- Any class of seed functions holding the atoms, `α` and `N` holds both inputs of `Q`.
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, SeedObsAtom obs Q x → C x) → C α → C N →
      C f ∧ C g := by
    intro C hA hα' hN'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = N w) ∨ ∀ w, x w = w.getLsbD P.val) → C x := by
      intro x hx
      rcases hx with hx | hx | hx | hx
      · exact hA x hx.atomQ
      · exact pred_of_pointwise hα' hx
      · exact pred_of_pointwise hN' hx
      · exact hA x (pred_of_pointwise hPatom hx)
    exact ⟨key hf, key hg⟩
  have finLin : LinTerm obs Q α → LinTerm obs Q N → False := fun hα' hN' => by
    obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun x hx => hx.linTerm) hα' hN'
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  have finPin : ∀ (s : Fin 64) (isXg : Bool) {a b : u64 → Bool}, PinAtom obs P Q s a →
      PinAtom obs P Q s b → (PinAtom obs P Q s α ∨ ∀ w, α w = boolBin isXg (a w) (b w)) →
      (PinAtom obs P Q s N ∨ ∀ w, N w = boolBin isXg (a w) (b w)) → False := by
    intro s isXg a b ha hb hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q s x ∨ ∀ w, x w = boolBin isXg (a w) (b w))
      (fun x hx => Or.inl (Or.inl hx)) hα' hN'
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXg isX₂ ha hb hCf hCg hQeq
  have finSeed2 : ∀ (m p : Fin 64), 5 ≤ m.val → m ≠ Q → Seed2Partner obs Q P m p α →
      Seed2Partner obs Q P m p N → False := by
    intro m p hm5 hmQ hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (Seed2Partner obs Q P m p) (fun x hx => hx.seed2Partner) hα' hN'
    exact seed2Partner_gate_ne_highBit hobs hQ5 hP5 hm5 hPQ hmQ isX₂ hCf hCg hQeq
  have hNlin : SeedObsAtom obs Q δ → LinTerm obs Q N := fun hδA =>
    pred_of_pointwise ((hobsA i).bin_linTerm hδA isX₀) hN
  have hxor_cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  -- `w[P] = α ∘ α`: XOR is constant, and AND makes `α = w[P]` an atom.
  have hαα : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (α w)) → False := fun h => by
    cases isX₁
    · have hαA : SeedObsAtom obs Q α :=
        pred_of_pointwise hPatom fun w => by rw [h w, boolBin_false, Bool.and_self]
      refine finLin hαA.linTerm (hNlin ?_)
      rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
      · exact pred_of_pointwise hαA hδ
      · exact .seed m₀ hm5 hmQ hm
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
  -- `w[P] = N ∘ N`: only `N = w[P]` survives, so `w[P] = obs[i] ⊕ δ`. A seed bit `δ` is ruled out,
  -- and `δ = α` pins `α`.
  have hNN : (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (N w)) → False := fun h => by
    cases isX₁
    swap
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
    have hPN : ∀ w, w.getLsbD P.val = boolBin isX₀ ((obs w).getLsbD i.val) (δ w) := fun w => by
      rw [h w, boolBin_false, Bool.and_self, hN w]
    cases isX₀
    · exact hobs.obs_and_ne_highBit i P hP5 δ fun w => by rw [hPN w, boolBin_false]
    rcases hδ with hδ | ⟨m₀, _, hmP, _, hm⟩
    · have hα : PinAtom obs P Q i α := Or.inr fun w => by
        rw [hPN w, boolBin_true, hδ w]
        exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
      exact finLin (hα.linTerm hP5 hPQ)
        (pred_of_pointwise hPatom.linTerm fun w => by rw [hN w, ← hPN w])
    · exact obs_ne_xor_seedBits hobs i P m₀ hmP.symm fun w => by
        rw [hPN w, boolBin_true, hm w]; exact hxor_cancel _ _
  -- `w[P] = α ∘ b` for an atom `b`: AND fails, so `α = w[P] ⊕ b`.
  have hαB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 α fun w => by
        rw [h w, boolBin_false, Bool.and_comm]
    have hα : ∀ w, α w = (w.getLsbD P.val ^^ b w) := fun w => by
      rw [h w, boolBin_true]; exact hxor_cancel _ _
    cases hb with
    | obsBit s hs =>
      -- `α` is pinned with `obs[s]`, and `N` is a gate over pinned atoms.
      have hαs : PinAtom obs P Q s α := Or.inr fun w => by rw [hα w, hs w]
      have hδs : PinAtom obs P Q s δ := by
        rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
        · exact pred_of_pointwise hαs hδ
        · exact Or.inl (.seed m₀ hm5 hmQ hm)
      exact finPin s isX₀ (Or.inl (hobsA i)) hδs (Or.inl hαs) (Or.inr hN)
    | seed m hm5 _ hmQ hm =>
      -- `α = w[P] ⊕ w[m]` vanishes with `w[P], w[m]`.
      have hα0 : ∀ w : u64, w.getLsbD P.val = false → w.getLsbD m.val = false → α w = false :=
        fun w h1 h2 => by rw [hα w, hm w, h1, h2]; rfl
      rcases hδ with hδ | ⟨m₀, hm₀5, _, hm₀Q, hm₀⟩
      · cases isX₀
        · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by
              rw [hN w, boolBin_false, hδ w, hα0 w h1 h2, Bool.and_false])
        · exact finSeed2 m i hm5 hmQ (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (.self fun w => by
              rw [hN w, boolBin_true, hδ w, hα w, hm w]
              exact (by decide : ∀ x y z : Bool, (z ^^ (x ^^ y)) = (x ^^ y ^^ z)) _ _ _)
      · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0) (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
  -- `w[P] = N ∘ b` for an atom `b`: AND fails, a seed bit `δ` makes the right side a `LinTerm`,
  -- `N = obs[i] ∧ α` is ruled out, and `N = obs[i] ⊕ α` pins `α` and `N`.
  have hNB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 N fun w => by
        rw [h w, boolBin_false, Bool.and_comm]
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, _, hm₀⟩
    swap
    · exact linTerm_bin_ne_highBit hobs hP5 true
        (pred_of_pointwise ((hobsA i).bin_linTerm (.seed m₀ hm₀5 hm₀P hm₀) isX₀) hN)
        hb.atomP.linTerm h
    cases isX₀
    · cases hb with
      | obsBit s hs =>
        exact obs_xor_and_ne_highBit hobs false s i P hP5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hs w]
          exact (by decide : ∀ x y : Bool, ((x ^^ false) ^^ y) = (y ^^ x)) _ _
      | seed m hm5 hmP _ hm =>
        exact obs_and_ne_xor_highBits hobs i P m hmP.symm hP5 hm5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hm w]; exact hxor_cancel _ _
    · cases hb with
      | obsBit s hs =>
        -- `N = w[P] ⊕ obs[s]` is pinned, and `α = obs[i] ⊕ N` is a gate over pinned atoms.
        have hNs : PinAtom obs P Q s N := Or.inr fun w => by
          rw [h w, boolBin_true, hs w]; exact hxor_cancel _ _
        exact finPin s true (Or.inl (hobsA i)) hNs (Or.inr fun w => by
            rw [hN w, boolBin_true, boolBin_true, hδ w]
            exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _) (Or.inl hNs)
      | seed m hm5 _ hmQ hm =>
        -- `N = w[P] ⊕ w[m]` and `α = w[P] ⊕ w[m] ⊕ obs[i]`.
        have hNe : ∀ w, N w = (w.getLsbD P.val ^^ w.getLsbD m.val) := fun w => by
          rw [h w, boolBin_true, hm w]; exact hxor_cancel _ _
        refine finSeed2 m i hm5 hmQ (.self fun w => ?_)
          (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by rw [hNe w, h1, h2]; rfl)
        have hw := hN w
        rw [boolBin_true, hδ w, hNe w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  -- `w[P] = α ∘ N`. With `δ = α` the gate is a fixed function of `α` and `obs[i]`, which two seeds
  -- with `w[P] = 1` refute. With `δ = w[m₀]`, AND gates fail and XOR gates pin `α` and `N`.
  have hαN : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (N w)) → False := fun h => by
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, hm₀Q, hm₀⟩
    · obtain ⟨w₁, hP₁, hi₁⟩ := hobs.highBit_one_obs_true hP5 i
      obtain ⟨w₂, hP₂, hi₂⟩ := hobs.highBits_one_obs_false {P} i (by simp) (by simpa using hP5)
      have h1 := h w₁
      have h2 := h w₂
      rw [hN w₁, hδ w₁, hP₁, hi₁] at h1
      rw [hN w₂, hδ w₂, hP₂ P (Finset.mem_singleton_self P), hi₂] at h2
      exact (by decide : ∀ x₀ x₁ a b : Bool, true = boolBin x₁ a (boolBin x₀ true a) →
        true = boolBin x₁ b (boolBin x₀ false b) → False) isX₀ isX₁ _ _ h1 h2
    cases isX₁ <;> cases isX₀
    · exact highBit_ne_bit_and hm₀P (fun w => α w && (obs w).getLsbD i.val) fun w => by
        rw [h w, hN w, hm₀ w, boolBin_false, boolBin_false]
        exact (by decide : ∀ a o d : Bool, (a && (o && d)) = (d && (a && o))) _ _ _
    · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {P, m₀} i (Finset.card_le_two.trans (by norm_num))
        (highPair_ge hP5 hm₀5)
      have h1 := h w
      rw [hN w, hm₀ w, boolBin_false, boolBin_true, hw P (Finset.mem_insert_self P _),
        hw m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)), hi, Bool.xor_self,
        Bool.and_false] at h1
      exact Bool.noConfusion h1
    · exact finLin (LinTerm.seedZero₂ hP5 hm₀5 hPQ hm₀Q fun w h1 h2 => by
          have hw := h w
          rw [boolBin_true, hN w, boolBin_false, hm₀ w, h1, h2, Bool.and_false,
            Bool.xor_false] at hw
          exact hw.symm)
        (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
    · exact finSeed2 m₀ i hm₀5 hm₀Q
        (.self fun w => by
          rw [h w, hN w, boolBin_true, boolBin_true, hm₀ w]
          exact (by decide : ∀ a o d : Bool, a = ((a ^^ (o ^^ d)) ^^ d ^^ o)) _ _ _)
        (.seed1XorObs m₀ hm₀5 hm₀Q fun w => by rw [hN w, boolBin_true, hm₀ w, Bool.xor_comm])
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact linTerm_ne_highBit hobs hP5 (hu.atomP.bin_linTerm hv.atomP isX₁) hPeq
  · exact hαB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hNB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hαB hv fun w => by rw [hPeq w, hu w]
  · exact hαα fun w => by rw [hPeq w, hu w, hv w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w]
  · exact hNB hv fun w => by rw [hPeq w, hu w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w, boolBin_comm]
  · exact hNN fun w => by rw [hPeq w, hu w, hv w]

/-- If the digits in `J` are all `1` and `rs.prod ≤ 2 ^ (J.card + 1)`, then two further digits are
not both `1`. Otherwise `J.card + 2` digits would be `1`, which needs a product of at least
`2 ^ (J.card + 2)`. -/
lemma digitBits_forbid_pair_of_card (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (J.card + 1)) {α β : Fin (digitWidth rs)} (hα : α ∉ J) (hβ : β ∉ J)
    (hαβ : α ≠ β) (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    ¬ (digitBits rs g α = true ∧ digitBits rs g β = true) := by
  intro ⟨h1, h2⟩
  let S : Finset (Fin (digitWidth rs)) := insert α (insert β J)
  have hScard : S.card = J.card + 2 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hαβ, hα⟩),
      Finset.card_insert_of_notMem hβ]
  have hSall : ∀ j ∈ S, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h2
    · exact hg j hj
  have hge := (digitBits_allTrue_bound rs S g hSall).1
  rw [hScard] at hge
  have h2 : 2 ^ (J.card + 2) = 2 * 2 ^ (J.card + 1) := by ring
  have hpos : 0 < 2 ^ (J.card + 1) := Nat.two_pow_pos _
  omega

/-- If the digits in `J` are all `1`, `rs.prod ≤ 2 ^ (J.card + 1)`, and there are more than
`J.card + 1` digits, then every further digit is `0`. If one of them were `1`, the `J.card + 1`
true digits would not be all the digits, and then the product must exceed `2 ^ (J.card + 1)`. -/
lemma digitBits_forbid_one_of_card (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (J.card + 1)) (hW : J.card + 1 < digitWidth rs)
    {α : Fin (digitWidth rs)} (hα : α ∉ J) (g : Fin rs.prod)
    (hg : ∀ j ∈ J, digitBits rs g j = true) : digitBits rs g α = false := by
  cases h1 : digitBits rs g α
  · rfl
  exfalso
  have hSall : ∀ j ∈ insert α J, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    · exact hg j hj
  have hgt := (digitBits_allTrue_bound rs _ g hSall).2
    (by rw [Finset.card_insert_of_notMem hα]; exact hW)
  rw [Finset.card_insert_of_notMem hα] at hgt
  omega

/-- The guess width exceeds `58`, so every missing digit (class `D`) is `0` on seeds whose high bits
are all `1`. A gate `w[T] = x ∘ y` over atoms, missing digits, and `N = obs[i] ∘ δ` (where `δ` is a
missing digit or a seed bit) must be `d ⊕ w[m]` for a missing digit `d` and a seed bit `m`.
* There is an all-high-ones seed where `N` and all missing digits vanish, so an AND with such an
  input fails there, and so does a gate over two of them.
* A gate over two atoms is a `LinTerm`.
* A missing digit XOR an observation bit fails on a seed with all high bits `1` and that
  observation bit `0`. A missing digit XOR a seed bit is the claimed form.
* `N ⊕ b` for an atom `b` fails. With `δ = w[m₀]` it is a `LinTerm`. With `N = obs[i] ∧ δ` an
  observation fact rules it out. With `N = obs[i] ⊕ δ`, a seed with all high bits `1` and suitable
  observation bits rules it out. -/
lemma wideGate_eq_digit_xor_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {T E i : Fin 64} (hT5 : 5 ≤ T.val) (D : (u64 → Bool) → Prop)
    (hD : ∀ d, D d → ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → d w = false)
    (isX₀ isX : Bool) {δ N x y : u64 → Bool}
    (hδ : D δ ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧ m₀ ≠ T ∧ ∀ w, δ w = w.getLsbD m₀.val)
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (δ w))
    (hx : BaseAtom obs T E x ∨ D x ∨ ∀ w, x w = N w)
    (hy : BaseAtom obs T E y ∨ D y ∨ ∀ w, y w = N w)
    (heq : ∀ w, w.getLsbD T.val = boolBin isX (x w) (y w)) :
    ∃ d : u64 → Bool, ∃ m : Fin 64, D d ∧ 5 ≤ m.val ∧ m ≠ T ∧ m ≠ E ∧
      ∀ w, w.getLsbD T.val = (d w ^^ w.getLsbD m.val) := by
  have hxor_cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  -- A seed with all high bits `1` on which `N` vanishes.
  obtain ⟨w₀, hall₀, hN₀⟩ : ∃ w₀ : u64, (∀ p : Fin 64, 5 ≤ p.val → w₀.getLsbD p.val = true) ∧
      N w₀ = false := by
    rcases hδ with hδ | ⟨m₀, hm₀5, _, hm₀⟩
    · obtain ⟨w, hall, hi, _⟩ := hobs.highAll_one_obs_zero_zero i i
      exact ⟨w, hall, by rw [hN w, hi, hD δ hδ w hall]; cases isX₀ <;> rfl⟩
    · cases isX₀
      · obtain ⟨w, hall, hi, _⟩ := hobs.highAll_one_obs_zero_zero i i
        exact ⟨w, hall, by rw [hN w, hi, boolBin_false, Bool.false_and]⟩
      · obtain ⟨w, hall, hi⟩ := hobs.highAll_one_obs_true i
        exact ⟨w, hall, by rw [hN w, hi, hm₀ w, hall m₀ hm₀5, boolBin_true, Bool.xor_self]⟩
  have hsmall0 : ∀ {z : u64 → Bool}, (D z ∨ ∀ w, z w = N w) → z w₀ = false := by
    intro z hz
    rcases hz with hz | hz
    · exact hD z hz w₀ hall₀
    · rw [hz w₀, hN₀]
  have hT₀ : w₀.getLsbD T.val = true := hall₀ T hT5
  -- The core case: a missing digit or `N` on the left, an atom on the right.
  have hmixed : ∀ {z b : u64 → Bool}, (D z ∨ ∀ w, z w = N w) → BaseAtom obs T E b →
      (∀ w, w.getLsbD T.val = boolBin isX (z w) (b w)) →
      ∃ d : u64 → Bool, ∃ m : Fin 64, D d ∧ 5 ≤ m.val ∧ m ≠ T ∧ m ≠ E ∧
        ∀ w, w.getLsbD T.val = (d w ^^ w.getLsbD m.val) := by
    intro z b hz hb h
    cases isX
    · have hw := h w₀
      rw [boolBin_false, hsmall0 hz, Bool.false_and, hT₀] at hw
      exact Bool.noConfusion hw
    rcases hz with hz | hz
    · cases hb with
      | obsBit s hs =>
        obtain ⟨w, hall, hs0, _⟩ := hobs.highAll_one_obs_zero_zero s s
        have hw := h w
        rw [boolBin_true, hD z hz w hall, hs w, hs0, hall T hT5] at hw
        exact Bool.noConfusion hw
      | seed m hm5 hmT hmE hm =>
        exact ⟨z, m, hz, hm5, hmT, hmE, fun w => by rw [h w, boolBin_true, hm w]⟩
    exfalso
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀T, hm₀⟩
    swap
    · exact linTerm_bin_ne_highBit hobs hT5 true
        (pred_of_pointwise (pred_of_pointwise
          ((SeedObsAtom.obsBit i fun _ => rfl).bin_linTerm (.seed m₀ hm₀5 hm₀T hm₀) isX₀) hN) hz)
        hb.atomP.linTerm h
    cases isX₀
    · cases hb with
      | obsBit s hs =>
        exact obs_xor_and_ne_highBit hobs false s i T hT5 δ fun w => by
          rw [h w, boolBin_true, hz w, hN w, boolBin_false, hs w]
          exact (by decide : ∀ x y : Bool, ((x ^^ false) ^^ y) = (y ^^ x)) _ _
      | seed m hm5 hmT _ hm =>
        exact obs_and_ne_xor_highBits hobs i T m hmT.symm hT5 hm5 δ fun w => by
          rw [h w, boolBin_true, hz w, hN w, boolBin_false, hm w]; exact hxor_cancel _ _
    · cases hb with
      | obsBit s hs =>
        obtain ⟨w, hall, hi0, hs0⟩ := hobs.highAll_one_obs_zero_zero i s
        have hw := h w
        rw [boolBin_true, hz w, hN w, boolBin_true, hi0, hD δ hδ w hall, hs w, hs0,
          hall T hT5] at hw
        exact Bool.noConfusion hw
      | seed m hm5 _ _ hm =>
        obtain ⟨w, hall, hi1⟩ := hobs.highAll_one_obs_true i
        have hw := h w
        rw [boolBin_true, hz w, hN w, boolBin_true, hi1, hD δ hδ w hall, hm w, hall m hm5,
          hall T hT5] at hw
        exact Bool.noConfusion hw
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (linTerm_ne_highBit hobs hT5 (hx.atomP.bin_linTerm hy.atomP isX) heq).elim
  · exact hmixed hy hx fun w => by rw [heq w, boolBin_comm]
  · exact hmixed hx hy heq
  · have hw := heq w₀
    rw [hsmall0 hx, hsmall0 hy, hT₀] at hw
    cases isX <;> exact Bool.noConfusion hw

/-- Both output bits are a missing digit XOR a seed bit: `w[P] = d ⊕ w[m]` and
`w[Q] = d' ⊕ w[m']`. The same digit cannot appear in both, since only `w[Q]` changes on the seed
`2^Q`. Two different digits cannot both be `1` once every other seed bit is `1`, yet a seed that
clears `P` (and also `Q` unless `m' = P`) makes both of them `1`. -/
lemma digitXorSeed_pair_impossible {d d' : u64 → Bool} {P Q m m' : Fin 64} (hPQ : P ≠ Q)
    (hmP : m ≠ P) (hmQ : m ≠ Q) (hm'Q : m' ≠ Q)
    (hP : ∀ w, w.getLsbD P.val = (d w ^^ w.getLsbD m.val))
    (hQ : ∀ w, w.getLsbD Q.val = (d' w ^^ w.getLsbD m'.val))
    (hpair : (∀ w, d w = d' w) ∨ ∀ w : u64, (∀ x : Fin 64, x ≠ P → x ≠ Q → w.getLsbD x.val = true) →
      ¬ (d w = true ∧ d' w = true)) : False := by
  rcases hpair with hsame | hforbid
  · have h1 := hP (BitVec.twoPow 64 Q.val)
    have h2 := hQ (BitVec.twoPow 64 Q.val)
    rw [twoPow_getLsbD, twoPow_getLsbD, decide_eq_false hPQ, decide_eq_false hmQ,
      Bool.xor_false] at h1
    rw [twoPow_getLsbD, twoPow_getLsbD, decide_eq_true rfl, decide_eq_false hm'Q,
      Bool.xor_false, ← hsame] at h2
    exact Bool.noConfusion (h1.trans h2.symm)
  by_cases hm'P : m' = P
  · subst hm'P
    let w := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m'.val
    have hw : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ m') := allOnesXorTwoPow_getLsbD m'
    refine hforbid w (fun x hxP _ => by rw [hw x, decide_eq_true hxP]) ⟨?_, ?_⟩
    · have h1 := hP w
      rw [hw m', hw m, decide_eq_false (not_not.mpr rfl), decide_eq_true hmP] at h1
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h1
    · have h2 := hQ w
      rw [hw Q, hw m', decide_eq_true hPQ.symm, decide_eq_false (not_not.mpr rfl)] at h2
      exact (by decide : ∀ x : Bool, true = (x ^^ false) → x = true) _ h2
  · let w := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 P.val ^^^ BitVec.twoPow 64 Q.val
    have hw : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ P ∧ x ≠ Q) :=
      allOnesXorTwoPow₂_getLsbD hPQ
    refine hforbid w (fun x hxP hxQ => by rw [hw x, decide_eq_true ⟨hxP, hxQ⟩]) ⟨?_, ?_⟩
    · have h1 := hP w
      rw [hw P, hw m, decide_eq_false (fun h => h.1 rfl), decide_eq_true ⟨hmP, hmQ⟩] at h1
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h1
    · have h2 := hQ w
      rw [hw Q, hw m', decide_eq_false (fun h => h.2 rfl), decide_eq_true ⟨hm'P, hm'Q⟩] at h2
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h2

/-- A guess digit that the circuit never copies to an output: `w ↦ digit j` for some `j ∉ J`. -/
def missingDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ j ∉ guessInIndices I.c, ∀ w, d w = I.digit w j

/-- With at most `J.card + 1` digits there is at most one missing digit, so all missing digits are
one function `α` (constant `false` if there is none). -/
lemma missingDigit_unique (I : InvCircuit) (hW : digitWidth I.rs ≤ (guessInIndices I.c).card + 1) :
    ∃ α : u64 → Bool, ∀ d, missingDigit I d → ∀ w, d w = α w := by
  by_cases hex : ∃ j, j ∉ guessInIndices I.c
  · obtain ⟨α₀, hα₀⟩ := hex
    refine ⟨fun w => I.digit w α₀, fun d ⟨j, hj, hd⟩ w => ?_⟩
    have hjα : j = α₀ := Finset.card_le_one.mp
      (by rw [Finset.card_compl, Fintype.card_fin]; omega) j (Finset.mem_compl.mpr hj) α₀
      (Finset.mem_compl.mpr hα₀)
    rw [hd w, hjα]
  · push Not at hex
    exact ⟨fun _ => false, fun d ⟨j, hj, _⟩ => absurd (hex j) hj⟩

/-- With more than `J.card + 1` digits, a missing digit is `0` whenever all digits in `J` are `1`
(`digitBits_forbid_one_of_card`). -/
lemma missingDigit_eq_false (I : InvCircuit)
    (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    (hW : (guessInIndices I.c).card + 1 < digitWidth I.rs) {d : u64 → Bool}
    (hd : missingDigit I d) (w : u64) (hw : ∀ j ∈ guessInIndices I.c, I.digit w j = true) :
    d w = false := by
  obtain ⟨j, hj, hdj⟩ := hd
  rw [hdj w]
  exact digitBits_forbid_one_of_card I.rs _ hle hW hj (I.guess w) hw

/-- Two missing digits are the same digit, or they are never both `1` while all digits in `J` are
`1` (`digitBits_forbid_pair_of_card`). -/
lemma missingDigit_pair (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    {d d' : u64 → Bool} (hd : missingDigit I d) (hd' : missingDigit I d') :
    (∀ w, d w = d' w) ∨ ∀ w : u64, (∀ j ∈ guessInIndices I.c, I.digit w j = true) →
      ¬ (d w = true ∧ d' w = true) := by
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hd'
  by_cases hjj : j = j'
  · subst hjj
    exact Or.inl fun w => (hdj w).trans (hdj' w).symm
  · refine Or.inr fun w hw ⟨h1, h2⟩ => ?_
    rw [hdj w] at h1
    rw [hdj' w] at h2
    exact digitBits_forbid_pair_of_card I.rs _ hle hj hj' hjj (I.guess w) hw ⟨h1, h2⟩

/-- An atom away from `P` and `Q` is in particular an atom away from `Q`. -/
lemma BaseAtom.retarget {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : BaseAtom obs Q Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 _ hmQ hm => exact .seed m hm5 hmQ hmQ hm

/-- The OneSlack case with `O_o = 5` and no guess gate, once its two mix outputs `P, Q` are ordered
so that the gate `rP` of `P` comes before the gate `rQ` of `Q`. The circuit has at most one more gate.
The earliest mix gate reads an observation value `L` and a guess digit `δ`.
* If that gate is `rP`, `w[P] = L ⊕ δ` with `δ` a missing digit (`outputFirst_pin`). For guess width
  above `58` this fails on an all-high-ones seed. Otherwise `δ` is the unique missing digit, and the
  gate of `Q` fails (`outputFirst_narrow_impossible`).
* Otherwise it is the extra gate `N`. For guess width at most `58` this is
  `mixFirst_narrow_impossible`. Above `58`, both outputs are a missing digit XOR a seed bit
  (`wideGate_eq_digit_xor_seed`), which `digitXorSeed_pair_impossible` refutes. -/
lemma oneSlack_obs5_ordered_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo5 : (outputsOf I.c .obs).card = 5)
    (hGg0 : (gatesOf I.c .guess).card = 0) {P Q : Fin 64} {rP rQ : Fin I.c.size} (hPQ : P ≠ Q)
    (hoP : I.c.outputs P = .gate rP) (hoQ : I.c.outputs Q = .gate rQ)
    (hPmix : wireClass I.c (.gate rP) = .mix) (hQmix : wireClass I.c (.gate rQ) = .mix)
    (hrPQ : rP < rQ) : False := by
  have hobs := I.hobs
  have hinj := I.outputs_injective
  have hsize := I.hsize
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 :=
    Finset.eq_of_subset_of_card_le h.obs_sub (by rw [hSo5, card_lowBits (n := 5) (by decide)])
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsEq5
  have hP5 : 5 ≤ P.val := hge5 P (by rw [hoP, hPmix])
  have hQ5 : 5 ≤ Q.val := hge5 Q (by rw [hoQ, hQmix])
  -- The guessed digits `J`: each is a high seed bit other than `P, Q`.
  have hJcard : (guessInIndices I.c).card = 57 := by
    rw [card_guessInIndices I.c hinj hGg0, hM57]
  have hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1) := by
    rw [hJcard, ← hM57]; exact h.prod_le
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ m ≠ Q ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoP] at hmo; cases hmo),
      (fun h' => by rw [h', hoQ] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hJhigh : ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) →
      ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun w hall j hj => by
    obtain ⟨m, hm5, _, _, hm⟩ := hJw j hj
    rw [hm w, hall m hm5]
  -- Every wire is an atom, a missing digit, one of the two output gates, or the extra gate.
  have hwire : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
        u = .gate rP ∨ u = .gate rQ ∨ ∃ k, k ≠ rP ∧ k ≠ rQ ∧ u = .gate k := fun u => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl (.obsBit p fun w => I.tr_obs w p)
    · by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmP, hmQ, hm⟩ := hJw j hj
        exact Or.inl (.seed m hm5 hmP hmQ fun w => by rw [I.tr_guess, hm w])
      · exact Or.inr (Or.inl ⟨j, hj, fun w => I.tr_guess w j⟩)
    · by_cases hkP : k = rP
      · exact Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkP)))
      by_cases hkQ : k = rQ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkQ))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, rfl⟩)))
  -- There is at most one gate besides `rP` and `rQ`.
  have hextra : ∀ k k' : Fin I.c.size, k ≠ rP → k ≠ rQ → k' ≠ rP → k' ≠ rQ → k = k' := by
    intro k k' hkP hkQ hk'P hk'Q
    by_contra hkk
    have hP3 : rP ∉ ({rQ, k, k'} : Finset (Fin I.c.size)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hrPQ.ne, Ne.symm hkP, Ne.symm hk'P⟩
    have hQ2 : rQ ∉ ({k, k'} : Finset (Fin I.c.size)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hkQ, Ne.symm hk'Q⟩
    have h4 : ({rP, rQ, k, k'} : Finset (Fin I.c.size)).card = 4 := by
      rw [Finset.card_insert_of_notMem hP3, Finset.card_insert_of_notMem hQ2,
        Finset.card_pair hkk]
    have := Finset.card_le_univ ({rP, rQ, k, k'} : Finset (Fin I.c.size))
    rw [h4, Fintype.card_fin] at this
    omega
  -- An observation gate other than `rP, rQ` combines two observation bits.
  have hobsGate : ∀ k : Fin I.c.size, wireClass I.c (.gate k) = .obs →
      ∃ (isX : Bool) (p q : Fin 64), ∀ w, I.tr w (.gate k) =
        boolBin isX ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
    intro k hkobs
    have hkP : k ≠ rP := fun h' => by rw [h', hPmix] at hkobs; cases hkobs
    have hkQ : k ≠ rQ := fun h' => by rw [h', hQmix] at hkobs; cases hkobs
    obtain ⟨Gk⟩ := binGate_of_nonconst I.c k (by simp [hkobs])
    have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess Gk.wireClass_eq.symm).trans (by rw [hkobs]))
    have hleaf : ∀ v : Wire (64 + digitWidth I.rs) I.c.size, (∀ j, v = .gate j → j < k) →
        (wireClass I.c v).hasGuess = false → ∃ i : Fin 64, v = .input (Fin.castAdd _ i) :=
      fun v hvlt hv => (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjP : j ≠ rP := fun h' => by
          rw [h'] at hjG
          rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hPmix <;>
            cases hPmix
        have hjQ : j ≠ rQ := fun h' => by
          rw [h'] at hjG
          rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hQmix <;>
            cases hQmix
        exact lt_irrefl _ (hextra j k hjP hjQ hkP hkQ ▸ hvlt j hj)
    obtain ⟨i₁, hi₁⟩ := hleaf Gk.lhs Gk.lhs_lt hl
    obtain ⟨i₂, hi₂⟩ := hleaf Gk.rhs Gk.rhs_lt hr
    refine ⟨Gk.isXor, i₁, i₂, fun w => (Gk.trace_eq (I.env w)).trans ?_⟩
    rw [hi₁, hi₂]
    exact congrArg₂ (boolBin Gk.isXor) (I.tr_obs w i₁) (I.tr_obs w i₂)
  -- The two output gates.
  obtain ⟨GP⟩ := binGate_of_nonconst I.c rP (by simp [hPmix])
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c rQ (by simp [hQmix])
  have hgP : ∀ w : u64, w.getLsbD P.val = boolBin GP.isXor (I.tr w GP.lhs) (I.tr w GP.rhs) :=
    fun w => (I.tr_gate_of_output hoP w).symm.trans (GP.trace_eq (I.env w))
  have hgQ : ∀ w : u64, w.getLsbD Q.val = boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) :=
    fun w => (I.tr_gate_of_output hoQ w).symm.trans (GQ.trace_eq (I.env w))
  -- The earliest mix gate `r₀ = L ∘ δ₀`.
  obtain ⟨r₀, hmin⟩ : ∃ r₀, IsLeast (↑(gatesOf I.c .mix) : Set (Fin I.c.size)) r₀ :=
    ⟨_, (gatesOf I.c .mix).isLeast_min' ⟨rP, mem_gatesOf.mpr hPmix⟩⟩
  have hr₀P : r₀ ≤ rP := hmin.2 (mem_gatesOf.mpr hPmix)
  obtain ⟨G₀, hG₀l, hG₀r⟩ := earliestMixGate_inputs I.c hmin
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, G₀.rhs = .input (Fin.natAdd 64 j₀) := by
    rcases wire_cases G₀.rhs with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [hp, wireClass_castAdd] at hG₀r; simp at hG₀r
    · exact ⟨j, hj⟩
    · exact absurd (Finset.card_eq_zero.mp hGg0 ▸ mem_gatesOf.mpr (hk ▸ hG₀r))
        (Finset.notMem_empty k)
  have hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀) :=
    fun w => (G₀.trace_eq (I.env w)).trans (by rw [hj₀]; exact congrArg _ (I.tr_guess w j₀))
  have hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ P ∧ m₀ ≠ Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val := by
    by_cases hj : j₀ ∈ guessInIndices I.c
    · exact Or.inr (hJw j₀ hj)
    · exact Or.inl ⟨j₀, hj, fun _ => rfl⟩
  by_cases hr₀ : r₀ = rP
  · /- Case (i): the earliest mix gate is the output gate of `P`. Its observation input `L` is an
    observation bit or an observation gate. -/
    subst hr₀
    obtain ⟨isXL, p, q, hLe, hLX⟩ : ∃ (isXL : Bool) (p q : Fin 64),
        (∀ w, I.tr w G₀.lhs = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) ∧
        ((p = q ∧ isXL = false) ∨ ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ G₀.lhs = .gate k) := by
      rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
      · exact ⟨false, p, p, fun w => by rw [hp, I.tr_obs, boolBin_false, Bool.and_self],
          Or.inl ⟨rfl, rfl⟩⟩
      · have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
        obtain ⟨isX, p, q, hpq⟩ := hobsGate k hkobs
        exact ⟨isX, p, q, fun w => by rw [hk, hpq w],
          Or.inr ⟨k, (fun h' => by rw [h', hPmix] at hkobs; cases hkobs),
            (fun h' => by rw [h', hQmix] at hkobs; cases hkobs), hk⟩⟩
    have hP0 : ∀ w : u64, w.getLsbD P.val = boolBin G₀.isXor
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) (I.digit w j₀) :=
      fun w => by rw [← I.tr_gate_of_output hoP w, hg₀ w, hLe w]
    obtain ⟨hX0, hD0⟩ := outputFirst_pin hobs hP5 isXL G₀.isXor (missingDigit I.toInvCircuit)
      (hδ₀.imp_right fun ⟨m, hm5, hmP, _, hm⟩ => ⟨m, hm5, hmP, hm⟩) hP0
    by_cases hW : digitWidth I.rs ≤ 58
    swap
    · -- Guess width above `58`: the missing digit `δ₀` vanishes on all-high-ones seeds.
      obtain ⟨w, hall, hp0, hq0⟩ := hobs.highAll_one_obs_zero_zero p q
      have hw := hP0 w
      rw [hX0, hp0, hq0, missingDigit_eq_false I.toInvCircuit hle (by omega) hD0 w (hJhigh w hall),
        hall P hP5] at hw
      revert hw; cases isXL <;> decide
    obtain ⟨α, hα⟩ := missingDigit_unique I.toInvCircuit (by omega)
    have hPeq : ∀ w : u64, w.getLsbD P.val =
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) ^^ α w) := fun w => by
      rw [hP0 w, hX0, boolBin_true, hα _ hD0 w]
    -- Inputs of the gate of `Q`: atoms, `α`, `w[P]`, or the extra gate.
    have hinQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
          (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ k < rQ ∧ u = .gate k := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl (hα _ hu))
      · exact Or.inr (Or.inr (Or.inl (I.tr_gate_of_output hoP)))
      · exact absurd (hult rQ rfl) (lt_irrefl _)
      · exact Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, hult k rfl, rfl⟩))
    by_cases hex : ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ k < rQ
    swap
    · -- No extra gate below `rQ`.
      have hin' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
          BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
            (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∀ w, I.tr w u =
              boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
        intro u hult
        rcases hinQ u hult with hu | hu | hu | ⟨k, hkP, hkQ, hklt, _⟩
        · exact Or.inl hu
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr (Or.inl hu))
        · exact absurd ⟨k, hkP, hkQ, hklt⟩ hex
      exact outputFirst_narrow_impossible hobs hP5 hQ5 hPQ isXL GQ.isXor hPeq
        (Or.inl fun _ => rfl) (hin' _ GQ.lhs_lt) (hin' _ GQ.rhs_lt) hgQ
    -- The extra gate `kX` below `rQ`: it is `L` itself, or (when `L` is an observation bit) a
    -- constant, an observation gate, or a mix gate over atoms, `α`, and `w[P]`.
    obtain ⟨kX, hkXP, hkXQ, hkXlt⟩ := hex
    have hin' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
          (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∀ w, I.tr w u = I.tr w (.gate kX) := by
      intro u hult
      rcases hinQ u hult with hu | hu | hu | ⟨k, hkP, hkQ, _, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr fun w => by rw [hextra k kX hkP hkQ hkXP hkXQ]))
    refine outputFirst_narrow_impossible hobs hP5 hQ5 hPQ isXL GQ.isXor hPeq ?_
      (hin' _ GQ.lhs_lt) (hin' _ GQ.rhs_lt) hgQ
    rcases hLX with ⟨rfl, rfl⟩ | ⟨k, hkP, hkQ, hk⟩
    swap
    · exact Or.inl fun w => by rw [← hLe w, hk, hextra k kX hkP hkQ hkXP hkXQ]
    refine Or.inr ⟨rfl, rfl, ?_⟩
    cases hc : wireClass I.c (.gate kX) with
    | mk ho hg =>
      cases ho <;> cases hg
      · exact Or.inl (.const (I.tr 0#64 (.gate kX)) fun w =>
          trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64))
      · exact absurd (Finset.card_eq_zero.mp hGg0 ▸ mem_gatesOf.mpr hc) (Finset.notMem_empty kX)
      · obtain ⟨isX, p', q', hpq⟩ := hobsGate kX hc
        exact Or.inl (pred_of_pointwise
          ((SeedObsAtom.obsBit (Q := Q) (f := fun w => (I.obs w).getLsbD p'.val) p' fun _ => rfl).bin_linTerm
            (.obsBit q' fun _ => rfl) isX) hpq)
      · have hkXgt : r₀ < kX := lt_of_le_of_ne (hmin.2 (mem_gatesOf.mpr hc)) (Ne.symm hkXP)
        obtain ⟨GN⟩ := binGate_of_nonconst I.c kX (by rw [hc]; intro h'; cases h')
        have hinN : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < kX) →
            BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
              ∀ w, I.tr w u = w.getLsbD P.val := by
          intro u hult
          rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
          · exact Or.inl hu
          · exact Or.inr (Or.inl (hα _ hu))
          · exact Or.inr (Or.inr (I.tr_gate_of_output hoP))
          · exact absurd (lt_trans (hult rQ rfl) hkXlt) (lt_irrefl _)
          · exact absurd (hextra k kX hkP hkQ hkXP hkXQ ▸ hult k rfl) (lt_irrefl _)
        exact Or.inr ⟨GN.isXor, _, _, hinN _ GN.lhs_lt, hinN _ GN.rhs_lt,
          fun w => GN.trace_eq (I.env w)⟩
  · /- Case (ii): the earliest mix gate is the extra gate `N = obs[i] ∘ δ₀`, below `rP`. -/
    have hr₀lt : r₀ < rP := lt_of_le_of_ne hr₀P hr₀
    have hr₀Q : r₀ ≠ rQ := (lt_trans hr₀lt hrPQ).ne
    have hone : ∀ k, k ≠ rP → k ≠ rQ → k = r₀ := fun k hkP hkQ => hextra k r₀ hkP hkQ hr₀ hr₀Q
    obtain ⟨i, hi⟩ : ∃ i : Fin 64, G₀.lhs = .input (Fin.castAdd _ i) := by
      rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
      · exact ⟨p, hp⟩
      · exfalso
        have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
        have hk0 : k = r₀ := hone k (fun h' => by rw [h', hPmix] at hkobs; cases hkobs)
          (fun h' => by rw [h', hQmix] at hkobs; cases hkobs)
        exact lt_irrefl _ (hk0 ▸ G₀.lhs_lt k hk)
    have hN : ∀ w, I.tr w (.gate r₀) =
        boolBin G₀.isXor ((I.obs w).getLsbD i.val) (I.digit w j₀) := fun w => by
      rw [hg₀ w, hi, I.tr_obs]
    have hinP : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rP) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
          ∀ w, I.tr w u = I.tr w (.gate r₀) := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact absurd (hult rP rfl) (lt_irrefl _)
      · exact absurd (lt_trans (hult rQ rfl) hrPQ) (lt_irrefl _)
      · exact Or.inr (Or.inr fun w => by rw [hone k hkP hkQ])
    have hinQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
          (∀ w, I.tr w u = I.tr w (.gate r₀)) ∨ ∀ w, I.tr w u = w.getLsbD P.val := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inr (I.tr_gate_of_output hoP)))
      · exact absurd (hult rQ rfl) (lt_irrefl _)
      · exact Or.inr (Or.inr (Or.inl fun w => by rw [hone k hkP hkQ]))
    by_cases hW : digitWidth I.rs ≤ 58
    · obtain ⟨α, hα⟩ := missingDigit_unique I.toInvCircuit (by omega)
      exact mixFirst_narrow_impossible hobs hP5 hQ5 hPQ G₀.isXor GP.isXor GQ.isXor
        (hδ₀.imp_left (hα _)) hN
        ((hinP _ GP.lhs_lt).imp_right (Or.imp_left (hα _)))
        ((hinP _ GP.rhs_lt).imp_right (Or.imp_left (hα _))) hgP
        ((hinQ _ GQ.lhs_lt).imp_right (Or.imp_left (hα _)))
        ((hinQ _ GQ.rhs_lt).imp_right (Or.imp_left (hα _))) hgQ
    · have hD : ∀ d, missingDigit I.toInvCircuit d → ∀ w : u64,
          (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → d w = false :=
        fun d hd w hall => missingDigit_eq_false I.toInvCircuit hle (by omega) hd w (hJhigh w hall)
      obtain ⟨d, m, hd, -, hmP, hmQ, hPd⟩ := wideGate_eq_digit_xor_seed hobs hP5 (E := Q) _ hD
        G₀.isXor GP.isXor (hδ₀.imp_right fun ⟨m₀, h5, hP, _, h⟩ => ⟨m₀, h5, hP, h⟩) hN
        (hinP _ GP.lhs_lt) (hinP _ GP.rhs_lt) hgP
      -- For the gate of `Q`, the atoms and `w[P]` are atoms away from `Q`.
      have hretQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
          BaseAtom I.obs Q Q (fun w => I.tr w u) ∨
            missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
            ∀ w, I.tr w u = I.tr w (.gate r₀) := fun u hult => by
        rcases hinQ u hult with hu | hu | hu | hu
        · exact Or.inl hu.retarget
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hu)
        · exact Or.inl (pred_of_pointwise (BaseAtom.seed P hP5 hPQ hPQ fun _ => rfl) hu)
      obtain ⟨d', m', hd', -, hm'Q, -, hQd⟩ := wideGate_eq_digit_xor_seed hobs hQ5 (E := Q) _ hD
        G₀.isXor GQ.isXor (hδ₀.imp_right fun ⟨m₀, h5, _, hQ, h⟩ => ⟨m₀, h5, hQ, h⟩) hN
        (hretQ _ GQ.lhs_lt) (hretQ _ GQ.rhs_lt) hgQ
      refine digitXorSeed_pair_impossible hPQ hmP hmQ hm'Q hPd hQd
        ((missingDigit_pair I.toInvCircuit hle hd hd').imp_right fun hF w hw =>
          hF w fun j hj => ?_)
      obtain ⟨m'', _, hm''P, hm''Q, hm''⟩ := hJw j hj
      rw [hm'' w, hw m'' hm''P hm''Q]

/-- The OneSlack case with `O_o = 5` and no guess gate. The two mix outputs are gates. Order them by
gate index and apply `oneSlack_obs5_ordered_impossible`. -/
lemma oneSlack_obs5_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo5 : (outputsOf I.c .obs).card = 5)
    (hGg0 : (gatesOf I.c .guess).card = 0) : False := by
  have hcount := h.obs_add_mix
  obtain ⟨P, Q, hPQ, hPQeq⟩ := Finset.card_eq_two.mp (by omega : (outputsOf I.c .mix).card = 2)
  obtain ⟨rP, hrP, hoP⟩ := S_mix_output_is_gate I.c P
    (by rw [hPQeq]; exact Finset.mem_insert_self P _)
  obtain ⟨rQ, hrQ, hoQ⟩ := S_mix_output_is_gate I.c Q
    (by rw [hPQeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
  have hr : rP ≠ rQ := fun h' => hPQ (I.outputs_injective (by rw [hoP, hoQ, h']))
  rcases lt_or_gt_of_ne hr with hlt | hlt
  · exact oneSlack_obs5_ordered_impossible I h hM57 hSo5 hGg0 hPQ hoP hoQ
      (mem_gatesOf.mp hrP) (mem_gatesOf.mp hrQ) hlt
  · exact oneSlack_obs5_ordered_impossible I h hM57 hSo5 hGg0 hPQ.symm hoQ hoP
      (mem_gatesOf.mp hrQ) (mem_gatesOf.mp hrP) hlt

/-- `OneSlack` subcase `O_o = 5`, `G_g = 0` (`O_m = 2`). -/
lemma oneSlack_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hcount := h.obs_add_mix
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hM57 : (outputsOf I.c .guess).card = 57 := by omega
  by_cases hSo4 : (outputsOf I.c .obs).card = 4
  · exact oneSlack_obs4_impossible I h hM57 hSo4
  · by_cases hGg1 : (gatesOf I.c .guess).card = 1
    · exact oneSlack_guessGate_impossible I h hM57 hGg1
    · exact oneSlack_obs5_impossible I h hM57 (by omega) (by omega)

/-- No decoder with at most three gates inverts an observation map with `EvenParityObsProps`
using at most `2 ^ 58` guesses: every circuit falls into one of the three slack cases, and each is
impossible. -/
theorem evenParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : EvenParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : EvenParityInv := {
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
    hobs := hobs
    hsize := hsize
    hle := hrs ▸ hNle
  }
  rcases classify_circuit I with h | h | h
  · exact covered_impossible I h
  · exact oneSlack_impossible I h
  · exact twoSlack_impossible I h

end Example_1_1

public theorem example_1_1 : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  Example_1_1.evenParity_3_2pow58_impossible (decorationObs 1 1)
    Example_1_1.decorationSeed11_empirical_props
