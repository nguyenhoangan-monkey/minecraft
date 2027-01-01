module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Minecraft.Xoroshiro.Definition
import Mathlib.Data.Finset.Card
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Cslib.Circuits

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

lemma two_pow_sub_one_mul {c t : ℕ} (ht : t ≤ c) :
    (2 ^ t - 1) * 2 ^ (c - t) = 2 ^ c - 2 ^ (c - t) := by
  rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_sub_cancel' ht]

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
  rw [← two_pow_sub_one_mul ht]
  exact (Nat.mul_le_mul_right _ hq).trans (Nat.div_mul_le_self d (2 ^ (c - t)))

def headPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin c) :=
  Finset.univ.filter fun i => Fin.castAdd W i ∈ J

def tailPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin W) :=
  Finset.univ.filter fun j => Fin.natAdd c j ∈ J

lemma mem_headPart {c W : ℕ} {J : Finset (Fin (c + W))} {i : Fin c} :
    i ∈ headPart J ↔ Fin.castAdd W i ∈ J := by simp [headPart]

lemma mem_tailPart {c W : ℕ} {J : Finset (Fin (c + W))} {j : Fin W} :
    j ∈ tailPart J ↔ Fin.natAdd c j ∈ J := by simp [tailPart]

lemma card_fin_add_split {a b : ℕ} (J : Finset (Fin (a + b))) :
    J.card = (headPart J).card + (tailPart J).card := by
  rw [headPart, tailPart, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_add (fun x => if x ∈ J then 1 else 0), ← Finset.card_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma headPart_free {c W : ℕ} {J E : Finset (Fin (c + W))} (hEJ : ∀ e ∈ E, e ∉ J) :
    ∀ i ∈ headPart E, i ∉ headPart J := fun _ hi hiJ =>
  hEJ _ (mem_headPart.mp hi) (mem_headPart.mp hiJ)

lemma tailPart_free {c W : ℕ} {J E : Finset (Fin (c + W))} (hEJ : ∀ e ∈ E, e ∉ J) :
    ∀ j ∈ tailPart E, j ∉ tailPart J := fun _ hj hjJ =>
  hEJ _ (mem_tailPart.mp hj) (mem_tailPart.mp hjJ)

lemma card_digitBits_nil (E : Finset (Fin (digitWidth []))) : E.card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)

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

lemma head_digit_lt (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    0 < rs.prod ∧ g.val / rs.prod < r := by
  have hg : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
  have hP : 0 < rs.prod := Nat.pos_of_ne_zero fun h => by simp [h] at hg
  exact ⟨hP, (Nat.div_lt_iff_lt_mul hP).mpr hg⟩

lemma pow_card_le_of_testBit {r d : ℕ} (H : Finset (Fin (Nat.clog 2 r))) (hd : d < r)
    (hH : ∀ i ∈ H, d.testBit i.val = true) :
    2 ^ H.card ≤ r ∧ (H.card < Nat.clog 2 r → 2 ^ H.card < r) := by
  have hlt : H.card < Nat.clog 2 r → 2 ^ H.card < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
  refine ⟨?_, hlt⟩
  rcases (Finset.card_le_univ H).lt_or_eq with h | h
  · exact (hlt (by simpa using h)).le
  · rw [Fintype.card_fin] at h
    have htop := testBit_top_ge le_rfl fun i _ =>
      hH i (Finset.eq_univ_of_card H (by rw [h, Fintype.card_fin]) ▸ Finset.mem_univ i)
    rw [Nat.sub_self, pow_zero] at htop
    rw [h]; omega

lemma pow_add_bound {r P h M c W : ℕ} (hh1 : 2 ^ h ≤ r) (hh2 : h < c → 2 ^ h < r)
    (ht1 : 2 ^ M ≤ P) (ht2 : M < W → 2 ^ M < P) :
    2 ^ (h + M) ≤ r * P ∧ (h + M < c + W → 2 ^ (h + M) < r * P) := by
  rw [pow_add]
  refine ⟨Nat.mul_le_mul hh1 ht1, fun hlt => ?_⟩
  rcases Nat.lt_or_ge h c with hc | hc
  · exact Nat.mul_lt_mul_of_lt_of_le (hh2 hc) ht1 (lt_of_lt_of_le (Nat.two_pow_pos M) ht1)
  · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by omega)) (lt_of_lt_of_le (Nat.two_pow_pos h) hh1)

lemma digitBits_cons_head (r : ℕ) (rs : List ℕ) (J : Finset (Fin (Nat.clog 2 r + digitWidth rs)))
    (g : Fin (r :: rs).prod) (hg : ∀ j ∈ J, digitBits (r :: rs) g j = true) :
    0 < rs.prod ∧ g.val / rs.prod < r ∧ J.card = (headPart J).card + (tailPart J).card ∧
    (∀ i ∈ headPart J, (g.val / rs.prod).testBit i.val = true) ∧
    (∀ j ∈ tailPart J, digitBits rs (Fin.modNat (m := r) g) j = true) ∧
    2 ^ (headPart J).card ≤ r ∧ ((headPart J).card < Nat.clog 2 r → 2 ^ (headPart J).card < r) := by
  obtain ⟨hP, hd⟩ := head_digit_lt r rs g
  have hghead : ∀ i ∈ headPart J, (g.val / rs.prod).testBit i.val = true := fun i hi =>
    (digitBits_cons_castAdd r rs g i).symm.trans (hg _ (mem_headPart.mp hi))
  exact ⟨hP, hd, card_fin_add_split J, hghead, fun j hj =>
    (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (mem_tailPart.mp hj)),
    pow_card_le_of_testBit _ hd hghead⟩

lemma digitBits_allTrue_bound (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    2 ^ J.card ≤ rs.prod ∧ (J.card < digitWidth rs → 2 ^ J.card < rs.prod) := by
  induction rs with
  | nil =>
    rw [card_digitBits_nil J]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    obtain ⟨-, -, hJsplit, -, hgtail, hh1, hh2⟩ := digitBits_cons_head r rs J g hg
    obtain ⟨ht1, ht2⟩ := ih (tailPart J) _ hgtail
    exact hJsplit ▸ pow_add_bound hh1 hh2 ht1 ht2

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
    let c := Nat.clog 2 r
    let J' : Finset (Fin (c + digitWidth rs)) := J
    obtain ⟨-, -, hJsplit, -, hgtail, hh1, hh2⟩ := digitBits_cons_head r rs J' g hg
    revert he
    refine Fin.addCases (fun a₀ ha₀ => ?_) (fun e' he' => ?_) e
    · obtain ⟨ht1, ht2⟩ := digitBits_allTrue_bound rs (tailPart J') _ hgtail
      exact ⟨r, a₀, headPart J', ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩,
        rs.prod, (tailPart J').card, digitWidth rs,
        fun h => ha₀ (mem_headPart.mp h), List.prod_cons, rfl, hJsplit,
        fun _ => mem_headPart.symm, rfl,
        fun g' => ⟨_, (head_digit_lt r rs g').2, digitBits_cons_castAdd r rs g'⟩, ht1, ht2⟩
    · obtain ⟨r₁, a₀, J₁, emb', P'', M'', W'', ha₀, hprod', hW', hJ', hembJ, hemba, hdig',
        hP''1, hP''2⟩ := ih (tailPart J') (Fin.modNat (m := r) g) hgtail e'
          fun h => he' (mem_tailPart.mp h)
      obtain ⟨hpow1, hpow2⟩ := pow_add_bound hh1 hh2 hP''1 hP''2
      refine ⟨r₁, a₀, J₁, emb'.trans ⟨Fin.natAdd c, Fin.natAdd_injective _ _⟩, r * P'',
        (headPart J').card + M'', c + W'',
        ha₀, by rw [List.prod_cons, hprod']; ring,
        by show c + digitWidth rs = _; rw [hW']; omega,
        by change J'.card = _; omega, fun i => by
          change Fin.natAdd c (emb' i) ∈ J' ↔ i ∈ J₁
          rw [← mem_tailPart, hembJ i],
        by change Fin.natAdd c (emb' a₀) = _; rw [hemba],
        fun g' => ?_, hpow1, hpow2⟩
      obtain ⟨d, hd, hdig⟩ := hdig' (Fin.modNat (m := r) g')
      exact ⟨d, hd, fun i => (digitBits_cons_natAdd r rs g' (emb' i)).trans (hdig i)⟩

lemma two_pow_add_mod_le {d i : ℕ} (hi : d.testBit i = true) : 2 ^ i + d % 2 ^ i ≤ d := by
  have hq : 0 < d / 2 ^ i := Nat.div_pos (Nat.ge_two_pow_of_testBit hi) (Nat.two_pow_pos i)
  have := Nat.le_mul_of_pos_right (2 ^ i) hq
  have := Nat.div_add_mod d (2 ^ i)
  omega

lemma testBit_mod_two_pow_of_lt {d i j : ℕ} (hji : j < i) (hj : d.testBit j = true) :
    (d % 2 ^ i).testBit j = true := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hji, Bool.true_and, hj]

lemma two_pow_add_two_pow_le {d i j : ℕ} (hji : j < i) (hi : d.testBit i = true)
    (hj : d.testBit j = true) : 2 ^ i + 2 ^ j ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 := Nat.ge_two_pow_of_testBit (testBit_mod_two_pow_of_lt hji hj)
  omega

lemma two_pow_add_two_pow_add_two_pow_le {d i j k : ℕ} (hji : j < i) (hkj : k < j)
    (hi : d.testBit i = true) (hj : d.testBit j = true) (hk : d.testBit k = true) :
    2 ^ i + 2 ^ j + 2 ^ k ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 := two_pow_add_two_pow_le hkj (testBit_mod_two_pow_of_lt hji hj)
    (testBit_mod_two_pow_of_lt (hkj.trans hji) hk)
  omega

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
    by rw [Finset.card_erase_of_mem ha₀Top, hTop_card],
    fun d hd hK => Bool.eq_false_iff.mpr fun hbit => ?_⟩
  have hge := testBit_top_ge ht fun i hi => by
    by_cases hia : i = a₀
    · subst hia; exact hbit
    · exact hK i (Finset.mem_erase.mpr ⟨hia, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  omega

lemma testBit_single_forcing {r c t d₀ : ℕ} (a₀ : Fin c) (ht : 1 ≤ t)
    (hb : r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ (c - 1)) (hd₀ : d₀ < r)
    (hd₀J : ∀ i : Fin c, i ≠ a₀ → d₀.testBit i.val = true) :
    ∃ K : Finset (Fin c), a₀ ∉ K ∧ K.card ≤ t - 1 ∧
      ∀ d < r, (∀ i ∈ K, d.testBit i.val = true) → d.testBit a₀.val = false := by
  have hc1 : 1 ≤ c := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  by_cases htc : t ≤ c
  · refine testBit_top_forcing a₀ htc ?_ hd₀ hd₀J
    rw [← two_pow_sub_one_mul htc]
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ (t - 1)) ?_ (Nat.two_pow_pos _)
    calc r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ (c - 1) := hb
      _ = (2 ^ t - 1) * 2 ^ (c - t) * 2 ^ (t - 1) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
  · have hrc : r ≤ 2 ^ c - 2 ^ (c - c) := by
      rw [Nat.sub_self, pow_zero]
      refine Nat.le_sub_one_of_lt (Nat.lt_of_mul_lt_mul_right (a := 2 ^ (t - 1)) ?_)
      calc r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ (c - 1) := hb
        _ < 2 ^ t * 2 ^ (c - 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos t) Nat.one_pos)
            (Nat.two_pow_pos _)
        _ = 2 ^ c * 2 ^ (t - 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
    obtain ⟨K, hK, hKc, hF⟩ := testBit_top_forcing a₀ le_rfl hrc hd₀ hd₀J
    exact ⟨K, hK, by omega, hF⟩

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
  have hts : ∀ d < r, d.testBit top.val = true → d.testBit sec.val = true → False := fun d hd ht hs => by
    have := two_pow_add_two_pow_le (by simp only [top, sec]; omega) ht hs
    simp only [top, sec] at this; omega
  have htf : ∀ d < r, d.testBit top.val = true → d.testBit thr.val = true →
      d.testBit fou.val = true → False := fun d hd ht h3' h4' => by
    have := two_pow_add_two_pow_add_two_pow_le (by simp only [top, thr]; omega)
      (by simp only [thr, fou]; omega) ht h3' h4'
    simp only [top, thr, fou] at this; omega
  by_cases htop : top = a₀ ∨ top = a₁
  · by_cases hsec : sec = a₀ ∨ sec = a₁
    · have hv : c - 2 ≤ a₀.val ∧ c - 2 ≤ a₁.val := by
        have hv01 : a₀.val ≠ a₁.val := fun h => h01 (Fin.ext h)
        have ht' : c - 1 = a₀.val ∨ c - 1 = a₁.val := htop.imp (congrArg Fin.val) (congrArg Fin.val)
        have hs' : c - 2 = a₀.val ∨ c - 2 = a₁.val := hsec.imp (congrArg Fin.val) (congrArg Fin.val)
        have := a₀.isLt; have := a₁.isLt
        omega
      have hlow : ∀ i : Fin c, i.val < c - 2 → i ≠ a₀ ∧ i ≠ a₁ := fun i hi =>
        ⟨fun e => by rw [e] at hi; omega, fun e => by rw [e] at hi; omega⟩
      refine ⟨{thr, fou}, Finset.card_le_two, fun i hi => ?_, top, htop, fun d hd hK =>
        Bool.eq_false_iff.mpr fun hbit => htf d hd hbit (hK thr (Finset.mem_insert_self _ _))
          (hK fou (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hlow thr (by simp only [thr]; omega)
      · rw [Finset.mem_singleton.mp hi]; exact hlow fou (by simp only [fou]; omega)
    · push Not at hsec
      exact ⟨{sec}, by simp, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hsec,
        top, htop, fun d hd hK =>
          Bool.eq_false_iff.mpr fun hbit => hts d hd hbit (hK sec (Finset.mem_singleton_self _))⟩
  · push Not at htop
    have hsec : sec = a₀ ∨ sec = a₁ := by
      by_contra hs
      push Not at hs
      exact hts d₀ hd₀ (hd₀J top htop.1 htop.2) (hd₀J sec hs.1 hs.2)
    exact ⟨{top}, by simp, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact htop,
      sec, hsec, fun d hd hK =>
        Bool.eq_false_iff.mpr fun hbit => hts d hd (hK top (Finset.mem_singleton_self _)) hbit⟩

def Forces (rs : List ℕ) (K : Finset (Fin (digitWidth rs)))
    (e : Fin (digitWidth rs)) : Prop :=
  ∀ g : Fin rs.prod, (∀ u ∈ K, digitBits rs g u = true) → digitBits rs g e = false

lemma forces_lift_head {r : ℕ} {rs : List ℕ} {J E : Finset (Fin (Nat.clog 2 r + digitWidth rs))}
    {k : ℕ} {K₀ : Finset (Fin (Nat.clog 2 r))} {e : Fin (Nat.clog 2 r)} (hK : K₀ ⊆ headPart J)
    (hKc : K₀.card ≤ k) (he : e ∈ headPart E)
    (hF : ∀ d < r, (∀ i ∈ K₀, d.testBit i.val = true) → d.testBit e.val = false) :
    ∃ K ⊆ J, K.card ≤ k ∧ ∃ e ∈ E, Forces (r :: rs) K e := by
  refine ⟨K₀.map ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩, fun u hu => ?_,
    (Finset.card_map _).trans_le hKc, _, mem_headPart.mp he, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    exact mem_headPart.mp (hK hi)
  · rw [digitBits_cons_castAdd]
    exact hF _ (head_digit_lt r rs g).2 fun i hi =>
      (digitBits_cons_castAdd r rs g i).symm.trans (hg _ (Finset.mem_map_of_mem _ hi))

lemma forces_lift_tail {r : ℕ} {rs : List ℕ} {J E : Finset (Fin (Nat.clog 2 r + digitWidth rs))}
    {k : ℕ} {K₀ : Finset (Fin (digitWidth rs))} {e : Fin (digitWidth rs)} (hK : K₀ ⊆ tailPart J)
    (hKc : K₀.card ≤ k) (he : e ∈ tailPart E) (hF : Forces rs K₀ e) :
    ∃ K ⊆ J, K.card ≤ k ∧ ∃ e ∈ E, Forces (r :: rs) K e := by
  refine ⟨K₀.map ⟨Fin.natAdd (Nat.clog 2 r), Fin.natAdd_injective _ _⟩, fun u hu => ?_,
    (Finset.card_map _).trans_le hKc, _, mem_tailPart.mp he, fun g hg => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    exact mem_tailPart.mp (hK hj)
  · rw [digitBits_cons_natAdd]
    exact hF _ fun j hj => (digitBits_cons_natAdd r rs g j).symm.trans
      (hg _ (Finset.mem_map_of_mem _ hj))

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
  have key : r * 2 ^ (t - 1) ≤ (2 ^ t - 1) * 2 ^ J₁.card := by
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ M') ?_ (Nat.two_pow_pos _)
    calc r * 2 ^ (t - 1) * 2 ^ M' ≤ r * 2 ^ (t - 1) * P' := Nat.mul_le_mul_left _ hP'1
      _ = rs.prod * 2 ^ (t - 1) := by rw [hprod]; ring
      _ ≤ (2 ^ t - 1) * 2 ^ J.card := hle
      _ = (2 ^ t - 1) * 2 ^ J₁.card * 2 ^ M' := by rw [hJcard, pow_add, mul_assoc]
  have hsub : J₁ ⊆ Finset.univ.erase a₀ := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩
  have herase : (Finset.univ.erase a₀).card = c - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have hJ₁_eq : J₁.card = c - 1 := by
    refine le_antisymm (herase ▸ Finset.card_le_card hsub) (Nat.not_lt.mp fun hlt => ?_)
    have h1 : 2 * 2 ^ J₁.card ≤ 2 ^ (c - 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two hlt
    have h2 : 2 ^ t - 1 < 2 * 2 ^ (t - 1) := by
      have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
      have := Nat.two_pow_pos t
      omega
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos J₁.card)
    have := Nat.mul_le_mul_left (2 ^ (t - 1)) h1
    have := Nat.mul_lt_mul_of_pos_left hr (Nat.two_pow_pos (t - 1))
    linarith
  have hJ₁_all : ∀ i : Fin c, i ≠ a₀ → i ∈ J₁ := fun i hi =>
    Finset.eq_of_subset_of_card_le hsub (by omega) ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  obtain ⟨d₀, hd₀, hd₀g⟩ := hdig g₀
  obtain ⟨K₀, ha₀K, hK₀c, hF⟩ := testBit_single_forcing a₀ ht (hJ₁_eq ▸ key) hd₀ fun i hi => by
    rw [← hd₀g i]; exact hg₀ _ ((hembJ i).mpr (hJ₁_all i hi))
  refine ⟨K₀.map emb, fun u hu => ?_, by rw [Finset.card_map]; exact hK₀c, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    exact (hembJ i).mpr (hJ₁_all i fun h => ha₀K (h ▸ hi))
  · obtain ⟨d, hd, hdg⟩ := hdig g
    rw [← hemba, hdg a₀]
    exact hF d hd fun i hi => by rw [← hdg i]; exact hg _ (Finset.mem_map_of_mem _ hi)

lemma head_gt_of_missing {r h m : ℕ} (hm : h + m ≤ Nat.clog 2 r) (hm1 : 1 ≤ m) :
    2 ^ (m - 1) * 2 ^ h < r := by
  have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  calc 2 ^ (m - 1) * 2 ^ h = 2 ^ (m - 1 + h) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (Nat.clog 2 r - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ < r := hr

lemma head_missing_lt {r P h T m : ℕ} (hm : h + m ≤ Nat.clog 2 r) (hm1 : 1 ≤ m)
    (hT : 2 ^ T ≤ P) : 2 ^ (m - 1) * (2 ^ h * 2 ^ T) < r * P := by
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le (head_gt_of_missing hm hm1) hT
    (lt_of_lt_of_le (Nat.two_pow_pos T) hT)

lemma digitBits_pair_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 2) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : rs.prod ≤ 2 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 1 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    change (r :: rs).prod ≤ 2 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 2 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 1 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -⟩ := digitBits_cons_head r rs J g₀ hg₀
    have htail1 := (digitBits_allTrue_bound rs _ _ hgtail).1
    have hEsplit := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 by omega)
      with h0 | h1 | h2
    · have hle' : rs.prod ≤ 2 * 2 ^ (tailPart J).card := by
        refine Nat.le_of_mul_le_mul_left (c := 2 ^ (headPart J).card) ?_ (Nat.two_pow_pos _)
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      exact forces_lift_tail hK₀ hK₀c he hF
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (tailPart E).card = 1 by omega)
      have haE : a ∈ headPart E := ha ▸ Finset.mem_singleton_self a
      have htE : t ∈ tailPart E := ht ▸ Finset.mem_singleton_self t
      have hJh : (headPart J).card = Nat.clog 2 r - 1 := by
        by_contra hne
        have := head_missing_lt (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
          htail1
        omega
      have hall : ∀ i, i ≠ a → i ∈ headPart J := fun i hi =>
        mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i (by rw [ha]; simpa using hi)
      by_cases h4 : r * 2 ≤ 3 * 2 ^ (Nat.clog 2 r - 1)
      · obtain ⟨K₀, haK, hK₀c, hF⟩ := testBit_single_forcing (t := 2) a (by norm_num)
          (by norm_num; omega) hd₀ fun i hi => hghead i (hall i hi)
        exact forces_lift_head (fun i hi => hall i fun h => haK (h ▸ hi)) hK₀c haE hF
      · have h3 : 3 * rs.prod < 4 * 2 ^ (tailPart J).card := by
          rw [hJh] at hle
          refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (Nat.clog 2 r - 1)) ?_
          nlinarith [Nat.mul_lt_mul_of_pos_right (show 3 * 2 ^ (Nat.clog 2 r - 1) < 2 * r by omega) hP]
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 2
          (by norm_num) (by norm_num; omega) t (tailPart_free hEJ t htE)
        exact forces_lift_tail hK₀ hK₀c htE hF
    · have := head_missing_lt (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        htail1
      omega

lemma digitBits_two_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 2) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : 7 * rs.prod < 16 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 2 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    change 7 * (r :: rs).prod < 16 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 2 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 2 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -⟩ := digitBits_cons_head r rs J g₀ hg₀
    have htail1 := (digitBits_allTrue_bound rs _ _ hgtail).1
    have hEsplit := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    have hTpos := Nat.two_pow_pos (tailPart J).card
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 by omega)
      with h0 | h1 | h2
    · have hle' : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
        refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      exact forces_lift_tail hK₀ hK₀c he hF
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
          exact forces_lift_head (fun i hi => hall i fun h => haK (h ▸ hi)) (by omega) haE hF
        · have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
            rw [hJh] at hle
            by_contra hcon
            have hm := Nat.mul_lt_mul'' (show 7 * 2 ^ (Nat.clog 2 r - 1) < 4 * r by omega)
              (show 7 * 2 ^ (tailPart J).card < 4 * rs.prod by omega)
            nlinarith [Nat.mul_pos (Nat.two_pow_pos (Nat.clog 2 r - 1)) hTpos]
          obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
            (by norm_num) (by norm_num; omega) t hfree
          exact forces_lift_tail hK₀ hK₀c htE hF
      · have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h2r
        have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
          have : 14 * rs.prod < 16 * 2 ^ (tailPart J).card := by
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right h2r hP]
          omega
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
          (by norm_num) (by norm_num; omega) t hfree
        exact forces_lift_tail hK₀ hK₀c htE hF
    · obtain ⟨a₀, a₁, h01, ha⟩ := Finset.card_eq_two.mp h2
      have hJh : (headPart J).card = Nat.clog 2 r - 2 := by
        by_contra hne
        have := head_missing_lt (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
          htail1
        omega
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
      exact forces_lift_head (fun i hi => hall i (hK₀a i hi).1 (hK₀a i hi).2) hK₀c
        (by rw [ha]; rcases he with rfl | rfl <;> simp) hF

lemma digitBits_three_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g₀ : Fin rs.prod) (hg₀ : ∀ j ∈ J, digitBits rs g₀ j = true)
    (E : Finset (Fin (digitWidth rs))) (hE : E.card = 3) (hEJ : ∀ e ∈ E, e ∉ J)
    (hle : rs.prod ≤ 4 * 2 ^ J.card) :
    ∃ K ⊆ J, K.card ≤ 2 ∧ ∃ e ∈ E, Forces rs K e := by
  induction rs with
  | nil => exact absurd hE (by rw [card_digitBits_nil]; omega)
  | cons r rs ih =>
    change (r :: rs).prod ≤ 4 * 2 ^ Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) J at hle
    change Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E = 3 at hE
    change ∃ K : Finset (Fin (Nat.clog 2 r + digitWidth rs)), K ⊆ J ∧ K.card ≤ 2 ∧
      ∃ e ∈ E, Forces (r :: rs) K e
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -⟩ := digitBits_cons_head r rs J g₀ hg₀
    have htail1 := (digitBits_allTrue_bound rs _ _ hgtail).1
    have hEsplit := card_fin_add_split E
    have hmiss := card_add_card_le_of_disjoint _ _ (headPart_free hEJ)
    rw [List.prod_cons, hJsplit, pow_add] at hle
    have hHpos := Nat.two_pow_pos (headPart J).card
    rcases (show (headPart E).card = 0 ∨ (headPart E).card = 1 ∨ (headPart E).card = 2 ∨
        (headPart E).card = 3 by omega) with h0 | h1 | h2 | h3
    · have hle' : rs.prod ≤ 4 * 2 ^ (tailPart J).card := by
        refine Nat.le_of_mul_le_mul_left (c := 2 ^ (headPart J).card) ?_ hHpos
        nlinarith [Nat.mul_le_mul_right rs.prod hhead_le]
      obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ :=
        ih (tailPart J) _ hgtail (tailPart E) (by omega) (tailPart_free hEJ) hle'
      exact forces_lift_tail hK₀ hK₀c he hF
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have haE : a ∈ headPart E := ha ▸ Finset.mem_singleton_self a
      have hEt : (tailPart E).card = 2 := by omega
      by_cases hJh : (headPart J).card = Nat.clog 2 r - 1
      · have hall : ∀ i, i ≠ a → i ∈ headPart J := fun i hi =>
          mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i (by rw [ha]; simpa using hi)
        by_cases hR1 : r * 4 ≤ 7 * 2 ^ (Nat.clog 2 r - 1)
        · obtain ⟨K₀, haK, hK₀c, hF⟩ := testBit_single_forcing (t := 3) a (by norm_num)
            (by norm_num; omega) hd₀ fun i hi => hghead i (hall i hi)
          exact forces_lift_head (fun i hi => hall i fun h => haK (h ▸ hi)) (by omega) haE hF
        · have h7 : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
            rw [hJh] at hle
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (Nat.clog 2 r - 1)) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right
              (show 7 * 2 ^ (Nat.clog 2 r - 1) < 4 * r by omega) hP]
          obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ := digitBits_two_forcing rs (tailPart J) _ hgtail
            (tailPart E) hEt (tailPart_free hEJ) h7
          exact forces_lift_tail hK₀ hK₀c he hF
      · have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
        norm_num at h2r
        have h7 : 7 * rs.prod < 16 * 2 ^ (tailPart J).card := by
          have : 2 * rs.prod < 4 * 2 ^ (tailPart J).card := by
            refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (headPart J).card) ?_
            nlinarith [Nat.mul_lt_mul_of_pos_right h2r hP]
          omega
        obtain ⟨K₀, hK₀, hK₀c, e, he, hF⟩ := digitBits_two_forcing rs (tailPart J) _ hgtail
          (tailPart E) hEt (tailPart_free hEJ) h7
        exact forces_lift_tail hK₀ hK₀c he hF
    · obtain ⟨a₀, a₁, h01, ha⟩ := Finset.card_eq_two.mp h2
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (tailPart E).card = 1 by omega)
      have htE : t ∈ tailPart E := ht ▸ Finset.mem_singleton_self t
      have hJh : (headPart J).card = Nat.clog 2 r - 2 := by
        by_contra hne
        have := head_missing_lt (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
          htail1
        omega
      have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have h2c : 2 ^ Nat.clog 2 r = 4 * 2 ^ (Nat.clog 2 r - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      have hall : ∀ i, i ≠ a₀ → i ≠ a₁ → i ∈ headPart J := fun i h0' h1' =>
        mem_of_card_add_card_eq _ _ (headPart_free hEJ) (by omega) i
          (by rw [ha]; simp [h0', h1'])
      by_cases hb : 7 * r < 4 * 2 ^ Nat.clog 2 r
      · obtain ⟨K₀, hK₀c, hK₀a, e, he, hF⟩ := testBit_two_missing_forcing a₀ a₁ h01 hr hb hd₀
          fun i h0' h1' => hghead i (hall i h0' h1')
        exact forces_lift_head (fun i hi => hall i (hK₀a i hi).1 (hK₀a i hi).2) hK₀c
          (by rw [ha]; rcases he with rfl | rfl <;> simp) hF
      · have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
          rw [hJh] at hle
          refine Nat.le_of_mul_le_mul_left (c := 4 * 2 ^ (Nat.clog 2 r - 2)) ?_ (by positivity)
          nlinarith [Nat.mul_le_mul_right rs.prod (show 4 * 2 ^ Nat.clog 2 r ≤ 7 * r by omega)]
        obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
          (by norm_num) (by norm_num; omega) t (tailPart_free hEJ t htE)
        exact forces_lift_tail hK₀ (by omega) htE hF
    · have := head_missing_lt (m := 3) (h := (headPart J).card) (r := r) (by omega) (by omega)
        htail1
      omega

def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor
  · exact Bool.and_comm x y
  · exact Bool.xor_comm x y

lemma pred_of_pointwise {p : (u64 → Bool) → Prop} {f g : u64 → Bool} (hf : p f)
    (h : ∀ w, g w = f w) : p g := by
  rwa [show g = f from funext h]

lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.ext_iff, eq_comm]

lemma twoPow_getLsbD_self {w : ℕ} (k : Fin w) :
    (BitVec.twoPow w k.val).getLsbD k.val = true := by
  rw [twoPow_getLsbD, decide_eq_true rfl]

lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b)
    (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hab, decide_eq_false hmb] at h'
  cases isXor <;> exact Bool.noConfusion h'

lemma highBit_ne_of_flip_invariant {w : ℕ} {b : Fin w} (f : BitVec w → Bool)
    (hf : f 0#w = f (BitVec.twoPow w b.val)) : ¬ ∀ x : BitVec w, x.getLsbD b.val = f x := by
  intro h
  have h0 := h 0#w
  have h1 := h (BitVec.twoPow w b.val)
  rw [BitVec.getLsbD_zero] at h0
  rw [twoPow_getLsbD_self] at h1
  exact Bool.noConfusion (h0.trans (hf.trans h1.symm))

lemma not_const_highBit {w : ℕ} (k : Fin w) (b : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD k.val = b :=
  highBit_ne_of_flip_invariant (fun _ => b) rfl

lemma highBit_ne_boolBin_bit_const {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (isXor c : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD m.val) c :=
  highBit_ne_of_flip_invariant _ (by
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_eq_false hmb])

lemma const_ne_xor_bits {w : ℕ} {a m : Fin w} (ham : a ≠ m) (c : Bool) :
    ¬ ∀ x : BitVec w, c = (x.getLsbD a.val ^^ x.getLsbD m.val) := fun h =>
  highBit_ne_boolBin_bit_const ham.symm true c fun x => by
    rw [boolBin_true, h x]
    exact (by decide : ∀ p q : Bool, p = (q ^^ (p ^^ q))) _ _

def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

def pinSeed (S : Finset (Fin 64)) : u64 :=
  BitVec.ofFnLE fun i => decide (i ∈ S)

lemma pinSeed_getLsbD (S : Finset (Fin 64)) (p : Fin 64) :
    (pinSeed S).getLsbD p.val = decide (p ∈ S) := by
  simp [pinSeed]

lemma pinSeed_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∈ S) :
    (pinSeed S).getLsbD p.val = true := by
  rw [pinSeed_getLsbD, decide_eq_true h]

lemma pinSeed_not_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∉ S) :
    (pinSeed S).getLsbD p.val = false := by
  rw [pinSeed_getLsbD, decide_eq_false h]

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

@[ext]
structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

abbrev WireClass.const : WireClass := ⟨false, false⟩
abbrev WireClass.obs : WireClass := ⟨true, false⟩
abbrev WireClass.guess : WireClass := ⟨false, true⟩
abbrev WireClass.mix : WireClass := ⟨true, true⟩

def WireClass.join (a b : WireClass) : WireClass :=
  ⟨a.hasObs || b.hasObs, a.hasGuess || b.hasGuess⟩

def WireClass.ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass :=
  ⟨decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val)⟩

lemma WireClass.hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := decide_eq_true_iff

lemma WireClass.hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := decide_eq_true_iff

lemma WireClass.ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  ext <;> simp [join, ofSupport, Finset.mem_union, or_and_right, exists_or]

lemma WireClass.ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := by
  simp only [WireClass.ext_iff, ofSupport, decide_eq_false_iff_not, not_exists, not_and, not_lt,
    Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h i hi => absurd (h.2 i hi) (by have := h.1 i hi; omega),
    fun h => ⟨fun i hi => absurd hi (h i), fun i hi => absurd hi (h i)⟩⟩

def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : WireClass :=
  WireClass.ofSupport (c.program.wireSupport v)

lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport, i.isLt]

lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport]

lemma exists_natAdd_of_mem_wireSupport {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v : Wire (64 + D) c.size} (hv : (wireClass c v).hasObs = false) {ι : Fin (64 + D)}
    (hι : ι ∈ c.program.wireSupport v) : ∃ j : Fin D, ι = Fin.natAdd 64 j := by
  induction ι using Fin.addCases with
  | left i =>
    have hobs := (WireClass.hasObs_ofSupport _).mpr ⟨_, hι, i.isLt⟩
    rw [← wireClass, hv] at hobs
    cases hobs
  | right j => exact ⟨j, rfl⟩

lemma input_natAdd_injective {D s : ℕ} :
    Function.Injective fun j : Fin D => (Wire.input (Fin.natAdd 64 j) : Wire (64 + D) s) :=
  fun _ _ h => Fin.natAdd_injective D 64 (Wire.input.inj h)

def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (k : WireClass) : Finset (Fin 64) :=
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

abbrev InvCircuit.env (I : InvCircuit) (w : u64) :
    Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

abbrev InvCircuit.tr (I : InvCircuit) (w : u64)
    (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

abbrev InvCircuit.digit (I : InvCircuit) (w : u64)
    (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

lemma InvCircuit.tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

lemma InvCircuit.tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_obs_bit]

lemma InvCircuit.tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_natAdd]

lemma InvCircuit.tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact I.tr_output w k

lemma InvCircuit.digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := by
  rw [← I.tr_guess w j, ← h]; exact I.tr_output w k

lemma InvCircuit.output_of_digit_eq (I : InvCircuit) {j : Fin (digitWidth I.rs)}
    (hj : j ∈ guessInIndices I.c) {m : Fin 64} (hm : ∀ w, I.digit w j = w.getLsbD m.val) :
    I.c.outputs m = .input (Fin.natAdd 64 j) := by
  obtain ⟨k, -, hko⟩ := (Finset.mem_filter.mp hj).2
  have hkm : k = m := by
    by_contra hne
    exact highBit_ne_boolBin_bits hne hne false fun w => by
      rw [← I.digit_of_output hko w, hm w, boolBin_false, Bool.and_self]
  rwa [← hkm]

lemma InvCircuit.coveredDigit_copies_seed (I : InvCircuit) {j : Fin (digitWidth I.rs)}
    (hj : j ∈ guessInIndices I.c) :
    ∃ m ∈ outputsOf I.c .guess, (∀ {k : Fin 64} {r : Fin I.c.size}, I.c.outputs k = .gate r → m ≠ k) ∧
      ∀ w, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨m, hmS, fun {k r} hk h => ?_, I.digit_of_output hmo⟩
  rw [h, hk] at hmo
  cases hmo

lemma InvCircuit.exists_of_decoder {obs : u64 → u64}
    (hdec : DecorationSeedTheoremFor obs 3 (2 ^ 58)) :
    ∃ I : InvCircuit, I.obs = obs ∧ I.c.size ≤ 3 ∧ I.rs.prod ≤ 2 ^ 58 := by
  obtain ⟨N, hNle, R, hdec⟩ := hdec
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  refine ⟨{
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w }, rfl, hsize, hrs ▸ hNle⟩

lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma wire_cases_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} {v : Wire (64 + D) c.size}
    (hv : wireClass c v = .guess) :
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨ ∃ r ∈ gatesOf c .guess, v = .gate r := by
  rcases wire_cases v with ⟨i, rfl⟩ | h | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · exact Or.inl h
  · exact Or.inr ⟨r, mem_gatesOf.mpr hv, rfl⟩

lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : (wireClass c v).hasObs = false)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  obtain ⟨j, rfl⟩ := exists_natAdd_of_mem_wireSupport hnobs hi
  rw [inputWires_natAdd, inputWires_natAdd]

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
  simp only [Finset.card_filter]
  rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨_ | _, _ | _⟩ := f x <;> decide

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

lemma le_of_hasGuess {D n : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hobs : outputsOf c .obs = lowBits n)
    (k : Fin 64) (hk : (wireClass c (c.outputs k)).hasGuess = true) : n ≤ k.val :=
  not_lt.mp fun hlt => by
    have := mem_outputsOf.mp (hobs ▸ mem_lowBits.mpr hlt)
    rw [this] at hk; cases hk

lemma exists_output_of_mix_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hle : (gatesOf c .mix).card ≤ (outputsOf c .mix).card)
    {r : Fin c.size} (hr : r ∈ gatesOf c .mix) : ∃ x, c.outputs x = .gate r := by
  by_contra hno
  push Not at hno
  have h1 := S_mix_card_add_unused_le c hinj {r} (Finset.singleton_subset_iff.mpr hr)
    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno
  rw [Finset.card_singleton] at h1
  omega

lemma card_guessInIndices_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (guessInIndices c).card =
      ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have himg : (guessInIndices c).image φ =
      ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).image c.outputs := by
    ext x
    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, ⟨hk, fun q hq => by rw [hkj] at hq; cases hq⟩, hkj⟩
    · rintro ⟨k, ⟨hk, hkg⟩, rfl⟩
      rcases wire_cases_guess (mem_outputsOf.mp hk) with ⟨j, hj⟩ | ⟨r, -, hr⟩
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd hr (hkg r)
  rw [← Finset.card_image_of_injective _ input_natAdd_injective, himg,
    Finset.card_image_of_injective _ hinj]

lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  rw [card_guessInIndices_eq c hinj, Finset.filter_true_of_mem]
  intro k hk q hq
  have := mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)
  rw [Finset.card_eq_zero.mp hG] at this
  exact Finset.notMem_empty q this

lemma card_guessInIndices_erase_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r_g : Fin c.size}
    (huniq : ∀ q ∈ gatesOf c .guess, q = r_g)
    {m_g : Fin 64} (hm_g : m_g ∈ outputsOf c .guess) (hmg : c.outputs m_g = .gate r_g) :
    (guessInIndices c).card = (outputsOf c .guess).card - 1 := by
  have hfilt : ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q) =
      (outputsOf c .guess).erase m_g := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hkg⟩; exact ⟨fun h' => hkg r_g (h' ▸ hmg), hk⟩
    · rintro ⟨hkm, hk⟩
      refine ⟨hk, fun q hq => hkm (hinj ?_)⟩
      rw [hq, huniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)), hmg]
  rw [card_guessInIndices_eq c hinj, hfilt, Finset.card_erase_of_mem hm_g]

lemma card_guessInIndices_of_no_gate_out {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r_g : Fin c.size}
    (huniq : ∀ q ∈ gatesOf c .guess, q = r_g)
    (hno : ∀ k ∈ outputsOf c .guess, c.outputs k ≠ .gate r_g) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  rw [card_guessInIndices_eq c hinj, Finset.filter_true_of_mem]
  intro k hk q hq
  exact hno k hk (huniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) ▸ hq)

lemma eq_of_notMem_of_card_le {n : ℕ} {J : Finset (Fin n)} (hn : n ≤ J.card + 1)
    {x y : Fin n} (hx : x ∉ J) (hy : y ∉ J) : x = y :=
  Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy)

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

lemma InvCircuit.card_outputs_classes (I : InvCircuit) :
    (outputsOf I.c .obs).card + (outputsOf I.c .guess).card + (outputsOf I.c .mix).card = 64 := by
  have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
  have h0 : (outputsOf I.c .const).card = 0 := by rw [I.outputsOf_const_empty]; rfl
  simp only [Fintype.card_fin] at hpart
  unfold outputsOf at h0 ⊢; omega

lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := by
  have hcard := Fintype.card_le_of_surjective _ I.guess_eval_surjective
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard

lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)

def CopiesSeeds (I : InvCircuit) (J : Finset (Fin (digitWidth I.rs)))
    (P : Fin 64 → Prop) : Prop :=
  ∀ u ∈ J, ∃ m : Fin 64, P m ∧ ∀ w, I.digit w u = w.getLsbD m.val

lemma CopiesSeeds.allTrue {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) :
    ∀ j ∈ J, digitBits I.rs (I.guess (BitVec.allOnes 64)) j = true := fun j hj => by
  obtain ⟨m, -, hm⟩ := hJ j hj
  rw [← InvCircuit.digit, hm, BitVec.getLsbD_allOnes, decide_eq_true m.isLt]

lemma CopiesSeeds.seedPins {I : InvCircuit} {K : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hK : CopiesSeeds I K P) {e : Fin (digitWidth I.rs)}
    (hF : Forces I.rs K e) :
    ∃ S : Finset (Fin 64), S.card ≤ K.card ∧ (∀ p ∈ S, P p) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  classical
  choose! f hfP hf using hK
  refine ⟨K.image f, Finset.card_image_le, fun p hp => ?_,
    fun w hw => hF (I.guess w) fun u hu => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hfP u hu
  · rw [← InvCircuit.digit, hf u hu w]
    exact hw _ (Finset.mem_image_of_mem f hu)

lemma CopiesSeeds.mono {I : InvCircuit} {J K : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hKJ : K ⊆ J) : CopiesSeeds I K P :=
  fun u hu => hJ u (hKJ hu)

lemma InvCircuit.copiesSeeds_guessIn (I : InvCircuit) :
    CopiesSeeds I (guessInIndices I.c) (· ∈ outputsOf I.c .guess) := fun _ hu => by
  obtain ⟨m, hmS, -, hm⟩ := I.coveredDigit_copies_seed hu
  exact ⟨m, hmS, hm⟩

lemma CopiesSeeds.pair_forcing {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hle : I.rs.prod ≤ 2 * 2 ^ J.card)
    {e₀ e₁ : Fin (digitWidth I.rs)} (h₀ : e₀ ∉ J) (h₁ : e₁ ∉ J) (hne : e₀ ≠ e₁) :
    ∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, P p) ∧ ∃ e, (e = e₀ ∨ e = e₁) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_pair_forcing I.rs _ _ hJ.allTrue {e₀, e₁}
    (Finset.card_pair hne) (by simp [h₀, h₁]) hle
  obtain ⟨S, hSc, hSP, hFS⟩ := (hJ.mono hK).seedPins hF
  exact ⟨S, hSc.trans hKc, hSP, e, by simpa using he, hFS⟩

lemma CopiesSeeds.three_forcing {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hle : I.rs.prod ≤ 4 * 2 ^ J.card)
    {e₀ e₁ e₂ : Fin (digitWidth I.rs)} (h₀ : e₀ ∉ J) (h₁ : e₁ ∉ J) (h₂ : e₂ ∉ J)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ (∀ p ∈ S, P p) ∧ ∃ e, (e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_three_forcing I.rs _ _ hJ.allTrue {e₀, e₁, e₂}
    (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12])
    (by simp [h₀, h₁, h₂]) hle
  obtain ⟨S, hSc, hSP, hFS⟩ := (hJ.mono hK).seedPins hF
  exact ⟨S, hSc.trans hKc, hSP, e, by simpa using he, hFS⟩

lemma InvCircuit.pair_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (hne : e₀ ≠ e₁) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧ ∃ e, (e = e₀ ∨ e = e₁) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, hrest⟩ := I.copiesSeeds_guessIn.pair_forcing hle h₀ h₁ hne
  exact ⟨S, fun p hp => hSP p hp, hSc, hrest⟩

lemma InvCircuit.three_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ e₂ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (h₂ : e₂ ∉ guessInIndices I.c)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 2 ∧ ∃ e, (e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, hrest⟩ := I.copiesSeeds_guessIn.three_forcing hle h₀ h₁ h₂ h01 h02 h12
  exact ⟨S, fun p hp => hSP p hp, hSc, hrest⟩

lemma castSucc_line_gate_lt {n g : ℕ} (line : Line gf2Sig n g) {bound : Fin (g + 1)}
    (hlt : ∀ a (j : Fin g), line.wires a = Wire.gate j → j.castSucc < bound) :
    ∀ l : Line gf2Sig n (g + 1), l = line.mapWires Wire.Renaming.castSucc.apply →
      ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < bound := by
  rintro _ rfl a j h
  change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
  rw [Wire.Renaming.castSucc_apply] at h
  cases hw : line.wires a with
  | input _ => rw [hw] at h; simp [Wire.castSucc] at h
  | gate j' =>
    rw [hw] at h; simp [Wire.castSucc] at h; subst h
    exact hlt a j' hw

lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  induction p with
  | empty => exact r.elim0
  | @gate g q line ih =>
    induction r using Fin.lastCases with
    | last =>
      exact castSucc_line_gate_lt line (fun _ j' _ => Fin.castSucc_lt_last j') _
        (Program.lines_gate_last q line) a j h
    | cast r' =>
      exact castSucc_line_gate_lt (q.lines r')
        (fun a j' hw => Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)) _
        (Program.lines_gate_castSucc q line r') a j h

structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
  isXor : Bool
  lhs : Wire n g
  rhs : Wire n g
  lhs_lt : ∀ k : Fin g, lhs = .gate k → k < r
  rhs_lt : ∀ k : Fin g, rhs = .gate k → k < r
  supp_eq : p.wireSupport (.gate r) = p.wireSupport lhs ∪ p.wireSupport rhs
  trace_eq : ∀ x, p.trace gf2Interp x (.gate r) =
    boolBin isXor (p.trace gf2Interp x lhs) (p.trace gf2Interp x rhs)

def BinGate.swap {n g : ℕ} {p : Program gf2Sig n g} {r : Fin g}
    (G : BinGate p r) : BinGate p r where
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

lemma BinGate.hasObs_eq_false {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) (hr : (wireClass c (.gate r)).hasObs = false) :
    (wireClass c G.lhs).hasObs = false ∧ (wireClass c G.rhs).hasObs = false :=
  Bool.or_eq_false_iff.mp ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans hr)

lemma eq_guess_of_hasObs_eq_false {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    (hconst : gatesOf c .const = ∅) {k : Fin c.size} (hk : (wireClass c (.gate k)).hasObs = false) :
    wireClass c (.gate k) = .guess := by
  cases hg : (wireClass c (.gate k)).hasGuess
  · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext hk hg)) (Finset.notMem_empty k)
  · exact WireClass.ext hk hg

lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {u : Wire (64 + D) c.size} (hu : (wireClass c u).hasGuess = false) :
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
      rw [hs]; simp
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
  suffices h : ∀ n, ∀ w : Wire (64 + D) c.size, (∀ k : Fin c.size, w = .gate k → k.val < n) →
      (wireClass c w).hasObs = false → (∀ ι ∈ c.program.wireSupport w, x ι = false) →
      c.program.trace gf2Interp x w = false from
    h c.size v (fun k _ => k.isLt) (by rw [hv]) hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hwlt hwO hxw
    rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
    · rw [wireClass_castAdd] at hwO; cases hwO
    · rw [Program.trace_input]
      exact hxw _ (by simp)
    · obtain ⟨G⟩ := binGate_of_nonconst c r (by simp [eq_guess_of_hasObs_eq_false hconst hwO])
      have hjoin := G.hasObs_eq_false hwO
      have hr := hwlt r rfl
      rw [G.trace_eq,
        ih r hr _ G.lhs_lt hjoin.1 (fun ι hι => hxw ι (G.supp_eq ▸ Finset.mem_union_left _ hι)),
        ih r hr _ G.rhs_lt hjoin.2 (fun ι hι => hxw ι (G.supp_eq ▸ Finset.mem_union_right _ hι))]
      cases G.isXor <;> rfl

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
    obtain ⟨j, rfl⟩ := exists_natAdd_of_mem_wireSupport (by rw [mem_outputsOf.mp k.property]) hι
    rw [inputWires_natAdd, Fin.addCases_right]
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
      rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩ <;> simp [wireToGuess]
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
        have hjoin := G.hasObs_eq_false (by rw [mem_gatesOf.mp hr])
        have hdir : wireToGuess G.lhs ∪ wireToGuess G.rhs ⊆ (gatesOf I.c .guess).biUnion dir :=
          fun j hj => Finset.mem_biUnion.mpr ⟨r, hr, by dsimp only [dir]; rwa [dite_eq_left hrne]⟩
        have hstep : ∀ u : Wire (64 + D) I.c.size,
            (∀ k, u = .gate k → k < r) → (wireClass I.c u).hasObs = false →
            Fin.natAdd 64 j ∈ I.c.program.wireSupport u →
            j ∈ wireToGuess u ∨ j ∈ (gatesOf I.c .guess).biUnion dir := by
          intro u hult huO hju
          rcases wire_cases u with ⟨i, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · rw [Program.wireSupport_input, Finset.mem_singleton, Fin.natAdd_inj] at hju
            subst hju
            exact Or.inl (by simp [wireToGuess])
          · exact Or.inr (ih k (hult k rfl)
              (mem_gatesOf.mpr (eq_guess_of_hasObs_eq_false hconst huO)) j hju)
        rw [G.supp_eq, Finset.mem_union] at hj
        rcases hj with hL | hR
        · exact (hstep _ G.lhs_lt hjoin.1 hL).elim (hdir <| Finset.mem_union_left _ ·) id
        · exact (hstep _ G.rhs_lt hjoin.2 hR).elim (hdir <| Finset.mem_union_right _ ·) id
    have hsub : T ⊆ (gatesOf I.c .guess).biUnion dir := fun j hj => by
      obtain ⟨r, hr, hjr⟩ := (Finset.mem_filter.mp hj).2
      exact hreach r hr j hjr
    calc T.card ≤ ((gatesOf I.c .guess).biUnion dir).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ gatesOf I.c .guess, (dir r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ gatesOf I.c .guess, 2 := Finset.sum_le_sum fun r _ => hdirCard r
      _ = (gatesOf I.c .guess).card * 2 := by simp
      _ ≤ 2 * g := by omega
  have hgate_zero : ∀ x : Fin (64 + D) → Bool, (∀ j ∈ T, x (Fin.natAdd 64 j) = false) →
      ∀ r ∈ gatesOf I.c .guess, I.c.program.trace gf2Interp x (.gate r) = false :=
    fun x hx r hr => trace_guess_eq_false_of_support_zero I.c hconst x _ (mem_gatesOf.mp hr)
      fun ι hι => by
        obtain ⟨j, rfl⟩ := exists_natAdd_of_mem_wireSupport (by rw [mem_gatesOf.mp hr]) hι
        exact hx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hι⟩)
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
      induction ι using Fin.addCases with
      | left i => simp
      | right j' =>
        simp only [Fin.addCases_right, x0, x1]
        refine (decide_eq_false fun hj' => ?_).symm
        subst hj'
        rcases wire_cases_guess (mem_outputsOf.mp hk) with ⟨j'', hj''⟩ | ⟨r, hrG, hr⟩
        · rw [hj'', Program.wireSupport_input, Finset.mem_singleton, Fin.natAdd_inj] at hι
          exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hι ▸ hj''⟩)
        · rw [hr] at hι
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hι⟩)
    have h01 := congrFun (hinjΦ hΦeq) j
    simp [x0, x1] at h01
  let E := (outputsOf I.c .guess).filter (fun k => ∃ r, I.c.outputs k = .gate r)
  let S_TJ := (outputsOf I.c .guess).filter
    (fun k => ∃ j ∈ T, I.c.outputs k = .input (Fin.natAdd 64 j))
  let S_E := E ∪ S_TJ
  have hS_E_sub : S_E ⊆ outputsOf I.c .guess :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS_E_card : S_E.card ≤ 2 * g := by
    let φ : Fin D → Wire (64 + D) I.c.size := fun j => .input (Fin.natAdd 64 j)
    have hEcard : E.card = Jᶜ.card := by
      have hfilt : ((outputsOf I.c .guess).filter fun k => ∀ q, I.c.outputs k ≠ .gate q) =
          outputsOf I.c .guess \ E := by
        ext k; simp only [E, Finset.mem_filter, Finset.mem_sdiff, not_exists, not_and]; tauto
      have hEsub : E ⊆ outputsOf I.c .guess := Finset.filter_subset _ _
      have hEle := Finset.card_le_card hEsub
      rw [Finset.card_compl, Fintype.card_fin, card_guessInIndices_eq I.c I.outputs_injective,
        hfilt, Finset.card_sdiff_of_subset hEsub]
      omega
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
      rw [← Finset.card_image_of_injective _ I.outputs_injective, ← hTJimg,
        Finset.card_image_of_injective _ input_natAdd_injective]
    have hdisj : Disjoint E S_TJ := Finset.disjoint_left.mpr fun k hkE hkTJ => by
      obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hkE
      obtain ⟨_, j, _, hj⟩ := Finset.mem_filter.mp hkTJ
      rw [hr] at hj; cases hj
    have hTsplit := Finset.card_inter_add_card_sdiff T J
    rw [Finset.sdiff_eq_inter_compl, Finset.inter_eq_right.mpr hJc_sub_T] at hTsplit
    rw [Finset.card_union_of_disjoint hdisj, hEcard, hTJcard]
    omega
  have hS_E_zero : ∀ w : u64, (∀ k ∈ S_E, w.getLsbD k.val = false) →
      ∀ j ∈ T, I.digit w j = false := by
    intro w hw
    let x' : Fin D → Bool := fun j => if j ∈ T then false else I.digit w j
    have hΦeq : Φ (I.digit w) = Φ x' := funext fun ⟨k, hk⟩ => by
      rcases wire_cases_guess (mem_outputsOf.mp hk) with ⟨j, hj⟩ | ⟨r, hrG, hr⟩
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
          simp only [Φ, hr]
          exact hgate_zero _ (fun j hj => by simp [x', hj]) r hrG
        rw [hLHS, hRHS]
    intro j hjT
    have hEq := congrFun (hinjΦ hΦeq) j
    simpa [x', hjT] using hEq
  rcases wire_cases_guess hv with ⟨j, rfl⟩ | ⟨r, hrG, rfl⟩
  · by_cases hjJ : j ∈ J
    · obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hjJ).2
      refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp; omega, fun w hw => ?_⟩
      rw [I.tr_guess, I.digit_of_output hkj w]
      exact hw k (Finset.mem_singleton_self k)
    · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
      rw [I.tr_guess]
      exact hS_E_zero w hw j (hJc_sub_T (Finset.mem_compl.mpr hjJ))
  · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => hgate_zero _ (fun j hj => ?_) r hrG⟩
    rw [InvCircuit.env, inputWires_natAdd]
    exact hS_E_zero w hw j hj

lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hmin : IsLeast ↑(gatesOf c .mix) r₀) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := by
  have hrM := mem_gatesOf.mp hmin.1
  obtain ⟨G⟩ := binGate_of_nonconst c r₀ (by simp [hrM])
  have hnotMix : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r₀) → wireClass c u ≠ .mix := by
    intro u hult hM
    rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at hM; simp at hM
    · rw [wireClass_natAdd] at hM; simp at hM
    · exact not_lt_of_ge (hmin.2 (mem_gatesOf.mpr hM)) (hult k rfl)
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

inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) :
    Wire (64 + D) s → Wire (64 + D) s → Prop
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

structure OddCovered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card

structure OddOneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3

structure EvenCovered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6

structure EvenOneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 7

structure TwoSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 2)
  obs_eq : outputsOf I.c .obs = lowBits 5
  mix_card : (outputsOf I.c .mix).card = 3

lemma decorationObs_getLsbD_low (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j =
      (w.getLsbD j ^^ (16 * chunkX + 16 * chunkZ).getLsbD j) := by
  have h := decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true, Bool.true_and] at hb
  rw [decorationObs, ← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma decorationObs_getLsbD_of_mod {chunkX chunkZ : u64} {n : ℕ} (hn : n ≤ 5)
    (hmod : ((16 : u64) * chunkX + 16 * chunkZ).toNat % 2 ^ n = 0) (w : u64) (j : ℕ) (hj : j < n) :
    (decorationObs chunkX chunkZ w).getLsbD j = w.getLsbD j := by
  have hbit := congrArg (Nat.testBit · j) hmod
  rw [Nat.testBit_mod_two_pow] at hbit
  have h0 : ((16 : u64) * chunkX + 16 * chunkZ).getLsbD j = false := by
    rw [← BitVec.testBit_toNat]
    simpa [hj] using hbit
  rw [decorationObs_getLsbD_low chunkX chunkZ w j (by omega), h0, Bool.xor_false]

lemma decorationObs_low4 (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs chunkX chunkZ w).getLsbD j = w.getLsbD j := by
  refine decorationObs_getLsbD_of_mod (by omega) ?_ w j hj
  have h16 : (16 : u64).toNat = 16 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
  omega

lemma decorationObs_low5 (chunkX chunkZ : u64) (hpar : chunkX.getLsbD 0 = chunkZ.getLsbD 0)
    (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j = w.getLsbD j := by
  refine decorationObs_getLsbD_of_mod le_rfl ?_ w j hj
  have hpar' : chunkX.toNat % 2 = chunkZ.toNat % 2 := by
    simp only [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_decide] at hpar
    omega
  have h16 : (16 : u64).toNat = 16 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
  omega

/-!
## Unfolding `mix64`

`mix64` is three xorshifts and two multiplies by odd constants. The lemmas below
open `mix64` into those stages and write each multiply as schoolbook shift-add,
which is how the ARX compiler later emits a multiply by a constant.

Closed evaluation should not go through the shift-add form: a closed `BitVec`
multiply is a single `Nat` multiplication, which the kernel does with GMP, while
`mulByShiftAdd` makes the kernel unfold 64 nested recursive steps per multiply.
-/

def xorshiftRight (s : ℕ) (x : u64) : u64 :=
  x ^^^ (x >>> s)

lemma xorshiftRight_getLsbD (s : ℕ) (x : u64) (i : ℕ) :
    (xorshiftRight s x).getLsbD i = (x.getLsbD i ^^ x.getLsbD (s + i)) := by
  simp [xorshiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

def shlIf (bit : Bool) (x : u64) (k : Nat) : u64 :=
  if bit then x <<< k else 0

/-- Schoolbook multiply: add `x <<< k` for each set bit `k` of `c`. -/
def mulByShiftAdd (c x : u64) : Nat → u64
  | 0 => 0
  | k + 1 => mulByShiftAdd c x k + shlIf (c.getLsbD k) x k

lemma shlIf_toNat (bit : Bool) (x : u64) (k : Nat) :
    (shlIf bit x k).toNat = if bit then (x.toNat <<< k) % 2 ^ 64 else 0 := by
  cases bit <;> simp [shlIf, BitVec.toNat_shiftLeft]

lemma div_mod_two_of_testBit (n k : Nat) :
    n / 2 ^ k % 2 = if n.testBit k then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · exact of_decide_eq_true h
  · have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : n / 2 ^ k % 2 ≠ 1 := fun heq => h (decide_eq_true heq)
    omega

lemma mulByShiftAdd_toNat (c x : u64) (k : Nat) (hk : k ≤ 64) :
    (mulByShiftAdd c x k).toNat = (c.toNat % 2 ^ k * x.toNat) % 2 ^ 64 := by
  induction k with
  | zero =>
    simp [mulByShiftAdd, Nat.mod_one]
  | succ k ih =>
    have hk' : k ≤ 64 := by omega
    rw [mulByShiftAdd, BitVec.toNat_add, ih hk', shlIf_toNat]
    have hbit : c.getLsbD k = c.toNat.testBit k := (BitVec.testBit_toNat c).symm
    rw [hbit]
    have hsplit : c.toNat % 2 ^ (k + 1) =
        c.toNat % 2 ^ k + 2 ^ k * (if c.toNat.testBit k then 1 else 0) := by
      rw [Nat.mod_pow_succ, div_mod_two_of_testBit]
    cases hb : c.toNat.testBit k
    · simp [hb] at hsplit ⊢
      rw [hsplit]
    · simp [hb, Nat.shiftLeft_eq] at hsplit ⊢
      rw [hsplit, Nat.add_mul, Nat.mul_comm (BitVec.toNat x)]

lemma mulByShiftAdd_eq (c x : u64) : mulByShiftAdd c x 64 = c * x := by
  apply BitVec.eq_of_toNat_eq
  rw [mulByShiftAdd_toNat c x 64 le_rfl, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt c.isLt]

lemma mul_eq_shiftAdd (x c : u64) : x * c = mulByShiftAdd c x 64 := by
  rw [mulByShiftAdd_eq, BitVec.mul_comm]

/-- `mix64` with each multiply unfolded to shift-add. -/
def mix64Shift (x : u64) : u64 :=
  let x := mulByShiftAdd kMix1 (xorshiftRight 30 x) 64
  let x := mulByShiftAdd kMix2 (xorshiftRight 27 x) 64
  xorshiftRight 31 x

lemma mix64_eq_stages (x : u64) :
    mix64 x =
      xorshiftRight 31
        (xorshiftRight 27 (xorshiftRight 30 x * kMix1) * kMix2) := by
  simp [mix64, xorshiftRight]

lemma mix64_eq_shift (x : u64) : mix64 x = mix64Shift x := by
  rw [mix64_eq_stages]
  simp only [mix64Shift]
  rw [mul_eq_shiftAdd (xorshiftRight 30 x) kMix1,
    mul_eq_shiftAdd (xorshiftRight 27 (mulByShiftAdd kMix1 (xorshiftRight 30 x) 64)) kMix2]

lemma mix64Shift_getLsbD (x : u64) (i : ℕ) :
    (mix64Shift x).getLsbD i =
      ((mulByShiftAdd kMix2
          (xorshiftRight 27 (mulByShiftAdd kMix1 (xorshiftRight 30 x) 64)) 64).getLsbD i ^^
        (mulByShiftAdd kMix2
          (xorshiftRight 27 (mulByShiftAdd kMix1 (xorshiftRight 30 x) 64)) 64).getLsbD (31 + i)) := by
  simp [mix64Shift, xorshiftRight_getLsbD]

def xSetSeedShift (s : u64) : u64 × u64 :=
  let s := s ^^^ kSilver
  (mix64Shift s, mix64Shift (s + kGolden))

lemma xSetSeed_eq_shift (s : u64) : xSetSeed s = xSetSeedShift s := by
  simp [xSetSeed, xSetSeedShift, mix64_eq_shift]

def next64Shift (s : u64 × u64) : u64 × (u64 × u64) :=
  let (lo, hi) := s
  let result := rotl (lo + hi) 17 + lo
  let h := hi ^^^ lo
  (result, (rotl lo 49 ^^^ h ^^^ (h <<< 21), rotl h 28))

def nextLongJShift (s : u64 × u64) : u64 × (u64 × u64) :=
  let (o1, s1) := next64Shift s
  let (o2, s2) := next64Shift s1
  let hi32 := (o1 >>> 32).truncate 32
  let lo32 := (o2 >>> 32).truncate 32
  ((hi32.signExtend 64 <<< 32) + lo32.signExtend 64, s2)

lemma next64_run_eq_shift (s : u64 × u64) : next64.run s = next64Shift s := by
  cases s
  simp [next64, next64Shift, StateT.run]
  rfl

lemma nextLongJ_run_eq_shift (s : u64 × u64) : nextLongJ.run s = nextLongJShift s := by
  cases s
  simp [nextLongJ, next64, next64Shift, nextLongJShift, StateT.run]
  rfl

def seedMultipliersShift (w : u64) : u64 × u64 :=
  let s0 := xSetSeedShift w
  let a := (nextLongJShift s0).1 ||| 1
  let b := (nextLongJShift (nextLongJShift s0).2).1 ||| 1
  (a, b)

lemma twoNextLongJ_run'_shift (s : u64 × u64) :
    (do
      let a := (← nextLongJ) ||| 1
      let b := (← nextLongJ) ||| 1
      return (a, b)
    ).run' s =
      ((nextLongJShift s).1 ||| 1,
        (nextLongJShift (nextLongJShift s).2).1 ||| 1) := by
  simp only [StateT.run']
  change ((nextLongJ >>= fun o1 =>
      nextLongJ >>= fun o2 => pure (o1 ||| 1, o2 ||| 1)).run s).1 = _
  rw [StateT.run_bind, nextLongJ_run_eq_shift]
  simp only [bind, pure]
  erw [StateT.run_bind, nextLongJ_run_eq_shift]
  simp [StateT.pure, StateT.run, bind, pure]

lemma decorationSeed_eq_shift (w chunkX chunkZ : u64) :
    decorationSeed w chunkX chunkZ =
      (16 * chunkX * (seedMultipliersShift w).1 +
        16 * chunkZ * (seedMultipliersShift w).2) ^^^ w := by
  unfold decorationSeed
  rw [xSetSeed_eq_shift, twoNextLongJ_run'_shift]
  simp [seedMultipliersShift]

lemma decorationObs_eq_shift (chunkX chunkZ w : u64) :
    decorationObs chunkX chunkZ w =
      (16 * chunkX * (seedMultipliersShift w).1 +
        16 * chunkZ * (seedMultipliersShift w).2) ^^^ w :=
  decorationSeed_eq_shift w chunkX chunkZ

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

section HighBitCorollaries

variable {obs : u64 → u64} {t nZero nOne nXor : ℕ}

lemma HighBitObsProps.highBit_zero_obs_true (hobs : HighBitObsProps obs t nZero nOne nXor)
    {x : Fin 64} (hx : t ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {x} i
    (by rw [Finset.card_singleton]; omega) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma HighBitObsProps.highPair_flip (hobs : HighBitObsProps obs t nZero nOne nXor)
    (b : Bool) {a m : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD a.val = b ∧ w.getLsbD m.val = b ∧ (obs w).getLsbD i.val = !b := by
  have hmem : ∀ p ∈ ({a, m} : Finset (Fin 64)), t ≤ p.val := by simp [ha, hm]
  cases b
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
    exact ⟨w, hw.1, hw.2, hi⟩
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
    exact ⟨w, hw.1, hw.2, hi⟩

lemma HighBitObsProps.obs_and_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i x : Fin 64) (hx : t ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBits_one_obs_false {x} i (by simp) (by simpa using hx)
  have hspec := h w
  rw [hi, hhigh x (Finset.mem_singleton_self x), Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma HighBitObsProps.obs_bin_zeroOnLow_ne_highBit
    (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a i : Fin 64} (ha : t ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (S : Finset (Fin 64)) (hScard : S.card ≤ nZero + 1) (hShigh : ∀ p ∈ S, t ≤ p.val)
    (hY : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit i a ha Y fun w => by rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true (insert a S) i
      ((Finset.card_insert_le a S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨ha, hShigh⟩)
    rw [Finset.forall_mem_insert] at hlow
    have h := hval w
    rw [hY w hlow.2, hlow.1, hi, boolBin_true] at h
    exact Bool.noConfusion h

lemma HighBitObsProps.obs_bin_seedBit_impossible
    (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a m i : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False :=
  hobs.obs_bin_zeroOnLow_ne_highBit ha isXor (fun w => w.getLsbD m.val) {m}
    (by rw [Finset.card_singleton]; omega) (by simpa using hm)
    (fun w hw => hw m (Finset.mem_singleton_self m)) hval

lemma HighBitObsProps.obs_xor_obs_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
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
    exact hne (bne_eq_false_iff_eq.mp hw)

lemma HighBitObsProps.obs_ne_xor_lowHighBits (hobs : HighBitObsProps obs t nZero nOne nXor)
    (hlow : ∀ (w : u64) (j : ℕ), j < t → (obs w).getLsbD j = w.getLsbD j)
    (i lo hi : Fin 64) (hlo : lo.val < t) (hhi : t ≤ hi.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val) := by
  intro h
  by_cases hio : i = lo
  · subst hio
    have hw := h (BitVec.twoPow 64 hi.val)
    rw [hlow _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
      decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
    exact Bool.noConfusion hw
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
      (by simpa using hhi) hio
    have hw := h w
    rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hlow _ _ hlo] at hw
    exact hne hw

lemma HighBitObsProps.obs_xor_obs_ne_xor_highSeedBits
    (hobs : HighBitObsProps obs t nZero nOne nXor)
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
      (Finset.card_le_two.trans (by omega)) (by simp [ha, hb]) hi
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hhigh
    have hw := h w
    rw [hhigh.1, hhigh.2, Bool.xor_false] at hw
    exact hne (bne_eq_false_iff_eq.mp hw)

end HighBitCorollaries

structure OddParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 4 1 0 0 where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  bit4_one_hiBit_zero_obs_false : ∀ (h i : Fin 64), 5 ≤ h.val → ∃ w : u64,
    w.getLsbD 4 = true ∧ w.getLsbD h.val = false ∧ (obs w).getLsbD i.val = false
  hiBits_zero_obs_and : ∀ (a m i j : Fin 64), 5 ≤ a.val → 5 ≤ m.val → ∃ w : u64,
    w.getLsbD a.val = false ∧ w.getLsbD m.val = false ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false

lemma OddParityObsProps.hiBit_zero_obs_false {obs : u64 → u64}
    (hobs : OddParityObsProps obs) (k i : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, w.getLsbD k.val = false ∧ (obs w).getLsbD i.val = false :=
  let ⟨w, _, hk0, hi0⟩ := hobs.bit4_one_hiBit_zero_obs_false k i hk; ⟨w, hk0, hi0⟩

structure EvenParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 5 3 7 1 where
  low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  highBits_zero_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = false
  highBits_one_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 9 →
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
  highBits_one_obs_pattern : ∀ (S : Finset (Fin 64)) (i j : Fin 64) (x y : Bool), S.card ≤ 9 →
    (∀ p ∈ S, 5 ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = x ∧ (obs w).getLsbD j.val = y
  highBits_one_obs_zero_zero : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 9 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧
        (obs w).getLsbD i.val = false ∧ (obs w).getLsbD j.val = false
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

def DecorationObsProps (chunkX chunkZ : u64) : Prop :=
  if chunkX.getLsbD 0 = chunkZ.getLsbD 0 then
    EvenParityObsProps (decorationObs chunkX chunkZ)
  else
    OddParityObsProps (decorationObs chunkX chunkZ)

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

lemma seed64_getLsbD_hi (r p : Fin 64) (hp : 5 ≤ p.val) :
    (seed64 r).getLsbD p.val = decide (32 ≤ r.val) := by
  have hofNat : ∀ n < 2 ^ 5, (BitVec.ofNat 64 n).getLsbD p.val = false := fun n hn => by
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hp)),
      Bool.and_false]
  unfold seed64
  split_ifs with h
  · rw [hofNat _ (by omega), decide_eq_false (by omega)]
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat _ (by omega),
      decide_eq_true p.isLt, Bool.xor_false, decide_eq_true (by omega)]

lemma seed64_getLsbD_hi_of_lt {r p : Fin 64} (hr : r.val < 32) (hp : 5 ≤ p.val) :
    (seed64 r).getLsbD p.val = false := by
  rw [seed64_getLsbD_hi r p hp, decide_eq_false (by omega)]

lemma seed64_getLsbD_hi_of_ge {r p : Fin 64} (hr : 32 ≤ r.val) (hp : 5 ≤ p.val) :
    (seed64 r).getLsbD p.val = true := by
  rw [seed64_getLsbD_hi r p hp, decide_eq_true hr]

lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

lemma seed64_getLsbD_highConst {r p : Fin 64} {b : Bool} (hp : 4 ≤ p.val)
    (h4 : decide (16 ≤ r.val ∧ r.val < 48) = b) (hhi : decide (32 ≤ r.val) = b) :
    (seed64 r).getLsbD p.val = b := by
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with hp4 | hp5
  · rw [hp4, seed64_getLsbD_four, h4]
  · rw [seed64_getLsbD_hi r p hp5, hhi]

lemma seed64_getLsbD_lo (r : Fin 64) (hr : r.val < 32) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = r.val.testBit k := by
  simp only [seed64, hr, ↓reduceIte, BitVec.getLsbD_ofNat, show k < 64 by omega,
    decide_true, Bool.true_and]

lemma seed64_getLsbD_lo_hi (r : Fin 64) (hr : 32 ≤ r.val) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = !(r.val - 32).testBit k := by
  simp only [seed64, show ¬ r.val < 32 by omega, ↓reduceIte, BitVec.getLsbD_xor,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, show k < 64 by omega, decide_true,
    Bool.true_and, Bool.true_xor]

def batchIdx (n base : ℕ) (hbase : base + 16 ≤ n) (r : Fin 16) : Fin n :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma exists_batchIdx_eq {n : ℕ} (base : ℕ) (hbase : base + 16 ≤ n) (r : Fin n) (h₁ : base ≤ r.val)
    (h₂ : r.val < base + 16) : ∃ s : Fin 16, batchIdx n base hbase s = r :=
  ⟨⟨r.val - base, by omega⟩, Fin.ext (by simp only [batchIdx]; omega)⟩

lemma seed64_table_eq (f : u64 → u64) (tbl : Vector u64 64)
    (h₀ : ∀ r : Fin 16, f (seed64 (batchIdx 64 0 (by decide) r)) = tbl[batchIdx 64 0 (by decide) r])
    (h₁ : ∀ r : Fin 16,
      f (seed64 (batchIdx 64 16 (by decide) r)) = tbl[batchIdx 64 16 (by decide) r])
    (h₂ : ∀ r : Fin 16,
      f (seed64 (batchIdx 64 32 (by decide) r)) = tbl[batchIdx 64 32 (by decide) r])
    (h₃ : ∀ r : Fin 16,
      f (seed64 (batchIdx 64 48 (by decide) r)) = tbl[batchIdx 64 48 (by decide) r]) :
    ∀ r : Fin 64, f (seed64 r) = tbl[r] := by
  intro r
  have := r.isLt
  by_cases h16 : r.val < 16
  · obtain ⟨s, rfl⟩ := exists_batchIdx_eq 0 (by decide) r (by omega) h16; exact h₀ s
  by_cases h32 : r.val < 32
  · obtain ⟨s, rfl⟩ := exists_batchIdx_eq 16 (by decide) r (by omega) h32; exact h₁ s
  by_cases h48 : r.val < 48
  · obtain ⟨s, rfl⟩ := exists_batchIdx_eq 32 (by decide) r (by omega) h48; exact h₂ s
  obtain ⟨s, rfl⟩ := exists_batchIdx_eq 48 (by decide) r (by omega) (by omega); exact h₃ s

def orMaskAux (tbl : Vector u64 64) (p : Nat → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then
        let x := tbl[k]
        if p k x then f x else 0#64
      else 0#64

lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Nat → u64 → Bool)
    (f : u64 → u64) (i : Fin 64) {k : ℕ} (hk : (orMaskAux tbl p f k).getLsbD i.val = true) :
    ∃ r : Fin 64, p r.val tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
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

lemma getLsbD_false_of_not {w : ℕ} {v : BitVec w} {i : Fin w} (h : (~~~v).getLsbD i.val = true) :
    v.getLsbD i.val = false := by
  simpa [BitVec.getLsbD_not, i.isLt] using h

lemma getLsbD_eq_of_ite_not {x : u64} {b : Bool} {j : Fin 64}
    (h : (if b then x else ~~~x).getLsbD j.val = true) : x.getLsbD j.val = b := by
  cases b
  · exact getLsbD_false_of_not h
  · exact h

lemma getLsbD_eq_not_of_ite_not {x : u64} {b : Bool} {j : Fin 64}
    (h : (if b then ~~~x else x).getLsbD j.val = true) : x.getLsbD j.val = !b := by
  cases b
  · exact h
  · exact getLsbD_false_of_not h

lemma getLsbD_of_ite_not_zero {c : Bool} {v : u64} {i : Fin 64}
    (h : (if c then ~~~v else 0#64).getLsbD i.val = true) : c = true ∧ v.getLsbD i.val = false := by
  cases c
  · simp at h
  · exact ⟨rfl, getLsbD_false_of_not h⟩

lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Nat → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r.val tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true :=
  exists_of_orMask_getLsbD tbl p f i (by rw [h, BitVec.getLsbD_allOnes]; simp [i.isLt])

lemma exists_of_orMask_or_twoPow (tbl : Vector u64 64) (p : Nat → u64 → Bool)
    (f : u64 → u64) {i j : Fin 64} (hij : i ≠ j)
    (h : (orMaskAux tbl p f 64 ||| BitVec.twoPow 64 i.val) = BitVec.allOnes 64) :
    ∃ r : Fin 64, p r.val tbl[r] = true ∧ (f tbl[r]).getLsbD j.val = true := by
  have hbit := congrArg (fun v : u64 => v.getLsbD j.val) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
    twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
  exact exists_of_orMask_getLsbD tbl p f j hbit

def obsHiMask : u64 := 0xffffffffffffffe0#64

lemma obsHiMask_getLsbD : ∀ i : Fin 64, obsHiMask.getLsbD i.val = decide (5 ≤ i.val) := by
  decide +kernel

lemma exists_of_orMask_and_hiMask (tbl : Vector u64 64) (p : Nat → u64 → Bool)
    (f : u64 → u64) {i : Fin 64} (hi : 5 ≤ i.val)
    (h : (orMaskAux tbl p f 64 &&& obsHiMask) = obsHiMask) :
    ∃ r : Fin 64, p r.val tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
  have hbit := congrArg (fun v : u64 => v.getLsbD i.val) h
  simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
  exact exists_of_orMask_getLsbD tbl p f i hbit

def obsCovers (tbl : Vector u64 64) (p : Nat → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def orMaskRows {α : Type} (f : α → u64) (rows : List α) (acc : u64) : Bool :=
  if acc == BitVec.allOnes 64 then true
  else match rows with
  | [] => false
  | x :: rest => orMaskRows f rest (acc ||| f x)

lemma orMaskRows_sound {α : Type} (f : α → u64) (rows : List α) (acc : u64)
    (h : orMaskRows f rows acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨ ∃ x ∈ rows, (f x).getLsbD j.val = true := by
  have hfull : ∀ acc : u64, acc = BitVec.allOnes 64 → acc.getLsbD j.val = true := by
    rintro _ rfl
    rw [BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
  induction rows generalizing acc with
  | nil =>
    unfold orMaskRows at h
    split_ifs at h with hall
    exact Or.inl (hfull _ (beq_iff_eq.mp hall))
  | cons x rest ih =>
    unfold orMaskRows at h
    split_ifs at h with hall
    · exact Or.inl (hfull _ (beq_iff_eq.mp hall))
    · rcases ih _ h with hacc | ⟨y, hy, hyj⟩
      · rw [BitVec.getLsbD_or, Bool.or_eq_true] at hacc
        exact hacc.imp id fun hcur => ⟨x, List.mem_cons_self .., hcur⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyj⟩

def oddObsTable : Vector u64 64 := #v[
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

lemma oddObsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (batchIdx 64 0 (by decide) r)) =
      oddObsTable[batchIdx 64 0 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (batchIdx 64 16 (by decide) r)) =
      oddObsTable[batchIdx 64 16 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (batchIdx 64 32 (by decide) r)) =
      oddObsTable[batchIdx 64 32 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (batchIdx 64 48 (by decide) r)) =
      oddObsTable[batchIdx 64 48 (by decide) r] := by decide +kernel

lemma oddObsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = oddObsTable[r] :=
  seed64_table_eq _ _ oddObsTable_eq_00_16 oddObsTable_eq_16_32 oddObsTable_eq_32_48 oddObsTable_eq_48_64

def oddObsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r < 16)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r ∧ r < 48)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (16 ≤ r ∧ r < 32)) (fun x => ~~~x) &&
  (List.range 64).all (fun l =>
    obsCovers tbl (fun r x => x.getLsbD l ^^ decide (32 ≤ r)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l ^^ decide (16 ≤ r ∧ r < 48)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => decide (r < 32) && x.getLsbD l) (fun x => x) &&
    ((orMaskAux tbl (fun r _ => decide (r < 16))
      (fun x => if x.getLsbD l then ~~~x else x) 64 ||| BitVec.twoPow 64 l) ==
      BitVec.allOnes 64))

lemma oddObsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (hlow : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : oddObsTableCheck tbl = true) :
    OddParityObsProps obs := by
  simp only [oddObsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hcov
  obtain ⟨⟨⟨hB0, hB1⟩, hB0hi⟩, hpair⟩ := hcov
  have hpair (i : Fin 64) := hpair i.val i.isLt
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
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  refine ⟨⟨
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip false i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip true i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i j _ hS hij => ?_⟩, hlow,
    fun h i hh => ?_, fun a m i j ha hm => ?_, fun l i x hx => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_or_twoPow tbl _ _ hij (hpair i).2
    have hr : r.val < 16 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp => ?_, ?_⟩
    · exact seed64_getLsbD_highConst (hS p hp)
        (decide_eq_false (by omega)) (decide_eq_false (by omega))
    rw [heq r, getLsbD_eq_not_of_ite_not hb]
    exact Bool.self_ne_not _
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, seed64_getLsbD_hi_of_lt hr.2 hh,
      by rw [heq r]; exact getLsbD_false_of_not hb⟩
    rw [seed64_getLsbD_four, decide_eq_true (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, seed64_getLsbD_hi_of_lt hp.1 ha, seed64_getLsbD_hi_of_lt hp.1 hm,
      by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
  · rcases (show x.val = 4 ∨ 5 ≤ x.val by omega) with hx4 | hx5
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.2 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [hx4, seed64_getLsbD_four, heq r]
      exact Bool.xor_iff_ne.mp hp
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.1 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [seed64_getLsbD_hi r x hx5, heq r]
      exact Bool.xor_iff_ne.mp hp

lemma decorationSeed_empirical_props : OddParityObsProps (decorationObs 1 0) :=
  oddObsTableCheck_sound (decorationObs_low4 1 0) oddObsTable_eq
    (show oddObsTableCheck oddObsTable = true by decide +kernel)

def evenObsTable : Vector u64 64 := #v[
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

lemma evenObsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (batchIdx 64 0 (by decide) r)) =
      evenObsTable[batchIdx 64 0 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (batchIdx 64 16 (by decide) r)) =
      evenObsTable[batchIdx 64 16 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (batchIdx 64 32 (by decide) r)) =
      evenObsTable[batchIdx 64 32 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (batchIdx 64 48 (by decide) r)) =
      evenObsTable[batchIdx 64 48 (by decide) r] := by decide +kernel

lemma evenObsTable_eq : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = evenObsTable[r] :=
  seed64_table_eq _ _ evenObsTable_eq_00_16 evenObsTable_eq_16_32 evenObsTable_eq_32_48 evenObsTable_eq_48_64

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

lemma neTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[batchIdx 48 0 (by decide) r] =
      neTable[batchIdx 48 0 (by decide) r] := by decide +kernel

lemma neTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[batchIdx 48 16 (by decide) r] =
      neTable[batchIdx 48 16 (by decide) r] := by decide +kernel

lemma neTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[batchIdx 48 32 (by decide) r] =
      neTable[batchIdx 48 32 (by decide) r] := by decide +kernel

lemma neTable_eq : ∀ r : Fin 48, decorationObs 1 1 neSeeds[r] = neTable[r] := by
  intro r
  have := r.isLt
  by_cases h16 : r.val < 16
  · obtain ⟨s, rfl⟩ := exists_batchIdx_eq 0 (by decide) r (by omega) h16
    exact neTable_eq_00_16 s
  by_cases h32 : r.val < 32
  · obtain ⟨s, rfl⟩ := exists_batchIdx_eq 16 (by decide) r (by omega) h32
    exact neTable_eq_16_32 s
  obtain ⟨s, rfl⟩ := exists_batchIdx_eq 32 (by decide) r (by omega) (by omega)
  exact neTable_eq_32_48 s

def evenObsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r < 32)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (r < 32)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r)) (fun x => x) &&
  (List.range 5).all (fun b₀ =>
    ((orMaskAux tbl (fun r _ => decide (r < 32) && !r.testBit b₀) (fun x => x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (r < 32) && r.testBit b₀) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (32 ≤ r) && !(r - 32).testBit b₀) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask)) &&
  (List.range 64).all (fun l =>
    obsCovers tbl (fun r x => decide (32 ≤ r) && !x.getLsbD l) (fun x => ~~~x) &&
    obsCovers tbl (fun r _ => decide (r < 32)) (fun x => if x.getLsbD l then x else ~~~x) &&
    obsCovers tbl (fun r _ => decide (32 ≤ r)) (fun x => if x.getLsbD l then x else ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l ^^ decide (32 ≤ r)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => !(x.getLsbD l ^^ decide (32 ≤ r))) (fun x => ~~~x) &&
    ((orMaskAux tbl (fun r _ => decide (r < 32))
      (fun x => if x.getLsbD l then ~~~x else x) 64 ||| BitVec.twoPow 64 l) ==
      BitVec.allOnes 64) &&
    ((orMaskAux tbl (fun r x => decide (r < 32) && x.getLsbD l)
      (fun x => ~~~x) 64 ||| BitVec.twoPow 64 l) == BitVec.allOnes 64) &&
    obsCovers tbl (fun r x => decide (r < 32) && x.getLsbD l) (fun x => x)) &&
  (List.range 64).all (fun l => [false, true].all fun x => [false, true].all fun y =>
    (orMaskAux tbl (fun r v => decide (32 ≤ r) && (v.getLsbD l == x))
      (fun v => if y then v else ~~~v) 64 ||| BitVec.twoPow 64 l) == BitVec.allOnes 64)

def checkNeObsEq (tbl : Vector u64 64) : Bool :=
  (List.range 64).all fun l =>
    let rows := ((List.range 64).filter fun r =>
      tbl[r]!.getLsbD l ^^ decide (32 ≤ r)).map fun r => tbl[r]!
    (List.range 64).all fun i =>
      orMaskRows (fun x => if x.getLsbD i then x else ~~~x) rows 0#64

lemma checkNeObsEq_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkNeObsEq tbl = true) :
    ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
      (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val := by
  intro k l i j hk
  simp only [checkNeObsEq, List.all_eq_true, List.mem_range] at hchk
  have hli := hchk l.val l.isLt i.val i.isLt
  rcases orMaskRows_sound _ _ 0#64 hli j with h0 | ⟨x, hx, hcur⟩
  · simp at h0
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hr64 : r < 64 := List.mem_range.mp (List.mem_filter.mp hr).1
    let rf : Fin 64 := ⟨r, hr64⟩
    refine ⟨seed64 rf, ?_, ?_⟩
    · rw [heq rf, seed64_getLsbD_hi rf k hk]
      have := (List.mem_filter.mp hr).2
      simpa [rf, hr64] using Bool.xor_iff_ne.mp this
    · rw [heq rf]
      simpa [rf, hr64] using (getLsbD_eq_of_ite_not hcur).symm

def checkXorZero (tbl : Vector u64 64) : Bool :=
  let rows := (List.range 64).map fun r => (decide (32 ≤ r), tbl[r]!)
  (List.range 64).all fun l =>
    (List.range 64).all fun p =>
      if p ≤ l then true
      else orMaskRows (fun q => if (q.2.getLsbD l ^^ q.2.getLsbD p) ^^ q.1 then ~~~q.2 else 0#64)
        rows 0#64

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
    simp only [checkXorZero, List.all_eq_true, List.mem_range] at hchk
    have hlp' := hchk l.val l.isLt p.val p.isLt
    simp only [show ¬ p.val ≤ l.val by omega, ↓reduceIte] at hlp'
    rcases orMaskRows_sound _ _ 0#64 hlp' i with h0 | ⟨q, hq, hcur⟩
    · simp at h0
    · obtain ⟨hc, hi0⟩ := getLsbD_of_ite_not_zero hcur
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have hr64 : r < 64 := List.mem_range.mp hr
      let rf : Fin 64 := ⟨r, hr64⟩
      refine ⟨seed64 rf, ?_, ?_⟩
      · rw [heq rf, seed64_getLsbD_hi rf k hk]
        simpa [rf, hr64] using Bool.xor_iff_ne.mp hc
      · rw [heq rf]
        simpa [rf, hr64] using hi0
  intro k l p i hk hne
  rcases hne.lt_or_gt with h | h
  · exact hlt k l p i hk h
  · obtain ⟨w, hw, hi0⟩ := hlt k p l i hk h
    exact ⟨w, by rwa [Bool.xor_comm], hi0⟩

def checkNeTable (seeds tbl : Vector u64 48) : Bool :=
  let rows := (List.range 48).map fun r => (seeds[r]!, tbl[r]!)
  (List.range 64).all fun a =>
    if a < 5 then true
    else (List.range 64).all fun m =>
      if m ≤ a then true
      else orMaskRows (fun q => if q.1.getLsbD a ^^ q.1.getLsbD m then ~~~q.2 else 0#64)
        rows 0#64

lemma checkNeTable_sound {obs : u64 → u64} {seeds tbl : Vector u64 48}
    (heq : ∀ r : Fin 48, obs seeds[r] = tbl[r])
    (hchk : checkNeTable seeds tbl = true) :
    ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
  have hlt : ∀ (a m l : Fin 64), 5 ≤ a.val → a.val < m.val → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
    intro a m l ha ham
    simp only [checkNeTable, List.all_eq_true, List.mem_range] at hchk
    have ha' := hchk a.val a.isLt
    simp only [show ¬ a.val < 5 by omega, ↓reduceIte, List.all_eq_true, List.mem_range] at ha'
    have ham' := ha' m.val m.isLt
    simp only [show ¬ m.val ≤ a.val by omega, ↓reduceIte] at ham'
    rcases orMaskRows_sound _ _ 0#64 ham' l with h0 | ⟨p, hp, hcur⟩
    · simp at h0
    · obtain ⟨hc, hl0⟩ := getLsbD_of_ite_not_zero hcur
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have hr48 : r < 48 := List.mem_range.mp hr
      let rf : Fin 48 := ⟨r, hr48⟩
      refine ⟨seeds[rf], ?_, ?_⟩
      · simpa [rf, hr48] using Bool.xor_iff_ne.mp hc
      · rw [heq rf]
        simpa [rf, hr48] using hl0
  intro a m l ha hm hne
  rcases hne.lt_or_gt with h | h
  · exact hlt a m l ha h
  · obtain ⟨w, hw, hl0⟩ := hlt m a l hm h
    exact ⟨w, hw.symm, hl0⟩

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

def ObsAffine.evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def bitWeight (v : u64) : ℕ :=
  (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)).card

lemma bitWeight_xor_twoPow_le (v : u64) (i : Fin 64) :
    bitWeight (v ^^^ BitVec.twoPow 64 i.val) ≤ bitWeight v + 1 := by
  unfold bitWeight
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_insert_le i _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    BitVec.getLsbD_xor, twoPow_getLsbD] at ht ⊢
  by_cases hti : t = i
  · exact Or.inl hti
  · simp only [decide_eq_false hti, Bool.xor_false] at ht
    exact Or.inr ht

lemma bitWeight_three_le (i₀ i₁ i₂ : Fin 64) :
    bitWeight (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
      BitVec.twoPow 64 i₂.val) ≤ 3 := by
  have h0 : bitWeight 0#64 = 0 := by simp [bitWeight]
  have h1 := bitWeight_xor_twoPow_le 0#64 i₀
  rw [BitVec.zero_xor, h0] at h1
  have h2 := bitWeight_xor_twoPow_le (BitVec.twoPow 64 i₀.val) i₁
  have h3 := bitWeight_xor_twoPow_le (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) i₂
  omega

lemma bitWeight_four_le (i₀ i₁ i₂ i₃ : Fin 64) :
    bitWeight (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
      BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val) ≤ 4 := by
  have h3 := bitWeight_three_le i₀ i₁ i₂
  have h4 := bitWeight_xor_twoPow_le
    (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val) i₃
  omega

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

structure DualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 = BitVec.twoPow 64 j.val
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = u64c.getLsbD j.val
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65c.getLsbD j.val
  weight_u64 : 5 ≤ bitWeight u64c
  weight_u65 : 5 ≤ bitWeight u65c
  weight_xor : 5 ≤ bitWeight (u64c ^^^ u65c)

def checkDualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Bool :=
  (List.range 64).all (fun j =>
    obsRowCombAux tbl rows[j]! 64 == BitVec.twoPow 64 j &&
      gf2InnerProduct rows[j]! (BitVec.allOnes 64) == u64c.getLsbD j &&
      gf2InnerProduct rows[j]! obsVHi == u65c.getLsbD j) &&
  decide (5 ≤ bitWeight u64c) &&
  decide (5 ≤ bitWeight u65c) &&
  decide (5 ≤ bitWeight (u64c ^^^ u65c))

lemma checkDualCert_sound {tbl rows : Vector u64 64} {u64c u65c : u64}
    (h : checkDualCert tbl rows u64c u65c = true) : DualCert tbl rows u64c u65c := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, h64⟩, h65⟩, hx⟩ := h
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, h64, h65, hx⟩
  · simpa using (hj j.val j.isLt).1.1
  · simpa using (hj j.val j.isLt).1.2
  · simpa using (hj j.val j.isLt).2

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u64c u65c : u64}
    (hc : DualCert tbl rows u64c u65c) (f : ObsAffine) (hcard : bitWeight f.mask ≤ 4)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hbit : ∀ j : Fin 64,
      f.mask.getLsbD j.val = ((f.c1 && u64c.getLsbD j.val) ^^ (f.chi && u65c.getLsbD j.val)) := by
    intro j
    have hs := obsLin_swap tbl f h rows[j]
    rw [hc.rowComb j, hc.dot_allOnes j, hc.dot_vHi j, gf2Dot_unit_right f.mask j] at hs
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c)) _ _ _ hs
  have hweight : ∀ V : u64, 5 ≤ bitWeight V →
      (∀ t : Fin 64, f.mask.getLsbD t.val = V.getLsbD t.val) → False := fun V hV hm => by
    rw [BitVec.eq_of_getLsbD_eq fun t ht => hm ⟨t, ht⟩] at hcard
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

lemma DualCert.affine_ne_highBit {obs : u64 → u64} {tbl rows : Vector u64 64} {u64c u65c : u64}
    (hc : DualCert tbl rows u64c u65c) (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    {mask : u64} (hmask : bitWeight mask ≤ 4) (c : Bool) {k : Fin 64} (hk : 5 ≤ k.val) :
    ∃ w : u64, w.getLsbD k.val ≠ (gf2InnerProduct mask (obs w) ^^ c) := by
  by_contra hno
  push Not at hno
  have h0 := hc.lin_indep ⟨mask, c, true⟩ hmask fun r => by
    have hr := hno (seed64 r)
    rw [heq r, seed64_getLsbD_hi r k hk] at hr
    simp only [ObsAffine.evalRow, Bool.true_and]
    rw [← hr, Bool.xor_self]
  exact Bool.noConfusion (congrArg ObsAffine.chi h0)

lemma evenObsTableCheck_sound {obs : u64 → u64} {tbl rows : Vector u64 64} {u64c u65c : u64}
    {seeds neTbl : Vector u64 48}
    (hlow : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hneEq : ∀ r : Fin 48, obs seeds[r] = neTbl[r])
    (hcov : evenObsTableCheck tbl = true)
    (hneObsEq : checkNeObsEq tbl = true)
    (hxorZero : checkXorZero tbl = true)
    (hneTbl : checkNeTable seeds neTbl = true)
    (hdual : checkDualCert tbl rows u64c u65c = true) :
    EvenParityObsProps obs := by
  have hdual' := checkDualCert_sound hdual
  simp only [evenObsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hcov
  obtain ⟨⟨⟨⟨⟨⟨hLo1, hLo0⟩, hHi0⟩, hHi1⟩, hLow5⟩, hPair⟩, hNe⟩ := hcov
  have hLow5 (b₀ : Fin 5) := hLow5 b₀.val b₀.isLt
  have hPair (i : Fin 64) := hPair i.val i.isLt
  have hNe (i : Fin 64) := hNe i.val i.isLt
  refine ⟨⟨fun S i _ hS => ?_, fun S i _ hS => ?_, fun S i j _ hS hij => ?_⟩, hlow,
    fun S i _ hS => ?_, fun S i _ hS => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_, fun b₀ m i hb₀ hm hi => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_,
    fun S i j _ hS => ?_, fun b k i j hk => ?_, fun c k l i hk => ?_,
    checkNeObsEq_sound heq hneObsEq,
    checkXorZero_sound heq hxorZero,
    fun S l i _ hS hli => ?_,
    checkNeTable_sound hneEq hneTbl,
    fun S i j x y _ hS hij => ?_, fun S i j _ hS => ?_, fun k i₀ i₁ i₂ c hk => ?_,
    fun k i₀ i₁ i₂ i₃ c hk => ?_,
    fun a m i₀ i₁ i₂ ha hm h01 h02 h12 => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo1 i
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_lt (of_decide_eq_true hp) (hS p hpS),
      by rw [heq r]; exact hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi0 i
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_ge (of_decide_eq_true hp) (hS p hpS),
      by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨⟨⟨_, hP6⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_or_twoPow tbl _ _ hij hP6
    refine ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_lt (of_decide_eq_true hp) (hS p hpS), ?_⟩
    rw [heq r, getLsbD_eq_not_of_ite_not hb]
    exact Bool.self_ne_not _
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo0 i
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_lt (of_decide_eq_true hp) (hS p hpS),
      by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_ge (of_decide_eq_true hp) (hS p hpS),
      by rw [heq r]; exact hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_and_hiMask tbl _ _ hi (hLow5 ⟨b₀.val, hb₀⟩).1.1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    refine ⟨seed64 r, ?_, fun p hpS => seed64_getLsbD_hi_of_lt hp.1 (hS p hpS),
      by rw [heq r]; exact hb⟩
    rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_and_hiMask tbl _ _ hi (hLow5 ⟨b₀.val, hb₀⟩).1.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, seed64_getLsbD_hi_of_lt hp.1 hm,
      by rw [heq r]; exact getLsbD_false_of_not hb⟩
    rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_and_hiMask tbl _ _ hi (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, fun p hpS => seed64_getLsbD_hi_of_ge hp.1 (hS p hpS),
      by rw [heq r]; exact getLsbD_false_of_not hb⟩
    rw [seed64_getLsbD_lo_hi r hp.1 b₀.val hb₀]; exact hp.2
  · obtain ⟨_, hP8⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP8 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_lt hp.1 (hS p hpS),
      by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
  · cases b
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, hP2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP2 j
      exact ⟨seed64 r, seed64_getLsbD_hi_of_lt (of_decide_eq_true hp) hk,
        by rw [heq r]; exact (getLsbD_eq_of_ite_not hb).symm⟩
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hP3⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP3 j
      exact ⟨seed64 r, seed64_getLsbD_hi_of_ge (of_decide_eq_true hp) hk,
        by rw [heq r]; exact (getLsbD_eq_of_ite_not hb).symm⟩
  · cases c
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP4⟩, _⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP4 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [heq r, seed64_getLsbD_hi r k hk, Bool.xor_false]
      exact Bool.xor_iff_ne.mp hp
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hP5⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP5 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [heq r, seed64_getLsbD_hi r k hk]
      exact (by decide : ∀ x y : Bool, (!(x ^^ y)) = true → (x ^^ true) ≠ y) _ _ hp
  · obtain ⟨⟨_, hP7⟩, _⟩ := hPair l
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_or_twoPow tbl _ _ hli hP7
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_lt hp.1 (hS p hpS),
      by rw [heq r]; exact hp.2, by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_or_twoPow tbl _ _ hij
      (hNe i x (by cases x <;> simp) y (by cases y <;> simp))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_ge hp.1 (hS p hpS),
      by rw [heq r]; exact hp.2, by rw [heq r]; exact getLsbD_eq_of_ite_not hb⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨hP1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP1 j
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    exact ⟨seed64 r, fun p hpS => seed64_getLsbD_hi_of_ge hp.1 (hS p hpS),
      by rw [heq r]; exact hp.2, by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨w, hw⟩ := hdual'.affine_ne_highBit heq
      ((bitWeight_three_le i₀ i₁ i₂).trans (by decide)) c hk
    exact ⟨w, by simpa only [gf2Dot_xor, gf2Dot_unit] using hw⟩
  · obtain ⟨w, hw⟩ := hdual'.affine_ne_highBit heq (bitWeight_four_le i₀ i₁ i₂ i₃) c hk
    exact ⟨w, by simpa only [gf2Dot_xor, gf2Dot_unit] using hw⟩
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, false, false⟩
    have h0 := hdual'.lin_indep f ((bitWeight_three_le i₀ i₁ i₂).trans (by decide)) fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r a ha, seed64_getLsbD_hi r m hm, Bool.xor_self] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.false_and, Bool.xor_false]
      exact hr.symm
    have hm0 := congrArg (fun x : ObsAffine => x.mask.getLsbD i₀.val) h0
    simp only [f, BitVec.getLsbD_xor, twoPow_getLsbD, decide_true,
      decide_eq_false h01, decide_eq_false h02, Bool.xor_false] at hm0
    rw [show (0 : ObsAffine).mask.getLsbD i₀.val = false from BitVec.getLsbD_zero] at hm0
    exact Bool.noConfusion hm0

lemma decorationSeed11_empirical_props : EvenParityObsProps (decorationObs 1 1) :=
  evenObsTableCheck_sound (decorationObs_low5 1 1 rfl) evenObsTable_eq neTable_eq
    (show evenObsTableCheck evenObsTable = true by decide +kernel)
    (show checkNeObsEq evenObsTable = true by decide +kernel)
    (show checkXorZero evenObsTable = true by decide +kernel)
    (show checkNeTable neSeeds neTable = true by decide +kernel)
    (show checkDualCert evenObsTable dualRows u64Cert u65Cert = true by decide +kernel)

theorem decorationObsProps_1_0 : DecorationObsProps 1 0 := by
  simpa [DecorationObsProps] using decorationSeed_empirical_props

theorem decorationObsProps_1_1 : DecorationObsProps 1 1 := by
  simpa [DecorationObsProps] using decorationSeed11_empirical_props

structure OddParityInv extends InvCircuit where
  hobs : OddParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

lemma binGate_of_obsGate {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hr : r ∈ gatesOf c .obs) :
    ∃ G : BinGate c.program r,
      (wireClass c G.lhs).hasGuess = false ∧ (wireClass c G.rhs).hasGuess = false := by
  have hrO := mem_gatesOf.mp hr
  obtain ⟨G⟩ := binGate_of_nonconst c r (by simp [hrO])
  exact ⟨G, Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))⟩

lemma notMem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k k' : WireClass} {x : Fin 64}
    (hx : x ∈ outputsOf c k) (hk : k ≠ k') : x ∉ outputsOf c k' :=
  fun h => hk ((mem_outputsOf.mp hx).symm.trans (mem_outputsOf.mp h))

lemma eq_natAdd_of_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} (hG : (gatesOf c .guess).card = 0)
    {u : Wire (64 + D) c.size} (hu : wireClass c u = .guess) :
    ∃ j : Fin D, u = .input (Fin.natAdd 64 j) := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · rw [wireClass_castAdd] at hu; cases hu
  · exact ⟨j, rfl⟩
  · exact absurd (mem_gatesOf.mpr hu) (Finset.card_eq_zero.mp hG ▸ Finset.notMem_empty q)

lemma InvCircuit.exists_output_of_digit (I : InvCircuit) (hG : (gatesOf I.c .guess).card = 0)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card) (j : Fin (digitWidth I.rs)) :
    ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := by
  have huniv : guessInIndices I.c = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_guessInIndices I.c I.outputs_injective hG, Fintype.card_fin]
    exact (digitWidth_of_prod_eq_two_pow I.rs _ hprod).symm)
  have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hk, hi⟩ := hobs.hiBit_zero_obs_false k i hk5
  have hw := h w
  rw [hi, Bool.not_false, hk] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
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
  · have hm5 : 5 ≤ m.val := by have := Fin.val_ne_of_ne ham; omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_ne_xor_seedBits_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  by_cases ha4 : 4 ≤ a.val
  · by_cases hm4 : 4 ≤ m.val
    · obtain ⟨w, hwa, hwm, hi⟩ := hobs.highPair_flip false ha4 hm4 i
      have hw := h w
      rw [hi, hwa, hwm] at hw
      exact Bool.noConfusion hw
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt4 i m a (by omega) ha4 fun w => by rw [h w, Bool.xor_comm]
  · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt4 i a m (by omega) (by omega) h

lemma obs_xor_and_ne_highBit_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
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
    have hsO : s ∈ gatesOf I.c .obs :=
      (Finset.mem_union.mp hsG).resolve_left fun h => hconst (mem_gatesOf.mp h)
    obtain ⟨G, hl, hr'⟩ := binGate_of_obsGate I.c hsO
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
  obtain ⟨G, hl, hr'⟩ := binGate_of_obsGate I.c hr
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
    · exact (obs_xor_and_ne_highBit_odd I.hobs l i k hk _ fun w => by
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
    · exact (not_const_highBit k b fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_and_ne_highBit i k hk (fun w => (I.obs w).getLsbD j.val) fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_xor_obs_ne_highBit i j k hk fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
  · exact (not_const_highBit k false fun w => by
      rw [hval w, hisXor, hsEq, hs'Eq, boolBin_true, Bool.xor_self]).elim

lemma obs_high_output_pair_impossible (I : OddParityInv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) : False := by
  have hlt' : ra.val < rb.val := hlt
  have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt I.hsize
  have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < ra)).card ≤ 1 :=
    Finset.card_le_one.mpr fun s hs s' hs' => by
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
  obtain ⟨⟨isXor, v, v', hvlt, hv'lt, _, htr⟩, hl, hr'⟩ := binGate_of_obsGate I.c hrb
  have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v) (I.tr w v') :=
    fun w => (I.tr_gate_of_output houtb w).symm.trans (htr (I.env w))
  rcases obsGate_high_output_eq_four_or_tripleXor I hka houta hra hsmall with
      ⟨hka4, κ, hκ, hκlt⟩ | ⟨s, -, hslt, l, i, j, hsval, hraVal⟩
  · have hκlt' : κ.val < ra.val := hκlt
    have hkb5 : 5 ≤ kb.val := by have := Fin.val_ne_of_ne hkab; omega
    let b₀ : Bool := I.tr 0#64 (.gate κ)
    have hκval : ∀ w : u64, I.tr w (.gate κ) = b₀ := fun w =>
      trace_const_of_empty_support I.c (.gate κ) (mem_gatesOf.mp hκ) (I.env w) (I.env 0#64)
    have hraval : ∀ w : u64, I.tr w (.gate ra) = w.getLsbD 4 := fun w => by
      rw [I.tr_gate_of_output houta, hka4]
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
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD_self kb] at h0
      exact Bool.noConfusion h0
    | false =>
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v') fun w => by
          rw [htrB, boolBin_false, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v) fun w => by
          rw [htrB, boolBin_false, I.tr_obs, Bool.and_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD_self kb] at h0
      exact Bool.noConfusion h0
  · have hslt' : s.val < ra.val := hslt
    have hinput : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ g : Fin I.c.size, u = .gate g → g < rb) → (wireClass I.c u).hasGuess = false →
        (∃ p : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD p.val) ∨
          (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∨
          ∀ w : u64, I.tr w u = w.getLsbD ka.val := by
      intro u hult hu
      rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨g, rfl, _⟩
      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
      · have hglt : g.val < rb.val := hult g rfl
        by_cases hg0 : g.val = 0
        · rw [show g = s from Fin.ext (by omega)]
          exact Or.inr (Or.inl hsval)
        · rw [show g = ra from Fin.ext (by omega)]
          exact Or.inr (Or.inr (I.tr_gate_of_output houta))
    have hobsIn : ∀ {u u' : Wire (64 + digitWidth I.rs) I.c.size},
        (∃ p : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD p.val) →
        ((∃ p : Fin 64, ∀ w : u64, I.tr w u' = (I.obs w).getLsbD p.val) ∨
          (∀ w : u64, I.tr w u' = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∨
          ∀ w : u64, I.tr w u' = w.getLsbD ka.val) →
        (∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w u) (I.tr w u')) → False := by
      rintro u u' ⟨p, hp⟩ hu' heq
      cases isXor
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w u') fun w => by
          rw [heq w, boolBin_false, hp w]
      rcases hu' with ⟨q, hq⟩ | hX | hK
      · exact I.hobs.obs_xor_obs_ne_highBit p q kb hkb fun w => by
          rw [heq w, boolBin_true, hp w, hq w]
      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p l kb ka hkb hka hkab.symm fun w => by
          rw [heq w, hraVal w, boolBin_true, hp w, hX w]
          exact (by decide : ∀ a b c : Bool, (a ^^ b) = ((a ^^ c) ^^ (b ^^ c))) _ _ _
      · exact I.hobs.obs_bin_seedBit_impossible hkb hka true fun w => by
          rw [heq w, hp w, hK w]
    have hxorIn : ∀ {u u' : Wire (64 + digitWidth I.rs) I.c.size},
        (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) →
        (∀ w : u64, I.tr w u' = w.getLsbD ka.val) →
        (∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w u) (I.tr w u')) → False := by
      intro u u' hX hK heq
      cases isXor
      · exact highBit_ne_bit_and hkab (fun w => I.tr w u) fun w => by
          rw [heq w, hK w, boolBin_false, Bool.and_comm]
      · obtain ⟨w, hk0, hl1⟩ := I.hobs.highBit_zero_obs_true hkb l
        have h := heq w
        rw [hX w, hK w, hraVal w, boolBin_true, hk0, hl1] at h
        exact (by decide : ∀ a : Bool, false ≠ (a ^^ (true ^^ a))) _ h
    have hcomm : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v') (I.tr w v) := fun w => by
      rw [htrB w, boolBin_comm]
    rcases hinput v hvlt hl with hv | hv | hv
    · exact hobsIn hv (hinput v' hv'lt hr') htrB
    all_goals rcases hinput v' hv'lt hr' with hv' | hv' | hv'
    · exact hobsIn hv' (Or.inr (Or.inl hv)) hcomm
    · cases isXor
      · exact I.hobs.obs_xor_obs_ne_highBit i j kb hkb fun w => by
          rw [htrB w, hv w, hv' w, boolBin_false, Bool.and_self]
      · exact not_const_highBit kb false fun w => by
          rw [htrB w, hv w, hv' w, boolBin_true, Bool.xor_self]
    · exact hxorIn hv hv' htrB
    · exact hobsIn hv' (Or.inr (Or.inr hv)) hcomm
    · exact hxorIn hv' hv hcomm
    · exact highBit_ne_boolBin_bits hkab hkab isXor fun w => by rw [htrB w, hv w, hv' w]

lemma obsGate_size1_ne_xor_highSeedBits (I : OddParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val)
    (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst := const_ne_xor_bits ham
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
  obtain ⟨⟨isXor, v, v', hlt, hlt', _, htr⟩, hl, hr'⟩ := binGate_of_obsGate I.c hr'O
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
    · exact obs_and_ne_xor_highBits_odd I.hobs p q a m ham ha hm fun w => by
        simpa [hp w, hq w, boolBin_false] using hbin w
    · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
        simpa [hp w, hq w, boolBin_true] using hbin w
  · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
  · exact hobsConst isXor q b₁ fun w => by
      rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
  · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

lemma classify_circuit_odd (I : OddParityInv) :
    OddCovered I.toInvCircuit ∨ OddOneSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum := I.toInvCircuit.card_outputs_classes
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
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨r₁, hr₁, ho₁⟩ := high_obs_output_is_gate I k₁ hk₁
    obtain ⟨r₂, hr₂, ho₂⟩ := high_obs_output_is_gate I k₂ hk₂
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact (obs_high_output_pair_impossible I h4₁ h4₂ hne ho₁ ho₂ hr₁ hr₂ h).elim
    · exact (hne (I.outputs_injective (ho₁.trans ho₂.symm))).elim
    · exact (obs_high_output_pair_impossible I h4₂ h4₁ (Ne.symm hne) ho₂ ho₁ hr₂ hr₁ h).elim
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
        have hpair : ({s, r} : Finset (Fin I.c.size)) ⊆ gatesOf I.c .obs :=
          Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr)
        have hGo2 : 2 ≤ (gatesOf I.c .obs).card :=
          Finset.card_pair hsr.ne ▸ Finset.card_le_card hpair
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
          have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf I.c .obs)
            (fun y : Fin 64 => 4 ≤ y.val)
          have hsub : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) ⊆ lowBits 4 :=
            fun y hy => mem_lowBits.mpr (by have := (Finset.mem_filter.mp hy).2; omega)
          have hcard4 := card_lowBits (n := 4) (by decide)
          have heq4 := Finset.eq_of_subset_of_card_le hsub
            (by change T.card + _ = _ at hsplit; omega)
          intro x hx
          by_contra hlt4
          exact hx (Finset.mem_filter.mp (heq4 ▸ mem_lowBits.mpr (by omega))).1
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_mix, hr_mix, ha⟩ := S_mix_output_is_gate I.c a haS
        have hmin : IsLeast ↑(gatesOf I.c .mix) r_mix :=
          ⟨hr_mix, fun q hq => by
            rw [Finset.card_le_one.mp (le_of_eq hGm_eq1) q hq r_mix hr_mix]⟩
        obtain ⟨G, huObs, huGuess⟩ := earliestMixGate_inputs I.c hmin
        obtain ⟨j_g, hj_g⟩ := eq_natAdd_of_guess hGg_eq0 huGuess
        obtain ⟨m, hmS, hm⟩ := I.exists_output_of_digit hGg_eq0 hprod_eq j_g
        have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf haS (by simp)
        have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf hmS (by simp)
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
            (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hsr.ne, hGo_eq2])).symm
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
    · exact Or.inl ⟨by rw [h58] at hcap ⊢; omega, by omega, hC1⟩
    · have hTcard : T.card = 0 := by
        by_contra hTne
        obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hTne)
        have hnc : 1 ≤ (gatesOf I.c .const).card :=
          (hC1 k₀ (Finset.mem_filter.mp hk₀).1 (Finset.mem_filter.mp hk₀).2).2
        have h_need_seven : 7 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
        have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
        omega
      have hsub : outputsOf I.c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra h
          exact Finset.notMem_empty k
            (Finset.card_eq_zero.mp hTcard ▸ Finset.mem_filter.mpr ⟨hk, by omega⟩))
      have hcard4 := card_lowBits (n := 4) (by decide)
      have hSobs4 : (outputsOf I.c .obs).card = 4 := by have := Finset.card_le_card hsub; omega
      have hSmix3 : (outputsOf I.c .mix).card = 3 := by omega
      have h57 : (outputsOf I.c .guess).card = 57 := by omega
      exact Or.inr ⟨by rw [h57]; exact hle,
        Finset.eq_of_subset_of_card_le hsub (by omega), hSmix3⟩

lemma covered_impossible_odd (I : OddParityInv) (h : OddCovered I.toInvCircuit) : False := by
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
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    have hNotObsHigh : 1 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .guess).card →
        ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 4 ≤ k.val := fun h_obs_or_guess k hk => by
      by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
      · rw [hobsEq5 h4, mem_lowBits] at hk; omega
      · have h_obs_ge_four : 4 ≤ (outputsOf I.c .obs).card := by omega
        rw [Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega), mem_lowBits] at hk; omega
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    have hbase : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w uObs) (I.tr w uGuess) :=
      fun w => (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        obtain ⟨j, rfl⟩ := eq_natAdd_of_guess hGg huGuess
        obtain ⟨m, hmS, hm⟩ := I.exists_output_of_digit hGg h.prod_eq j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf hmS (by simp)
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
            omega
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by rw [hbase w, I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits_odd I.hobs i a m hPairHigh fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have h4 := hNotObsHigh (by omega)
        have h_no_const : (gatesOf I.c .const).card = 0 := by omega
        have hGg_le1 : (gatesOf I.c .guess).card ≤ 1 := by omega
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
          h.prod_eq (Finset.card_eq_zero.mp h_no_const) 1 hGg_le1 le_rfl uGuess huGuess
        have hGuessHigh : ∀ k ∈ S, 4 ≤ k.val := fun k hk =>
          h4 k (notMem_outputsOf (hSsub hk) (by simp))
        exact I.hobs.obs_bin_zeroOnLow_ne_highBit (h4 a haO) isXor (fun w => I.tr w uGuess)
          S hScard hGuessHigh hZ
          (fun w => by rw [hbase w, I.tr_obs])
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hobsLe1 : (gatesOf I.c .obs).card ≤ 1 := by omega
      have hGo1 : (gatesOf I.c .obs).card = 1 :=
        le_antisymm hobsLe1 (Finset.card_pos.mpr ⟨r', hr'O⟩)
      have hGg : (gatesOf I.c .guess).card = 0 := by omega
      have h4 := hNotObsHigh (by omega)
      obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
      have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf hmS (by simp)
      have hmain : ∀ w : u64,
          w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
        rw [hbase w, hmw w]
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
      omega
    have hobsSet : outputsOf I.c .obs = lowBits 4 :=
      Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega)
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
      obtain ⟨m, hm, hmo⟩ := I.exists_output_of_digit hGguess h.prod_eq j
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
        exact not_const_highBit a false fun w => by rw [hval w, boolBin_true, Bool.xor_self]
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
              exact (by decide : ∀ p q x : Bool, (p ^^ q) = (((p ^^ x) ^^ q) ^^ x)) _ _ _
      | gateGuess j =>
        obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j
        cases isXor₀
        · have hw := hval (BitVec.twoPow 64 a.val)
          simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
            decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
            Bool.xor_false] at hw
          exact Bool.noConfusion hw
        · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
            Finset.card_le_three (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro p (rfl | rfl | rfl) <;> assumption)
          have hw := hval w
          simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm', hlow a (by simp), hlow m₀ (by simp),
            hlow m' (by simp), hi₀, Bool.xor_false] at hw
          exact Bool.noConfusion hw
      | obsGuess i j =>
        obtain ⟨m', hm'4, _, hm'⟩ := hU j
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm'4 true fun w => by
          rw [hval w, I.tr_obs, I.tr_guess, hm']

lemma oneSlack_impossible_odd (I : OddParityInv) (h : OddOneSlack I.toInvCircuit) : False := by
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
  have hle1 : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard, ← pow_succ']; exact hprod
  have hSb : ∀ S ⊆ outputsOf I.c .guess, b ∉ S := fun S hS hbS => by
    have := mem_outputsOf.mp (hS hbS)
    rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this
    simp at this
  have hPair : ∀ j ∉ guessInIndices I.c, j ≠ α₀ → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ((∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false) ∨
        (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false)) := by
    intro j hj hjα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle1 hα₀ hj (Ne.symm hjα)
    refine ⟨S, hS, hSc, ?_⟩
    rcases he with rfl | rfl
    · exact Or.inl hF
    · exact Or.inr hF
  have hfree : ∀ {x i : Fin 64} {j : Fin (digitWidth I.rs)}, 4 ≤ x.val →
      (∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val)) →
      ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 1 →
        ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
    intro x i j hx hdig S hS hSc H
    obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert x S) i
      ((Finset.card_insert_le x S).trans (by omega)) fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hx
        · exact hge4 p (by rw [mem_outputsOf.mp (hS hp)])
    have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
    rw [hdig w, hw x (Finset.mem_insert_self x S), hi] at hd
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
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hfree ha h0 S hS hSc hF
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
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hfree ha h0 S hS hSc hF
    · exact hfree hb h1 S hS hSc hF

theorem oddParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : OddParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  intro hdec
  obtain ⟨I₀, rfl, hsize, hle⟩ := InvCircuit.exists_of_decoder hdec
  let I : OddParityInv := ⟨I₀, hobs, hsize, hle⟩
  rcases classify_circuit_odd I with h | h
  · exact covered_impossible_odd I h
  · exact oneSlack_impossible_odd I h

public theorem example_1_0 :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  oddParity_3_2pow58_impossible (decorationObs 1 0) decorationSeed_empirical_props

structure EvenParityInv extends InvCircuit where
  hobs : EvenParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

lemma EvenParityObsProps.highBit_zero_obs_false {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_false {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma EvenParityObsProps.highBit_one_obs_true {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma not_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((!(obs w).getLsbD i.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hx1, hi⟩ := hobs.highBit_one_obs_true hx i
  have hw := h w
  rw [hi, Bool.not_true, Bool.false_and, hx1] at hw
  exact Bool.noConfusion hw

lemma obs_xor_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hx1, heq⟩ := hobs.hiBit_obs_eq true x i j hx
  have hw := h w
  rw [heq, Bool.xor_self, Bool.false_and, hx1] at hw
  exact Bool.noConfusion hw

lemma const_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (c ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  cases c
  · exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.false_xor] using h w
  · obtain ⟨w, hx0, hi⟩ := hobs.highBit_zero_obs_false hx i
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false, hx0] at hw
    exact Bool.noConfusion hw

lemma obs_xor_and_ne_highBit_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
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
  obtain ⟨w, hne, heq⟩ := hobs.hiBit_ne_obs_and_obs_eq x l i j hx
  have hw := h w
  rw [heq, Bool.xor_self, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma obs_xor_obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l p i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ^^
      ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  by_cases hlp : l = p
  · subst hlp
    exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.xor_self, Bool.false_xor] using h w
  · obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_xor_and_zero x l p i hx hlp
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false] at hw
    exact hne hw

lemma EvenParityObsProps.exists_pins_xor_obs {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {S : Finset (Fin 64)} (hS : S.card ≤ 1) {x : Fin 64} (hx : 5 ≤ x.val) (_ : x ∉ S)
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
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i i i c hx
  exact hw (by rw [h w]; simp)

lemma affine2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j j j c hx
  exact hw (by rw [h w]; simp)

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

lemma bool_xor_cancel_left (x y : Bool) : (x ^^ (x ^^ y)) = y := by simp
lemma bool_xor_cancel_right (x y : Bool) : (y ^^ (x ^^ y)) = x := by simp [Bool.xor_left_comm]
lemma bool_xor_solve (x y : Bool) : y = ((x ^^ y) ^^ x) := by simp [Bool.xor_comm]
lemma bool_xor_solve_left (x y : Bool) : x = ((x ^^ y) ^^ y) := by simp
lemma bool_false_eq_xor (x y : Bool) : false = (x ^^ y) → x = y := by
  cases x <;> cases y <;> decide

lemma obs_ne_xor_seedBits_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i a m : Fin 64) (ham : a ≠ m)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hi⟩ := hobs.highPair_flip false ha5 hm5 i
      have hw := h w; rw [hi, hwa, hwm] at hw; exact Bool.noConfusion hw
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt5 i m a (by omega) ha5 fun w => by rw [h w, Bool.xor_comm]
  · by_cases hm5 : 5 ≤ m.val
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt5 i a m (by omega) hm5 h
    · by_cases hi5 : i.val < 5
      · have hlow : ∀ w : u64, w.getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
          rw [← hobs.low_lt5 _ _ hi5, h w]
        by_cases hia : i = a
        · subst hia
          exact not_const_highBit m false fun w =>
            (by decide : ∀ x y : Bool, x = (x ^^ y) → y = false) _ _ (hlow w)
        by_cases him : i = m
        · subst him
          exact not_const_highBit a false fun w =>
            (by decide : ∀ x y : Bool, y = (x ^^ y) → x = false) _ _ (hlow w)
        exact highBit_ne_boolBin_bits (Ne.symm hia) (Ne.symm him) true hlow
      · have hia : i ≠ a := fun h' => hi5 (h' ▸ by omega)
        have him : i ≠ m := fun h' => hi5 (h' ▸ by omega)
        obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits ⟨5, by decide⟩ ⟨5, by decide⟩
          i a m le_rfl le_rfl hia him ham
        apply hw
        rw [Bool.xor_self, hobs.low_lt5 _ _ (by omega : a.val < 5),
          hobs.low_lt5 _ _ (by omega : m.val < 5), h w]
        exact (by decide : ∀ x y : Bool, false = ((x ^^ y) ^^ x ^^ y)) _ _

lemma obs_and_ne_xor_highBits_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l a m : Fin 64) (ham : a ≠ m) (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val && Y w) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro h
  obtain ⟨w, hne, hl⟩ := hobs.highBits_ne_obs_false a m l ha hm ham
  have hw := h w
  rw [hl, Bool.false_and] at hw
  exact hne (bool_false_eq_xor _ _ hw)

lemma highPair_ge {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) :
    ∀ p ∈ ({x, y} : Finset (Fin 64)), 5 ≤ p.val := by
  simp [hx, hy]

lemma highPair_notMem {x y Q : Fin 64} (hxQ : x ≠ Q) (hyQ : y ≠ Q) :
    Q ∉ ({x, y} : Finset (Fin 64)) := by
  simp [hxQ.symm, hyQ.symm]

lemma twoPow_getLsbD_of_notMem {b : Fin 64} {S : Finset (Fin 64)} (hbS : b ∉ S) :
    ∀ x ∈ S, (BitVec.twoPow 64 b.val).getLsbD x.val = false := fun x hx => by
  rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]

inductive Obs1 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (c : Bool) : (∀ w, f w = c) → Obs1 obs f
  | bit (p : Fin 64) : (∀ w, f w = (obs w).getLsbD p.val) → Obs1 obs f
  | xor2 (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → Obs1 obs f
  | and2 (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → Obs1 obs f

lemma Obs1.of_boolBin {obs : u64 → u64} (isXor : Bool) (p q : Fin 64) :
    Obs1 obs (fun w => boolBin isXor ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := by
  cases isXor
  · exact .and2 p q fun _ => rfl
  · exact .xor2 p q fun _ => rfl

lemma zeroPinned_obsBit_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {S : Finset (Fin 64)} (hSc : S.card ≤ 4)
    (hSh : ∀ x ∈ S, 5 ≤ x.val) (p : Fin 64)
    (h : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = (obs w).getLsbD p.val) :
    False := by
  obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true (insert b S) p
    ((Finset.card_insert_le b S).trans (by omega))
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hSh⟩)
  have hw := h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
  rw [hlow b (Finset.mem_insert_self b _), hp1] at hw
  exact Bool.noConfusion hw

lemma Obs1.zeroPinned_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {S : Finset (Fin 64)} (hSc : S.card ≤ 2) (hbS : b ∉ S)
    (hSh : ∀ x ∈ S, 5 ≤ x.val) {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = e w) : False := by
  have hConst : ∀ c : Bool,
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = c) → False := fun c h0 => by
    have h1 := h0 (BitVec.twoPow 64 b.val) (twoPow_getLsbD_of_notMem hbS)
    have h2 := h0 0#64 fun _ _ => BitVec.getLsbD_zero
    rw [twoPow_getLsbD_self] at h1
    rw [BitVec.getLsbD_zero] at h2
    exact Bool.noConfusion (h2.trans h1.symm)
  have hcard : (insert b S).card ≤ 3 := (Finset.card_insert_le b S).trans (by omega)
  have hhigh : ∀ x ∈ insert b S, 5 ≤ x.val := (Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hSh⟩
  cases he with
  | const c hc => exact hConst c fun w hw => (h w hw).trans (hc w)
  | bit p hp =>
    exact zeroPinned_obsBit_ne_highBit hobs hb5 (by omega) hSh p fun w hw => (h w hw).trans (hp w)
  | xor2 p q hpq =>
    by_cases hpq' : p = q
    · subst hpq'
      exact hConst false fun w hw => by simpa [hpq w, Bool.xor_self] using h w hw
    · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor (insert b S) p q hcard hhigh hpq'
      have hw := (h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)).trans (hpq w)
      rw [hlow b (Finset.mem_insert_self b _)] at hw
      exact hne (bool_false_eq_xor _ _ hw)
  | and2 p q hpq =>
    obtain ⟨w, hlow, hp1, hq1⟩ := hobs.highBits_zero_obs_and (insert b S) p q hcard hhigh
    have hw := (h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)).trans (hpq w)
    rw [hlow b (Finset.mem_insert_self b _), hp1, hq1] at hw
    exact Bool.noConfusion hw

lemma Obs1.ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, w.getLsbD b.val = e w) : False :=
  he.zeroPinned_ne_highBit hobs hb5 (S := ∅) (by simp) (by simp) (by simp) fun w _ => h w

lemma Obs1.and_eq_highBit_imp_true {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {u v : u64 → Bool} (hu : Obs1 obs u)
    (h : ∀ w : u64, w.getLsbD b.val = (u w && v w)) : ∀ w, u w = true := by
  cases hu with
  | const c hc =>
    cases c
    · exact (not_const_highBit b false fun w => by rw [h w, hc w, Bool.false_and]).elim
    · exact hc
  | bit p hp =>
    exact (hobs.obs_and_ne_highBit p b hb5 v fun w => by rw [h w, hp w]).elim
  | xor2 p q hpq =>
    exact (obs_xor_obs_and_ne_highBit hobs p q b hb5 v fun w => by rw [h w, hpq w]).elim
  | and2 p q hpq =>
    exact (hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val && v w) fun w => by
      rw [h w, hpq w, Bool.and_assoc]).elim

lemma obs1_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : Obs1 obs f) (hg : Obs1 obs g)
    (h : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  cases isXor
  · have hf1 := hf.and_eq_highBit_imp_true hobs hb5 fun w => by simpa [boolBin_false] using h w
    exact hg.ne_highBit hobs hb5 fun w => by rw [h w, boolBin_false, hf1 w, Bool.true_and]
  have hConst : ∀ (c : Bool) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = (c ^^ u w)) → False := fun c u hu heq => by
    cases hu with
    | const c₂ hc₂ => exact not_const_highBit b (c ^^ c₂) fun w => by rw [heq w, hc₂ w]
    | bit p hp => exact affine1_ne_highBit hobs p b c hb5 fun w => by rw [heq w, hp w, Bool.xor_comm]
    | xor2 p q hpq => exact affine2_ne_highBit hobs p q b c hb5 fun w => by rw [heq w, hpq w, Bool.xor_comm]
    | and2 p q hpq =>
      exact const_xor_and_ne_highBit hobs c p b hb5 (fun w => (obs w).getLsbD q.val) fun w => by
        rw [heq w, hpq w]
  have hBit : ∀ (p : Fin 64) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = ((obs w).getLsbD p.val ^^ u w)) → False := fun p u hu heq => by
    cases hu with
    | const c hc => exact affine1_ne_highBit hobs p b c hb5 fun w => by rw [heq w, hc w]
    | bit q hq => exact affine2_ne_highBit hobs p q b false hb5 fun w => by rw [heq w, hq w, Bool.xor_false]
    | xor2 q r hqr =>
      exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
        rw [heq w, hqr w, ← Bool.xor_assoc, Bool.xor_false]
    | and2 q r hqr =>
      exact obs_xor_and_ne_highBit_even hobs false p q b hb5 (fun w => (obs w).getLsbD r.val) fun w => by
        rw [heq w, hqr w, Bool.xor_false]
  have hXor2 : ∀ (p q : Fin 64) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = (((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val) ^^ u w)) → False :=
    fun p q u hu heq => by
      cases hu with
      | const c hc => exact affine2_ne_highBit hobs p q b c hb5 fun w => by rw [heq w, hc w]
      | bit r hr => exact affine3_ne_highBit hobs p q r b false hb5 fun w => by rw [heq w, hr w, Bool.xor_false]
      | xor2 r s hrs =>
        exact affine4_ne_highBit hobs p q r s b false hb5 fun w => by
          rw [heq w, hrs w, ← Bool.xor_assoc, Bool.xor_false]
      | and2 r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs p q r b hb5 (fun w => (obs w).getLsbD s.val) fun w => by
          rw [heq w, hrs w]
  cases hf with
  | const c hc => exact hConst c hg fun w => by rw [h w, boolBin_true, hc w]
  | bit p hp => exact hBit p hg fun w => by rw [h w, boolBin_true, hp w]
  | xor2 p q hpq => exact hXor2 p q hg fun w => by rw [h w, boolBin_true, hpq w]
  | and2 p q hpq =>
    cases hg with
    | const c hc => exact hConst c (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hc w, Bool.xor_comm]
    | bit r hr => exact hBit r (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hr w, Bool.xor_comm]
    | xor2 r s hrs =>
      exact hXor2 r s (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hrs w, Bool.xor_comm]
    | and2 r s hrs =>
      exact and_xor_and_ne_highBit hobs p r b hb5
        (fun w => (obs w).getLsbD q.val) (fun w => (obs w).getLsbD s.val) fun w => by
          rw [h w, boolBin_true, hpq w, hrs w]

lemma Obs1.ne_xor_highSeedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, e w = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  cases he with
  | const c hc => exact const_ne_xor_bits ham c fun w => (hc w).symm.trans (h w)
  | bit p hp => exact obs_ne_xor_seedBits_even hobs p a m ham fun w => (hp w).symm.trans (h w)
  | xor2 p q hpq =>
    exact hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => (hpq w).symm.trans (h w)
  | and2 p q hpq =>
    exact obs_and_ne_xor_highBits_even hobs p a m ham ha hm (fun w => (obs w).getLsbD q.val) fun w =>
      (hpq w).symm.trans (h w)

lemma Obs1.xor_bit_ne_xor_highSeedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m) (p : Fin 64)
    {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, ((obs w).getLsbD p.val ^^ e w) = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  cases he with
  | const c hc =>
    obtain ⟨w, hwa, hwm, hp⟩ := hobs.highPair_flip c ha hm p
    have hw := h w; rw [hc w, hwa, hwm, Bool.xor_self, hp] at hw
    simp at hw
  | bit q hq =>
    exact hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by simpa [hq w] using h w
  | xor2 q r hqr =>
    by_cases h1 : p = q
    · subst h1
      exact obs_ne_xor_seedBits_even hobs r a m ham fun w => by
        have hw := h w; rw [hqr w, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hw; exact hw
    by_cases h2 : p = r
    · subst h2
      exact obs_ne_xor_seedBits_even hobs q a m ham fun w => by
        have hw := h w; rw [hqr w] at hw
        rw [← hw]; exact (bool_xor_cancel_right _ _).symm
    by_cases h3 : q = r
    · subst h3
      exact obs_ne_xor_seedBits_even hobs p a m ham fun w => by
        have hw := h w; rwa [hqr w, Bool.xor_self, Bool.xor_false] at hw
    obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits a m p q r ha hm h1 h2 h3
    exact hw (by have h' := h w; rw [hqr w, ← Bool.xor_assoc] at h'; exact h'.symm)
  | and2 q r hqr =>
    by_cases hpq : p = q
    · subst hpq
      exact obs_and_ne_xor_highBits_even hobs p a m ham ha hm (fun w => !(obs w).getLsbD r.val) fun w => by
        rw [← h w, hqr w]
        cases (obs w).getLsbD p.val <;> cases (obs w).getLsbD r.val <;> rfl
    · obtain ⟨w, hlow, hp1, hq0⟩ := hobs.highBits_zero_obs_true_false {a, m} p q
        Finset.card_le_two (highPair_ge ha hm) hpq
      have hw := h w
      rw [hqr w, hp1, hq0, Bool.false_and, Bool.xor_false, hlow a (by simp), hlow m (by simp),
        Bool.xor_self] at hw
      exact Bool.noConfusion hw

lemma mem_constObs_iff {D : ℕ} {c : Gf2Circuit (64 + D) 64} {s : Fin c.size} :
    s ∈ gatesOf c .const ∪ gatesOf c .obs ↔ (wireClass c (.gate s)).hasGuess = false := by
  refine ⟨fun hs => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.mp hs with h | h <;> rw [mem_gatesOf.mp h]
  · rcases wire_cases_guessFree h with ⟨_, h'⟩ | ⟨_, h', hs⟩
    · cases h'
    · exact Wire.gate.inj h' ▸ hs

lemma BinGate.hasGuess_args {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) (h : (wireClass c (.gate r)).hasGuess = false) :
    (wireClass c G.lhs).hasGuess = false ∧ (wireClass c G.rhs).hasGuess = false :=
  Bool.or_eq_false_iff.mp ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans h)

lemma InvCircuit.tr_binGate (I : InvCircuit) {r : Fin I.c.size} (G : BinGate I.c.program r)
    (w : u64) : I.tr w (.gate r) = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
  G.trace_eq (I.env w)

lemma obs1_of_guessFree_prev_le1 (I : EvenParityInv) {u : Wire (64 + digitWidth I.rs) I.c.size}
    (hu : (wireClass I.c u).hasGuess = false)
    (hprev : ∀ s, u = .gate s →
      ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < s)).card = 0) :
    Obs1 I.obs (fun w => I.tr w u) := by
  rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨s, rfl, hsG⟩
  · exact .bit i fun w => I.tr_obs w i
  · by_cases hsc : wireClass I.c (.gate s) = .const
    · exact .const (I.tr 0#64 (.gate s)) fun w =>
        trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
    obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
    have ⟨hl, hr⟩ := Gs.hasGuess_args (mem_constObs_iff.mp hsG)
    have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ j, v = .gate j → j < s) → (wireClass I.c v).hasGuess = false →
        ∃ i : Fin 64, v = .input (Fin.castAdd _ i) := fun v hvlt hv =>
      (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < s) :=
          Finset.mem_filter.mpr ⟨hjG, hvlt j hj⟩
        exact Finset.notMem_empty j (Finset.card_eq_zero.mp (hprev s rfl) ▸ hjF)
    obtain ⟨i, hi⟩ := hsub Gs.lhs Gs.lhs_lt hl
    obtain ⟨j, hj⟩ := hsub Gs.rhs Gs.rhs_lt hr
    exact pred_of_pointwise (Obs1.of_boolBin Gs.isXor i j) fun w => by
      rw [I.tr_binGate Gs, hi, hj, I.tr_obs, I.tr_obs]

inductive EvenShape (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop
  | obs1 : Obs1 obs f → EvenShape obs b f
  | zeroOnFalse (S : Finset (Fin 64)) :
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → EvenShape obs b f
  | seedXorObs (a p : Fin 64) :
      5 ≤ a.val → a ≠ b →
      (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) → EvenShape obs b f

lemma EvenShape.const {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (c : Bool)
    (h : ∀ w, f w = c) : EvenShape obs b f := .obs1 (.const c h)

lemma EvenShape.obsBit {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p : Fin 64)
    (h : ∀ w, f w = (obs w).getLsbD p.val) : EvenShape obs b f := .obs1 (.bit p h)

lemma EvenShape.obsXor {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p q : Fin 64)
    (h : ∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) : EvenShape obs b f :=
  .obs1 (.xor2 p q h)

lemma EvenShape.obsAnd {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p q : Fin 64)
    (h : ∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) : EvenShape obs b f :=
  .obs1 (.and2 p q h)

lemma EvenShape.zeroOnFalse₁ {obs : u64 → u64} {b m : Fin 64} (hm5 : 5 ≤ m.val) (hmb : m ≠ b)
    {f : u64 → Bool} (hf : ∀ w : u64, w.getLsbD m.val = false → f w = false) : EvenShape obs b f :=
  .zeroOnFalse {m} (by simp) (by simpa using hmb.symm) (by simpa using hm5) fun w hw =>
    hf w (hw m (Finset.mem_singleton_self m))

lemma EvenShape.seed {obs : u64 → u64} {b m : Fin 64} (hm5 : 5 ≤ m.val) (hmb : m ≠ b)
    {f : u64 → Bool} (hf : ∀ w, f w = w.getLsbD m.val) : EvenShape obs b f :=
  .zeroOnFalse₁ hm5 hmb fun w hw => by rw [hf w, hw]

lemma EvenShape.zeroOnFalse₂ {obs : u64 → u64} {Q x y : Fin 64} (hx5 : 5 ≤ x.val) (hy5 : 5 ≤ y.val)
    (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    EvenShape obs Q f :=
  .zeroOnFalse {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (by simp)) (hw y (by simp))

lemma EvenShape.seedXorSeed {obs : u64 → u64} {Q x y : Fin 64} (hx5 : 5 ≤ x.val)
    (hy5 : 5 ≤ y.val) (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w, f w = (w.getLsbD x.val ^^ w.getLsbD y.val)) : EvenShape obs Q f :=
  .zeroOnFalse₂ hx5 hy5 hxQ hyQ fun w h1 h2 => by rw [hf w, h1, h2, Bool.xor_false]

lemma evenShape_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {f : u64 → Bool} (hf : EvenShape obs b f)
    (heq : ∀ w : u64, w.getLsbD b.val = f w) : False := by
  cases hf with
  | obs1 he => exact he.ne_highBit hobs hb5 heq
  | zeroOnFalse S _ hbS _ hZ =>
    have hw := heq (BitVec.twoPow 64 b.val)
    rw [hZ _ (twoPow_getLsbD_of_notMem hbS), twoPow_getLsbD_self] at hw
    exact Bool.noConfusion hw
  | seedXorObs a p ha5 _ hap =>
    exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
      rw [heq w, hap w, boolBin_true, Bool.xor_comm]

lemma evenShape_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : EvenShape obs b f) (hg : EvenShape obs b g)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  cases isXor
  · cases hf with
    | obs1 hu =>
      have hf1 := hu.and_eq_highBit_imp_true hobs hb5 fun w => by simpa [boolBin_false] using heq w
      exact evenShape_ne_highBit hobs hb5 hg fun w => by rw [heq w, boolBin_false, hf1 w, Bool.true_and]
    | zeroOnFalse S _ hbS _ hZ =>
      have hw := heq (BitVec.twoPow 64 b.val)
      rw [boolBin_false, hZ _ (twoPow_getLsbD_of_notMem hbS), Bool.false_and,
        twoPow_getLsbD_self] at hw
      exact Bool.noConfusion hw
    | seedXorObs a p ha5 _ hap =>
      obtain ⟨w, hhigh, hp1⟩ := hobs.highBits_one_obs_true {b, a} p
        (Finset.card_le_two.trans (by norm_num)) (highPair_ge hb5 ha5)
      have hw := heq w
      rw [boolBin_false, hap w, hhigh b (by simp), hhigh a (by simp), hp1, Bool.xor_self,
        Bool.false_and] at hw
      exact Bool.noConfusion hw
  have hSeedZero : ∀ {S : Finset (Fin 64)} {u v : u64 → Bool},
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → u w = false) →
      EvenShape obs b v → (∀ w, w.getLsbD b.val = (u w ^^ v w)) → False := by
    intro S u v hSc hbS hSh hZ hv heq'
    cases hv with
    | obs1 he =>
      exact he.zeroPinned_ne_highBit hobs hb5 hSc hbS hSh fun w hw => by
        rw [heq' w, hZ w hw, Bool.false_xor]
    | zeroOnFalse S₂ _ hbS₂ _ hZ₂ =>
      have hw := heq' (BitVec.twoPow 64 b.val)
      rw [hZ _ (twoPow_getLsbD_of_notMem hbS), hZ₂ _ (twoPow_getLsbD_of_notMem hbS₂),
        Bool.xor_false, twoPow_getLsbD_self] at hw
      exact Bool.noConfusion hw
    | seedXorObs a p ha5 _ hap =>
      exact zeroPinned_obsBit_ne_highBit hobs hb5 ((Finset.card_insert_le a S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, hSh⟩) p fun w hw => by
        rw [heq' w, hZ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
          hap w, hw a (Finset.mem_insert_self a _), Bool.false_xor, Bool.false_xor]
  have hSeed1 : ∀ {a p : Fin 64} {u v : u64 → Bool}, 5 ≤ a.val → a ≠ b →
      (∀ w, u w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) →
      Obs1 obs v → (∀ w, w.getLsbD b.val = (u w ^^ v w)) → False := fun {a p u v} ha5 hab hap hv heq' =>
    hv.xor_bit_ne_xor_highSeedBits hobs hb5 ha5 hab.symm p fun w => by
      have hw := heq' w; rw [hap w] at hw
      rw [hw]; exact (by decide : ∀ x y z : Bool, (y ^^ z) = (((x ^^ y) ^^ z) ^^ x)) _ _ _
  cases hf with
  | obs1 hf1 =>
    cases hg with
    | obs1 hg1 => exact obs1_bin_ne_highBit hobs hb5 true hf1 hg1 heq
    | zeroOnFalse S hSc hbS hSh hZ =>
      exact hSeedZero hSc hbS hSh hZ (.obs1 hf1) fun w => by rw [heq w, boolBin_true, Bool.xor_comm]
    | seedXorObs a p ha5 hab hap =>
      exact hSeed1 ha5 hab hap hf1 fun w => by rw [heq w, boolBin_true, Bool.xor_comm]
  | zeroOnFalse S hSc hbS hSh hZ =>
    exact hSeedZero hSc hbS hSh hZ hg fun w => by simpa [boolBin_true] using heq w
  | seedXorObs a₁ p ha₁5 ha₁b ha₁p =>
    cases hg with
    | obs1 hg1 => exact hSeed1 ha₁5 ha₁b ha₁p hg1 fun w => by simpa [boolBin_true] using heq w
    | zeroOnFalse S hSc hbS hSh hZ =>
      exact hSeedZero hSc hbS hSh hZ (.seedXorObs a₁ p ha₁5 ha₁b ha₁p) fun w => by
        rw [heq w, boolBin_true, Bool.xor_comm]
    | seedXorObs a₂ q ha₂5 ha₂b ha₂q =>
      exact (Obs1.xor2 p q (f := fun w => (obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)
        fun _ => rfl).zeroPinned_ne_highBit hobs hb5 (S := {a₁, a₂}) Finset.card_le_two
        (highPair_notMem ha₁b ha₂b) (highPair_ge ha₁5 ha₂5) fun w hw => by
        rw [heq w, boolBin_true, ha₁p w, ha₂q w, hw a₁ (by simp), hw a₂ (by simp),
          Bool.false_xor, Bool.false_xor]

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
    (hg : Obs1 obs g) :
    ObsDepth2 obs (fun w => boolBin isXor ((obs w).getLsbD i.val) (g w)) := by
  cases isXor
  · exact .andBit i g fun _ => rfl
  · cases hg with
    | const b hb => exact .bit i b fun w => by rw [boolBin_true, hb w]
    | bit p hp => exact .xor2 i p false fun w => by rw [boolBin_true, hp w, Bool.xor_false]
    | xor2 p q hpq => exact .xor3 i p q fun w => by rw [boolBin_true, hpq w, Bool.xor_assoc]
    | and2 p q hpq =>
      exact .xorBitAnd i p (fun w => (obs w).getLsbD q.val) fun w => by rw [boolBin_true, hpq w]

lemma obsDepth2_of_obs1 {obs : u64 → u64} {f : u64 → Bool} (hf : Obs1 obs f) : ObsDepth2 obs f := by
  cases hf with
  | const b hb => exact .const b hb
  | bit i hi => exact .bit i false fun w => by rw [hi w, Bool.xor_false]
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
    exact affine3_ne_highBit hobs i j l k false hk fun w => by rw [h w, hl w, Bool.xor_false]
  | andBit i Y hY => exact hobs.obs_and_ne_highBit i k hk Y fun w => ((h w).trans (hY w)).symm
  | andXor i j Y hY =>
    exact obs_xor_obs_and_ne_highBit hobs i j k hk Y fun w => ((h w).trans (hY w)).symm
  | xorBitAnd l i Y hY =>
    exact obs_xor_and_ne_highBit_even hobs false l i k hk Y fun w => by rw [h w, hY w, Bool.xor_false]
  | xorConstAnd c i Y hY =>
    exact const_xor_and_ne_highBit hobs c i k hk Y fun w => ((h w).trans (hY w)).symm

lemma obs_bin_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) (p : Fin 64) {f : u64 → Bool}
    (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor ((obs w).getLsbD p.val) (f w)) : False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit p k hk f fun w => (h w).symm
  · cases hf with
    | const b hb => exact affine1_ne_highBit hobs p k b hk fun w => by rw [h w, boolBin_true, hb w]
    | bit i c hc =>
      exact affine2_ne_highBit hobs p i k c hk fun w => by rw [h w, boolBin_true, hc w, Bool.xor_assoc]
    | xor2 i j c hc =>
      exact affine3_ne_highBit hobs p i j k c hk fun w => by
        rw [h w, boolBin_true, hc w]; simp only [Bool.xor_assoc]
    | xor3 i j l hl =>
      exact affine4_ne_highBit hobs p i j l k false hk fun w => by
        rw [h w, boolBin_true, hl w]; simp only [Bool.xor_assoc, Bool.xor_false]
    | andBit i Y hY =>
      exact obs_xor_and_ne_highBit_even hobs false p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_false]
    | andXor i j Y hY =>
      exact obs_xor_obsXor_and_ne_highBit hobs p i j k hk Y fun w => by rw [h w, boolBin_true, hY w]
    | xorBitAnd l i Y hY =>
      exact obs_xor_obs_xor_and_ne_highBit hobs p l i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_assoc]
    | xorConstAnd c i Y hY =>
      exact obs_xor_and_ne_highBit_even hobs c p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w]; simp only [Bool.xor_assoc]

lemma obs_gate0_bin_gate1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {g0 g1 : u64 → Bool}
    (hg0 : Obs1 obs g0)
    (hg1 : Obs1 obs g1 ∨ ∃ (isXor₁ : Bool) (p : Fin 64),
      ∀ w, g1 w = boolBin isXor₁ ((obs w).getLsbD p.val) (g0 w))
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (g0 w) (g1 w)) : False := by
  rcases hg1 with hg1D | ⟨isXor₁, p, hg1E⟩
  · exact obs1_bin_ne_highBit hobs hk isXor hg0 hg1D h
  · cases isXor
    · have hg01 := hg0.and_eq_highBit_imp_true hobs hk fun w => by simpa [boolBin_false] using h w
      exact obsDepth2_ne_highBit hobs hk (obsDepth2_of_input_bin isXor₁ p (.const true hg01))
        fun w => by rw [h w, boolBin_false, hg01 w, Bool.true_and, hg1E w, hg01 w]
    · cases isXor₁
      · exact not_obs_and_ne_highBit hobs p k hk g0 fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_false]
          cases (obs w).getLsbD p.val <;> cases g0 w <;> rfl
      · exact affine1_ne_highBit hobs p k false hk fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_true, Bool.xor_false]
          exact bool_xor_cancel_right _ _

lemma high_obs_output_impossible (I : EvenParityInv) {k : Fin 64}
    (hk : k ∈ outputsOf I.c .obs) (hk5 : 5 ≤ k.val) : False := by
  have hGate0 : ∀ {r₀ : Fin I.c.size}, r₀.val = 0 → (wireClass I.c (.gate r₀)).hasGuess = false →
      Obs1 I.obs (fun w => I.tr w (.gate r₀)) := fun {r₀} hr₀ hng =>
    obs1_of_guessFree_prev_le1 I hng fun s hs => Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ => by
        have := congrArg Fin.val (Wire.gate.inj hs); omega)
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exact affine1_ne_highBit I.hobs i k false hk5 fun w => by
      rw [← I.tr_output w k, hi, I.tr_obs, Bool.xor_false]
  · have := mem_outputsOf.mp hk; rw [hj, wireClass_natAdd] at this; simp at this
  · have hrO : r ∈ gatesOf I.c .obs := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
    have hr3 : r.val < 3 := lt_of_lt_of_le r.isLt I.hsize
    have hng_r : (wireClass I.c (.gate r)).hasGuess = false := by rw [mem_gatesOf.mp hrO]
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
    · exact (hGate0 hr0 hng_r).ne_highBit I.hobs hk5 fun w => (I.tr_gate_of_output hr w).symm
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := G.hasGuess_args hng_r
      have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w u) := fun u hult hu =>
        obs1_of_guessFree_prev_le1 I hu fun s hs => Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun j _ hjs => by have := hult s hs; omega)
      exact obs1_bin_ne_highBit I.hobs hk5 G.isXor
        (harg G.lhs G.lhs_lt hl) (harg G.rhs G.rhs_lt hr')
        fun w => (I.tr_gate_of_output hr w).symm.trans (I.tr_binGate G w)
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := G.hasGuess_args hng_r
      let r₀ : Fin I.c.size := ⟨0, by omega⟩
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hgate1_shape : (wireClass I.c (.gate r₁)).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w (.gate r₁)) ∨
          ((wireClass I.c (.gate r₀)).hasGuess = false ∧
            ∃ (isXor₁ : Bool) (p : Fin 64),
              ∀ w, I.tr w (.gate r₁) = boolBin isXor₁ ((I.obs w).getLsbD p.val) (I.tr w (.gate r₀))) := by
        intro h1ng
        by_cases hc1 : wireClass I.c (.gate r₁) = .const
        · exact Or.inl (.const (I.tr 0#64 (.gate r₁)) fun w =>
            trace_const_of_empty_support I.c _ hc1 (I.env w) (I.env 0#64))
        obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ hc1
        have ⟨hl₁, hr₁⟩ := G₁.hasGuess_args h1ng
        have hchild1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ j, u = .gate j → j < r₁) → (wireClass I.c u).hasGuess = false →
            (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
            (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) := fun u hult hu => by
          rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
          · exact Or.inl h
          · have hjeq : j = r₀ := Fin.ext (by have : j.val < r₁.val := hult j rfl; simp [r₀, r₁] at this ⊢; omega)
            subst hjeq
            exact Or.inr ⟨rfl, mem_constObs_iff.mp hjG⟩
        rcases hchild1 G₁.lhs G₁.lhs_lt hl₁ with ⟨i, hi⟩ | ⟨hL0, h0ng⟩ <;>
          rcases hchild1 G₁.rhs G₁.rhs_lt hr₁ with ⟨j, hj⟩ | ⟨hR0, h0ng'⟩
        · exact Or.inl (pred_of_pointwise (Obs1.of_boolBin G₁.isXor i j) fun w => by
            rw [I.tr_binGate G₁, hi, hj, I.tr_obs, I.tr_obs])
        · exact Or.inr ⟨h0ng', G₁.isXor, i, fun w => by
            rw [I.tr_binGate G₁, hi, hR0, I.tr_obs]⟩
        · exact Or.inr ⟨h0ng, G₁.isXor, j, fun w => by
            rw [I.tr_binGate G₁, hL0, hj, boolBin_comm, I.tr_obs]⟩
        · left
          cases his : G₁.isXor
          · exact pred_of_pointwise (hGate0 rfl h0ng) fun w => by
              rw [I.tr_binGate G₁, his, hL0, hR0, boolBin_false, Bool.and_self]
          · exact .const false fun w => by
              rw [I.tr_binGate G₁, his, hL0, hR0, boolBin_true, Bool.xor_self]
      have hchild2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w u) ∨
          (u = .gate r₁ ∧ (wireClass I.c (.gate r₁)).hasGuess = false) := fun u hult hu => by
        rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact Or.inl (.bit i fun w => I.tr_obs w i)
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng := mem_constObs_iff.mp hjG
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · exact Or.inl (hGate0 hj0 hjng)
          · have hj1' : j = r₁ := Fin.ext hj1
            exact Or.inr ⟨congrArg Wire.gate hj1', hj1' ▸ hjng⟩
      have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
        fun w => (I.tr_gate_of_output hr w).symm.trans (I.tr_binGate G w)
      have hdepth1 : (wireClass I.c (.gate r₁)).hasGuess = false →
          ObsDepth2 I.obs (fun w => I.tr w (.gate r₁)) := fun h1ng => by
        rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
        · exact obsDepth2_of_obs1 h1D
        · exact pred_of_pointwise (obsDepth2_of_input_bin isXor₁ q (hGate0 rfl h0ng)) hq
      have hWithR1 : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor (I.tr w u) (I.tr w (.gate r₁))) → False := by
        intro u hult hung h1ng heq
        rcases wire_cases_guessFree hung with ⟨p, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p (hdepth1 h1ng) fun w => by
            rw [heq w, I.tr_obs]
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng := mem_constObs_iff.mp hjG
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · rw [show j = r₀ from Fin.ext hj0] at hjng heq
            exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (hGate0 rfl hjng)
              ((hgate1_shape h1ng).imp_right And.right) heq
          · rw [show j = r₁ from Fin.ext hj1] at heq
            cases his : G.isXor
            · exact obsDepth2_ne_highBit I.hobs hk5 (hdepth1 h1ng) fun w => by
                rw [heq w, his, boolBin_false, Bool.and_self]
            · exact not_const_highBit k false fun w => by
                rw [heq w, his, boolBin_true, Bool.xor_self]
      rcases hchild2 G.lhs G.lhs_lt hl with hL | ⟨hL1, h1ng⟩
      · rcases hchild2 G.rhs G.rhs_lt hr' with hR | ⟨hR1, h1ng⟩
        · exact obs1_bin_ne_highBit I.hobs hk5 G.isXor hL hR hval
        · exact hWithR1 G.lhs G.lhs_lt hl h1ng fun w => by rw [hval w, hR1]
      · exact hWithR1 G.rhs G.rhs_lt hr' h1ng fun w => by rw [hval w, hL1, boolBin_comm]

lemma classify_circuit_even (I : EvenParityInv) :
    EvenCovered I.toInvCircuit ∨ EvenOneSlack I.toInvCircuit ∨ TwoSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum := I.toInvCircuit.card_outputs_classes
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk =>
    mem_lowBits.mpr (by by_contra hlt; exact high_obs_output_impossible I hk (by omega))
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

lemma obsGate_le2_ne_xor_highSeedBits (I : EvenParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hprev_le1 : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r')).card ≤ 1 := by
    have hrU : r' ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr'O
    have hssub := Finset.card_lt_card
      ((Finset.filter_ssubset (p := fun s => s < r')).mpr ⟨r', hrU, lt_irrefl r'⟩)
    have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
    omega
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
      Obs1 I.obs (fun w => I.tr w u) := fun u hult hu =>
    obs1_of_guessFree_prev_le1 I hu fun s hs => Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j hj hjlt => by
        have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
          Finset.mem_filter.mpr ⟨mem_constObs_iff.mpr (hs ▸ hu), hult s hs⟩
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
          Finset.mem_filter.mpr ⟨hj, lt_trans hjlt (hult s hs)⟩
        exact lt_irrefl _ ((Finset.card_le_one.mp hprev_le1 j hjF s hsF) ▸ hjlt))
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
  have ⟨hl, hr⟩ := G.hasGuess_args (by rw [mem_gatesOf.mp hr'O])
  have hbin : ∀ w : u64, boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (I.tr_binGate G w).symm.trans (hval w)
  have hkillInput : ∀ (p : Fin 64) {f : u64 → Bool}, Obs1 I.obs f →
      (∀ w, boolBin G.isXor ((I.obs w).getLsbD p.val) (f w) =
        (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := fun p f hf heq => by
    cases his : G.isXor
    · exact obs_and_ne_xor_highBits_even I.hobs p a m ham ha hm f fun w => by
        simpa [his, boolBin_false] using heq w
    · exact hf.xor_bit_ne_xor_highSeedBits I.hobs ha hm ham p fun w => by
        simpa [his, boolBin_true] using heq w
  rcases wire_cases_guessFree hl with ⟨p, hL⟩ | ⟨s, hL, hsG⟩
  · exact hkillInput p (hleaf G.rhs G.rhs_lt hr) fun w => by simpa [hL, I.tr_obs] using hbin w
  rcases wire_cases_guessFree hr with ⟨q, hR⟩ | ⟨s', hR, hs'G⟩
  · exact hkillInput q (hleaf G.lhs G.lhs_lt hl) fun w => by
      rw [boolBin_comm]; simpa [hR, I.tr_obs] using hbin w
  obtain rfl : s = s' := Finset.card_le_one.mp hprev_le1
    s (Finset.mem_filter.mpr ⟨hsG, G.lhs_lt s hL⟩)
    s' (Finset.mem_filter.mpr ⟨hs'G, G.rhs_lt s' hR⟩)
  cases his : G.isXor
  · exact (hleaf G.lhs G.lhs_lt hl).ne_xor_highSeedBits I.hobs ha hm ham fun w => by
      simpa [his, hL, hR, boolBin_false, Bool.and_self] using hbin w
  · exact const_ne_xor_bits ham false fun w => by
      simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hbin w

inductive PinnedAtom (obs : u64 → u64) (T : Finset (Fin 64)) (b : Fin 64)
    (f : u64 → Bool) : Prop
  | affineObs (Y : Finset (Fin 64)) (c fl : Bool) (p : Fin 64) : Y.card ≤ 2 →
      (∀ y ∈ Y, 5 ≤ y.val ∧ y ≠ b) →
      (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → (∀ y ∈ Y, w.getLsbD y.val = true) →
        f w = (c ^^ (fl && (obs w).getLsbD p.val))) → PinnedAtom obs T b f

lemma PinnedAtom.zero {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (hf : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → f w = false) : PinnedAtom obs T b f :=
  ⟨∅, false, false, 0, by simp, by simp, fun w hw _ => by rw [hf w hw]; rfl⟩

lemma PinnedAtom.obsBit {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (p : Fin 64) (hf : ∀ w, f w = (obs w).getLsbD p.val) : PinnedAtom obs T b f :=
  ⟨∅, false, true, p, by simp, by simp, fun w _ _ => by rw [hf w, Bool.true_and, Bool.false_xor]⟩

lemma PinnedAtom.seed {obs : u64 → u64} {T : Finset (Fin 64)} {b y : Fin 64} {f : u64 → Bool}
    (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (fl : Bool) (p : Fin 64)
    (hf : ∀ w, f w = (w.getLsbD y.val ^^ (fl && (obs w).getLsbD p.val))) : PinnedAtom obs T b f :=
  ⟨{y}, true, fl, p, by simp, by simpa using ⟨hy5, hyb⟩, fun w _ hY => by
    rw [hf w, hY y (Finset.mem_singleton_self y)]⟩

lemma PinnedAtom.seedBit {obs : u64 → u64} {T : Finset (Fin 64)} {b y : Fin 64}
    {f : u64 → Bool} (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (hf : ∀ w, f w = w.getLsbD y.val) :
    PinnedAtom obs T b f :=
  .seed hy5 hyb false 0 fun w => by rw [hf w, Bool.false_and, Bool.xor_false]

lemma PinnedAtom.seedXorObs {obs : u64 → u64} {T : Finset (Fin 64)} {b y : Fin 64}
    {f : u64 → Bool} (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (p : Fin 64)
    (hf : ∀ w, f w = (w.getLsbD y.val ^^ (obs w).getLsbD p.val)) : PinnedAtom obs T b f :=
  .seed hy5 hyb true p fun w => by rw [hf w, Bool.true_and]

lemma PinnedAtom.zeroOnTrue {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64}
    {f : u64 → Bool} (Y : Finset (Fin 64)) (hYc : Y.card ≤ 2) (hY : ∀ y ∈ Y, 5 ≤ y.val ∧ y ≠ b)
    (hf : ∀ w : u64, (∀ y ∈ Y, w.getLsbD y.val = true) → f w = false) : PinnedAtom obs T b f :=
  ⟨Y, false, false, 0, hYc, hY, fun w _ hwY => by rw [hf w hwY]; rfl⟩

lemma PinnedAtom.seed2 {obs : u64 → u64} {T : Finset (Fin 64)} {b y y' : Fin 64}
    {f : u64 → Bool} (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (hy'5 : 5 ≤ y'.val) (hy'b : y' ≠ b)
    (isX fl : Bool) (p : Fin 64)
    (hf : ∀ w, f w = (boolBin isX (w.getLsbD y.val) (w.getLsbD y'.val) ^^
      (fl && (obs w).getLsbD p.val))) :
    PinnedAtom obs T b f :=
  ⟨{y, y'}, boolBin isX true true, fl, p, Finset.card_le_two, by simp [hy5, hyb, hy'5, hy'b],
    fun w _ hY => by rw [hf w, hY y (by simp), hY y' (by simp)]⟩

lemma PinnedAtom.seedXorSeed {obs : u64 → u64} {T : Finset (Fin 64)} {b y y' : Fin 64}
    {f : u64 → Bool} (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (hy'5 : 5 ≤ y'.val) (hy'b : y' ≠ b)
    (hf : ∀ w, f w = (w.getLsbD y.val ^^ w.getLsbD y'.val)) : PinnedAtom obs T b f :=
  .seed2 hy5 hyb hy'5 hy'b true false 0 fun w => by
    rw [hf w, boolBin_true, Bool.false_and, Bool.xor_false]

lemma PinnedAtom.mono {obs : u64 → u64} {T T' : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (hf : PinnedAtom obs T b f) (hTT' : T ⊆ T') : PinnedAtom obs T' b f := by
  obtain ⟨Y, c, fl, p, hYc, hY, hv⟩ := hf
  exact ⟨Y, c, fl, p, hYc, hY, fun w hw hwY => hv w (fun x hx => hw x (hTT' hx)) hwY⟩

lemma PinnedAtom.of_fn {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (p : Fin 64) (F : Bool → Bool)
    (hf : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → f w = F ((obs w).getLsbD p.val)) :
    PinnedAtom obs T b f :=
  ⟨∅, F false, F false ^^ F true, p, by simp, by simp, fun w hw _ => by
    rw [hf w hw]
    cases (obs w).getLsbD p.val <;> cases F false <;> cases F true <;> rfl⟩

lemma PinnedAtom.obs_bin_seed {obs : u64 → u64} {T : Finset (Fin 64)} {b m : Fin 64}
    {f : u64 → Bool} (hm5 : 5 ≤ m.val) (hmb : m ≠ b) (i : Fin 64) (isX : Bool)
    (hf : ∀ w, f w = boolBin isX ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    PinnedAtom obs T b f :=
  ⟨{m}, isX, true, i, by simp, by simpa using ⟨hm5, hmb⟩, fun w _ hY => by
    rw [hf w, hY m (Finset.mem_singleton_self m)]
    cases isX <;> cases (obs w).getLsbD i.val <;> rfl⟩

lemma PinnedAtom.bin_zero {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64}
    {d g f : u64 → Bool} (hd : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → d w = false)
    (hg : PinnedAtom obs T b g) (isX : Bool) (hf : ∀ w, f w = boolBin isX (g w) (d w)) :
    PinnedAtom obs T b f := by
  cases isX
  · exact .zero fun w hw => by rw [hf w, hd w hw, boolBin_false, Bool.and_false]
  · obtain ⟨Y, c, fl, p, hYc, hY, hv⟩ := hg
    exact ⟨Y, c, fl, p, hYc, hY, fun w hw hwY => by
      rw [hf w, hd w hw, boolBin_true, Bool.xor_false, hv w hw hwY]⟩

lemma forcedGate_eq {b : Fin 64} {S : Finset (Fin 64)} {d g : u64 → Bool}
    (hd : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → d w = false) (isX : Bool)
    (heq : ∀ w, w.getLsbD b.val = boolBin isX (d w) (g w)) :
    ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → w.getLsbD b.val = g w :=
  forcedDigit_copy isX hd fun w => by rw [heq w, boolBin_comm]

lemma pinnedAtom_solve {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Finset (Fin 64)}
    {b b' : Fin 64} (hb5 : 5 ≤ b.val) (hT : ∀ x ∈ T, 5 ≤ x.val) (hTc : T.card ≤ 6)
    {e y : u64 → Bool} (hy : PinnedAtom obs T b' y) (isX : Bool)
    (heq : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
      w.getLsbD b.val = boolBin isX (e w) (y w)) :
    PinnedAtom obs (insert b T) b' e := by
  obtain ⟨Y, c, fl, p, hYc, hY, hyv⟩ := hy
  have hpin : ∀ {w : u64}, (∀ x ∈ insert b T, w.getLsbD x.val = true) →
      (∀ x ∈ T, w.getLsbD x.val = true) ∧ w.getLsbD b.val = true := fun hw =>
    ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw b (Finset.mem_insert_self b T)⟩
  cases isX
  · by_cases hc : fl = false ∧ c = true
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨Y, true, false, p, hYc, hY, fun w hw hwY => ?_⟩
      have h := heq w (hpin hw).1
      rw [(hpin hw).2, hyv w (hpin hw).1 hwY, boolBin_false, Bool.false_and, Bool.xor_false,
        Bool.and_true] at h
      rw [Bool.false_and, Bool.xor_false]
      exact h.symm
    · exfalso
      have hcard : (insert b (T ∪ Y)).card ≤ 9 :=
        (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le T Y; omega)
      have hhigh : ∀ x ∈ insert b (T ∪ Y), 5 ≤ x.val := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_union] at hx
        rcases hx with rfl | hx | hx
        exacts [hb5, hT x hx, (hY x hx).1]
      obtain ⟨w, hw, hp⟩ : ∃ w : u64, (∀ x ∈ insert b (T ∪ Y), w.getLsbD x.val = true) ∧
          (obs w).getLsbD p.val = c := by
        cases c
        · exact hobs.highBits_one_obs_false _ p hcard hhigh
        · exact hobs.highBits_one_obs_true _ p hcard hhigh
      have hwT : ∀ x ∈ T, w.getLsbD x.val = true := fun x hx => hw x (by simp [hx])
      have h := heq w hwT
      rw [hw b (Finset.mem_insert_self _ _), hyv w hwT fun x hx => hw x (by simp [hx]), hp,
        boolBin_false] at h
      revert h hc
      cases fl <;> cases c <;> cases e w <;> decide
  · refine ⟨Y, !c, fl, p, hYc, hY, fun w hw hwY => ?_⟩
    have h := heq w (hpin hw).1
    rw [(hpin hw).2, hyv w (hpin hw).1 hwY, boolBin_true] at h
    revert h
    cases e w <;> cases c <;> cases (fl && (obs w).getLsbD p.val) <;> decide

def SmallPinnedAtom (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop :=
  ∃ T : Finset (Fin 64), T.card ≤ 2 ∧ (∀ x ∈ T, 5 ≤ x.val ∧ x ≠ b) ∧ PinnedAtom obs T b f

lemma PinnedAtom.small {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool}
    (hf : PinnedAtom obs ∅ b f) : SmallPinnedAtom obs b f :=
  ⟨∅, by simp, by simp, hf⟩

lemma pinnedObsFn_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {V : Finset (Fin 64)} {b : Fin 64} (hb5 : 5 ≤ b.val) (hbV : b ∉ V) (hV : ∀ x ∈ V, 5 ≤ x.val)
    (hVc : V.card ≤ 8) (i j : Fin 64) (G : Bool → Bool → Bool)
    (heq : ∀ w : u64, (∀ x ∈ V, w.getLsbD x.val = true) →
      w.getLsbD b.val = G ((obs w).getLsbD i.val) ((obs w).getLsbD j.val)) : False := by
  have hVc' : (insert b V).card ≤ 9 := (Finset.card_insert_le b V).trans (by omega)
  have hVh : ∀ x ∈ insert b V, 5 ≤ x.val := (Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hV⟩
  have hV' : ∀ {w : u64}, (∀ x ∈ insert b V, w.getLsbD x.val = true) →
      (∀ x ∈ V, w.getLsbD x.val = true) ∧ w.getLsbD b.val = true := fun hw =>
    ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw b (Finset.mem_insert_self b V)⟩
  by_cases hzero : ∃ x y : Bool, (i = j → x = y) ∧ G x y = false
  · obtain ⟨x, y, hxy, hG⟩ := hzero
    obtain ⟨w, hw, hi, hj⟩ : ∃ w : u64, (∀ p ∈ insert b V, w.getLsbD p.val = true) ∧
        (obs w).getLsbD i.val = x ∧ (obs w).getLsbD j.val = y := by
      by_cases hij : i = j
      · subst hij
        obtain rfl := hxy rfl
        cases x
        · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert b V) i hVc' hVh
          exact ⟨w, hw, hi, hi⟩
        · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true (insert b V) i hVc' hVh
          exact ⟨w, hw, hi, hi⟩
      · exact hobs.highBits_one_obs_pattern (insert b V) i j x y hVc' hVh hij
    have h := heq w (hV' hw).1
    rw [(hV' hw).2, hi, hj, hG] at h
    exact Bool.noConfusion h
  · push Not at hzero
    have h := heq (pinSeed V) fun x hx => pinSeed_mem hx
    rw [pinSeed_not_mem hbV] at h
    exact hzero _ _ (fun hij => by rw [hij]) h.symm

lemma pinnedAtom_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {T : Finset (Fin 64)} {b : Fin 64} (hb5 : 5 ≤ b.val) (hbT : b ∉ T) (hT : ∀ x ∈ T, 5 ≤ x.val)
    (hTc : T.card ≤ 4) {f g : u64 → Bool} (hf : PinnedAtom obs T b f) (hg : PinnedAtom obs T b g)
    (isX : Bool)
    (heq : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
      w.getLsbD b.val = boolBin isX (f w) (g w)) : False := by
  obtain ⟨Yf, cf, ff, pf, hYfc, hYf, hfv⟩ := hf
  obtain ⟨Yg, cg, fg, pg, hYgc, hYg, hgv⟩ := hg
  have hmem : ∀ {x}, x ∈ T ∪ Yf ∪ Yg → 5 ≤ x.val ∧ x ≠ b := fun {x} hx => by
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    exacts [⟨hT x hx, fun h => hbT (h ▸ hx)⟩, hYf x hx, hYg x hx]
  have hpin : ∀ {w : u64}, (∀ x ∈ T ∪ Yf ∪ Yg, w.getLsbD x.val = true) →
      (∀ x ∈ T, w.getLsbD x.val = true) ∧ (∀ x ∈ Yf, w.getLsbD x.val = true) ∧
        ∀ x ∈ Yg, w.getLsbD x.val = true := fun hw =>
    ⟨fun x hx => hw x (by simp [hx]), fun x hx => hw x (by simp [hx]),
      fun x hx => hw x (by simp [hx])⟩
  refine pinnedObsFn_ne_highBit hobs hb5 (fun h => (hmem h).2 rfl) (fun x hx => (hmem hx).1)
    ((Finset.card_union_le _ _).trans (by have := Finset.card_union_le T Yf; omega)) pf pg
    (fun x y => boolBin isX (cf ^^ (ff && x)) (cg ^^ (fg && y))) fun w hw => ?_
  obtain ⟨hwT, hwf, hwg⟩ := hpin hw
  rw [heq w hwT, hfv w hwT hwf, hgv w hwT hwg]

lemma pinnedAtom_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {T : Finset (Fin 64)} {b : Fin 64} (hb5 : 5 ≤ b.val) (hbT : b ∉ T) (hT : ∀ x ∈ T, 5 ≤ x.val)
    (hTc : T.card ≤ 4) {f : u64 → Bool} (hf : PinnedAtom obs T b f)
    (heq : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → w.getLsbD b.val = f w) : False :=
  pinnedAtom_bin_ne_highBit hobs hb5 hbT hT hTc hf (.zero (f := fun _ => false) fun _ _ => rfl) true
    fun w hw => by rw [heq w hw, boolBin_true, Bool.xor_false]

lemma pinnedGate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {b : Fin 64}
    (hb5 : 5 ≤ b.val) {f g : u64 → Bool} (hf : SmallPinnedAtom obs b f)
    (hg : SmallPinnedAtom obs b g) (isX : Bool)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isX (f w) (g w)) : False := by
  obtain ⟨Tf, hTfc, hTf, hf⟩ := hf
  obtain ⟨Tg, hTgc, hTg, hg⟩ := hg
  have hmem : ∀ x ∈ Tf ∪ Tg, 5 ≤ x.val ∧ x ≠ b := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    exacts [hTf x hx, hTg x hx]
  exact pinnedAtom_bin_ne_highBit hobs hb5 (fun h => (hmem b h).2 rfl) (fun x hx => (hmem x hx).1)
    ((Finset.card_union_le Tf Tg).trans (by omega)) (hf.mono Finset.subset_union_left)
    (hg.mono Finset.subset_union_right) isX fun w _ => heq w

inductive DigitKind (obs : u64 → u64) (b x i : Fin 64) (d : u64 → Bool) : Prop
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ b → (∀ w, d w = w.getLsbD m.val) → DigitKind obs b x i d
  | seedXorObs : (∀ w, d w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) → DigitKind obs b x i d
  | zeroOnTrue (S : Finset (Fin 64)) : S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ b) →
      (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) → DigitKind obs b x i d

lemma DigitKind.small {obs : u64 → u64} {b x i : Fin 64} (hx5 : 5 ≤ x.val) (hxb : x ≠ b)
    {d : u64 → Bool} (hd : DigitKind obs b x i d) : SmallPinnedAtom obs b d := by
  cases hd with
  | seed m hm5 hmb hm => exact (PinnedAtom.seedBit hm5 hmb hm).small
  | seedXorObs hxv => exact (PinnedAtom.seedXorObs hx5 hxb i hxv).small
  | zeroOnTrue S hSc hSP hF => exact ⟨S, hSc.trans (by norm_num), hSP, .zero hF⟩

lemma DigitKind.boolBin_small {obs : u64 → u64} {b x i : Fin 64} (hx5 : 5 ≤ x.val) (hxb : x ≠ b)
    {d e : u64 → Bool} (hd : DigitKind obs b x i d) (he : DigitKind obs b x i e) (isX : Bool) :
    SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := by
  have hzero : ∀ {d e : u64 → Bool} (isX : Bool) (S : Finset (Fin 64)), S.card ≤ 1 →
      (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ b) → (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) →
      DigitKind obs b x i e → SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := by
    intro d e isX S hSc hSP hF he
    have hS2 : S.card ≤ 2 := hSc.trans (by norm_num)
    cases he with
    | seed m hm5 hmb hm =>
      exact ⟨S, hS2, hSP, .bin_zero hF (.seedBit hm5 hmb hm) isX fun w => boolBin_comm _ _ _⟩
    | seedXorObs hxv =>
      exact ⟨S, hS2, hSP, .bin_zero hF (.seedXorObs hx5 hxb i hxv) isX fun w => boolBin_comm _ _ _⟩
    | zeroOnTrue S' hS'c hS'P hF' =>
      refine ⟨S ∪ S', (Finset.card_union_le S S').trans (by omega), fun p hp => ?_,
        PinnedAtom.zero fun w hw => ?_⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        exacts [hSP p hp, hS'P p hp]
      · show boolBin isX _ _ = _
        rw [hF w fun p hp => hw p (Finset.mem_union_left _ hp),
          hF' w fun p hp => hw p (Finset.mem_union_right _ hp)]
        cases isX <;> rfl
  have hseedObs : ∀ {m : Fin 64} {d e : u64 → Bool}, 5 ≤ m.val → m ≠ b →
      (∀ w, d w = w.getLsbD m.val) → (∀ w, e w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) →
      SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := fun {m d e} hm5 hmb hm hxv =>
    PinnedAtom.small ⟨{m, x}, boolBin isX true true, true, i, Finset.card_le_two,
      by simp [hm5, hmb, hx5, hxb], fun w _ hY => by
        show boolBin isX (d w) (e w) = _
        rw [hm w, hxv w, hY m (by simp), hY x (by simp), Bool.true_and]
        cases isX <;> cases (obs w).getLsbD i.val <;> rfl⟩
  cases hd with
  | seed m hm5 hmb hm =>
    cases he with
    | seed m' hm'5 hm'b hm' =>
      exact (PinnedAtom.seed2 hm5 hmb hm'5 hm'b isX false 0 fun w => by
        rw [hm w, hm' w, Bool.false_and, Bool.xor_false]).small
    | seedXorObs hxv' => exact hseedObs hm5 hmb hm hxv'
    | zeroOnTrue S hSc hSP hF =>
      simpa only [boolBin_comm] using hzero isX S hSc hSP hF (.seed m hm5 hmb hm)
  | seedXorObs hxv =>
    cases he with
    | seed m' hm'5 hm'b hm' => simpa only [boolBin_comm] using hseedObs hm'5 hm'b hm' hxv
    | seedXorObs hxv' =>
      cases isX
      · exact (PinnedAtom.seedXorObs hx5 hxb i fun w => by
          rw [boolBin_false, hxv w, hxv' w, Bool.and_self]).small
      · exact PinnedAtom.small (PinnedAtom.zero fun w _ => by
          rw [boolBin_true, hxv w, hxv' w, Bool.xor_self])
    | zeroOnTrue S hSc hSP hF =>
      simpa only [boolBin_comm] using hzero isX S hSc hSP hF (.seedXorObs hxv)
  | zeroOnTrue S hSc hSP hF => exact hzero isX S hSc hSP hF he

inductive SeedObsAtom (obs : u64 → u64) (Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → SeedObsAtom obs Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ Q → (∀ w, f w = w.getLsbD m.val) → SeedObsAtom obs Q f

inductive PinAtom (obs : u64 → u64) (P Q i : Fin 64) (f : u64 → Bool) : Prop
  | atom : SeedObsAtom obs Q f → PinAtom obs P Q i f
  | pin : (∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) → PinAtom obs P Q i f

lemma SeedObsAtom.evenShape {obs : u64 → u64} {Q : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : EvenShape obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm => exact .seed hm5 hmQ hm

lemma PinAtom.evenShape {obs : u64 → u64} {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hPQ : P ≠ Q)
    {f : u64 → Bool} (hf : PinAtom obs P Q i f) : EvenShape obs Q f := by
  cases hf with
  | atom ha => exact ha.evenShape
  | pin hp => exact .seedXorObs P i hP5 hPQ hp

lemma SeedObsAtom.bin_evenShape {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) (isX : Bool) :
    EvenShape obs Q (fun w => boolBin isX (f w) (g w)) := by
  cases isX
  · cases hf with
    | seed m hm5 hmQ hm =>
      exact .zeroOnFalse₁ hm5 hmQ fun w hw => by rw [boolBin_false, hm w, hw, Bool.false_and]
    | obsBit s hs =>
      cases hg with
      | seed m hm5 hmQ hm =>
        exact .zeroOnFalse₁ hm5 hmQ fun w hw => by rw [boolBin_false, hm w, hw, Bool.and_false]
      | obsBit t ht => exact .obsAnd s t fun w => by rw [boolBin_false, hs w, ht w]
  · cases hf with
    | obsBit s hs =>
      cases hg with
      | obsBit t ht => exact .obsXor s t fun w => by rw [boolBin_true, hs w, ht w]
      | seed m hm5 hmQ hm =>
        exact .seedXorObs m s hm5 hmQ fun w => by rw [boolBin_true, hs w, hm w, Bool.xor_comm]
    | seed m hm5 hmQ hm =>
      cases hg with
      | obsBit t ht => exact .seedXorObs m t hm5 hmQ fun w => by rw [boolBin_true, hm w, ht w]
      | seed m' hm'5 hm'Q hm' =>
        exact .seedXorSeed hm5 hm'5 hmQ hm'Q fun w => by rw [boolBin_true, hm w, hm' w]

lemma SeedObsAtom.and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Fin 64}
    (hT5 : 5 ≤ T.val) {x : u64 → Bool} (hx : SeedObsAtom obs T x) (y : u64 → Bool) :
    ¬ ∀ w, w.getLsbD T.val = (x w && y w) := by
  intro h
  cases hx with
  | obsBit s hs => exact hobs.obs_and_ne_highBit s T hT5 y fun w => by rw [h w, hs w]
  | seed m _ hmT hm => exact highBit_ne_bit_and hmT y fun w => by rw [h w, hm w]

lemma pinAtom_xor3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = (a w ^^ b w ^^ g w)) : False := by
  have hkill : ∀ {x y z : u64 → Bool}, PinAtom obs P Q i x → SeedObsAtom obs Q y →
      SeedObsAtom obs Q z → (∀ w, w.getLsbD Q.val = boolBin true (x w) (y w ^^ z w)) → False :=
    fun hx hy hz => evenShape_bin_ne_highBit hobs hQ5 true (hx.evenShape hP5 hPQ) (hy.bin_evenShape hz true)
  rcases hb with hb | hb <;> rcases hg with hg | hg
  · exact hkill ha hb hg fun w => by rw [heq w, boolBin_true, Bool.xor_assoc]
  · rcases ha with ha | ha
    · exact hkill (.pin hg) ha hb fun w => by
        rw [heq w, boolBin_true]; simp [Bool.xor_comm]
    · exact evenShape_ne_highBit hobs hQ5 hb.evenShape fun w => by
        rw [heq w, ha w, hg w]; exact (by decide : ∀ x y : Bool, (x ^^ y ^^ x) = y) _ _
  · rcases ha with ha | ha
    · exact hkill (.pin hb) ha hg fun w => by
        rw [heq w, boolBin_true]; simp [Bool.xor_left_comm]
    · exact evenShape_ne_highBit hobs hQ5 hg.evenShape fun w => by
        rw [heq w, ha w, hb w, Bool.xor_self, Bool.false_xor]
  · exact evenShape_ne_highBit hobs hQ5 (ha.evenShape hP5 hPQ) fun w => by
      rw [heq w, hb w, hg w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma pinAtom_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (boolBin isX₁ (a w) (b w)) (g w)) : False := by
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
  have hseed : ∀ x : Fin 64, 5 ≤ x.val → x ≠ Q →
      (∀ w : u64, w.getLsbD x.val = false → (a w && b w) = false) → False := fun x hx5 hxQ hZ =>
    evenShape_bin_ne_highBit hobs hQ5 true (.zeroOnFalse₁ hx5 hxQ hZ) (hg.evenShape hP5 hPQ) heq'
  have hobsPin : ∀ (s : Fin 64) {y z : u64 → Bool}, (∀ w, y w = (obs w).getLsbD s.val) →
      (∀ w, z w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      (∀ w, w.getLsbD Q.val = ((y w && z w) ^^ g w)) → False := by
    intro s y z hy hz hyz
    rcases hg with (⟨r, hr⟩ | ⟨m, hm5, hmQ, hm⟩) | hg
    · exact obs_xor_and_ne_highBit_even hobs false r s Q hQ5 z fun w => by
        rw [hyz w, hr w, hy w, Bool.xor_false, Bool.xor_comm]
    · exact obs_and_ne_xor_highBits_even hobs s Q m hmQ.symm hQ5 hm5 z fun w => by
        rw [hyz w, hm w, hy w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hw := hyz w₁
      rw [hpin₁ hz, Bool.and_false, hpin₁ hg, hQ₁] at hw
      exact Bool.noConfusion hw
  rcases ha with (⟨s, hs⟩ | ⟨x, hx5, hxQ, hx⟩) | ha
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact evenShape_bin_ne_highBit hobs hQ5 true
        (EvenShape.obsAnd (f := fun w => a w && b w) s t fun w => by rw [hs w, ht w])
        (hg.evenShape hP5 hPQ) fun w => by rw [heq' w, boolBin_true]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact hobsPin s hs hb heq'
  · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.false_and]
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact hobsPin t ht ha fun w => by rw [heq' w, Bool.and_comm]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact evenShape_bin_ne_highBit hobs hQ5 true (PinAtom.evenShape hP5 hPQ (.pin ha))
        (hg.evenShape hP5 hPQ) fun w => by rw [heq' w, boolBin_true, ha w, hb w, Bool.and_self]

lemma pinAtom_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b f g : u64 → Bool} (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b)
    (hf : PinAtom obs P Q i f ∨ ∀ w, f w = boolBin isX₁ (a w) (b w))
    (hg : PinAtom obs P Q i g ∨ ∀ w, g w = boolBin isX₁ (a w) (b w))
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact evenShape_bin_ne_highBit hobs hQ5 isX₂ (hf.evenShape hP5 hPQ) (hg.evenShape hP5 hPQ) heq
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hf fun w => by
      rw [heq w, hg w]; exact boolBin_comm _ _ _
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hg fun w => by
      rw [heq w, hf w]
  · cases isX₂
    · exact evenShape_bin_ne_highBit hobs hQ5 isX₁ (ha.evenShape hP5 hPQ) (hb.evenShape hP5 hPQ)
        fun w => by rw [heq w, hf w, hg w, boolBin_false, Bool.and_self]
    · exact not_const_highBit Q false fun w => by
        rw [heq w, hf w, hg w, boolBin_true, Bool.xor_self]

inductive Seed2Partner (obs : u64 → u64) (Q a₁ a₂ p : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (q : Fin 64) : (∀ w, f w = (obs w).getLsbD q.val) → Seed2Partner obs Q a₁ a₂ p f
  | zeroOnFalse (S : Finset (Fin 64)) : S.card ≤ 2 → Q ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → Seed2Partner obs Q a₁ a₂ p f
  | seedXorObs (a₃ : Fin 64) : 5 ≤ a₃.val → a₃ ≠ Q →
      (∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) → Seed2Partner obs Q a₁ a₂ p f
  | self : (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) →
      Seed2Partner obs Q a₁ a₂ p f

lemma SeedObsAtom.seed2Partner {obs : u64 → u64} {Q a₁ a₂ p : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : Seed2Partner obs Q a₁ a₂ p f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .zeroOnFalse {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

lemma Seed2Partner.zeroOnFalse₂ {obs : u64 → u64} {Q a₁ a₂ p x y : Fin 64} (hx5 : 5 ≤ x.val)
    (hy5 : 5 ≤ y.val) (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    Seed2Partner obs Q a₁ a₂ p f :=
  .zeroOnFalse {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (by simp)) (hw y (by simp))

lemma evenShape_bin_seed2XorObs_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b a₁ a₂ p : Fin 64} (hb5 : 5 ≤ b.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁b : a₁ ≠ b) (ha₂b : a₂ ≠ b) (isXor : Bool) {f : u64 → Bool}
    (hf : Seed2Partner obs b a₁ a₂ p f)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w)
      (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) : False := by
  cases isXor
  · obtain ⟨w, hw, hp0⟩ := hobs.highBits_one_obs_false {b, a₁, a₂} p
      (Finset.card_le_three.trans (by norm_num)) (by simp [hb5, ha₁5, ha₂5])
    have h := heq w
    rw [boolBin_false, hw b (by simp), hw a₁ (by simp), hw a₂ (by simp), hp0,
      Bool.xor_self, Bool.false_xor, Bool.and_false] at h
    exact Bool.noConfusion h
  · cases hf with
    | obsBit q hq =>
      exact evenShape_bin_ne_highBit hobs hb5 true (.seedXorObs a₁ q ha₁5 ha₁b fun _ => rfl)
        (.seedXorObs a₂ p ha₂5 ha₂b fun _ => rfl) fun w => by
          rw [heq w, boolBin_true, boolBin_true, hq w]
          simp [Bool.xor_left_comm]
    | zeroOnFalse S hSc hbS hSh hZ =>
      exact zeroPinned_obsBit_ne_highBit hobs hb5
        ((Finset.card_insert_le a₁ (insert a₂ S)).trans (by have := Finset.card_insert_le a₂ S; omega))
        (by simpa [ha₁5, ha₂5] using hSh) p fun w hw => by
        rw [heq w, boolBin_true, hZ w (fun x hx => hw x (by simp [hx])),
          hw a₁ (by simp), hw a₂ (by simp), Bool.false_xor, Bool.false_xor, Bool.false_xor]
    | seedXorObs a₃ _ ha₃b ha₃ =>
      have hw := heq (BitVec.twoPow 64 b.val)
      rw [boolBin_true, ha₃, twoPow_getLsbD_self, twoPow_getLsbD b a₃, twoPow_getLsbD b a₁,
        twoPow_getLsbD b a₂, decide_eq_false ha₃b, decide_eq_false ha₁b, decide_eq_false ha₂b] at hw
      simp at hw
    | self hs => exact not_const_highBit b false fun w => by rw [heq w, boolBin_true, hs w, Bool.xor_self]

lemma seed2Partner_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {Q a₁ a₂ p : Fin 64} (hQ5 : 5 ≤ Q.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁Q : a₁ ≠ Q) (ha₂Q : a₂ ≠ Q) (isX : Bool) {f g : u64 → Bool}
    (hf : Seed2Partner obs Q a₁ a₂ p f) (hg : Seed2Partner obs Q a₁ a₂ p g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX (f w) (g w)) : False := by
  have hlin : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) ∨
        EvenShape obs Q f := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inr (.obsBit q hq)
    | zeroOnFalse S hS hQS hS5 hZ => exact Or.inr (.zeroOnFalse S hS hQS hS5 hZ)
    | seedXorObs a₃ ha₃5 ha₃Q ha₃ => exact Or.inr (.seedXorObs a₃ p ha₃5 ha₃Q ha₃)
    | self hs => exact Or.inl hs
  rcases hlin hg with hg' | hg'
  · exact evenShape_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX hf
      fun w => by rw [heq w, hg' w]
  · rcases hlin hf with hf' | hf'
    · exact evenShape_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX hg
        fun w => by rw [heq w, hf' w]; exact boolBin_comm _ _ _
    · exact evenShape_bin_ne_highBit hobs hQ5 isX hf' hg' heq

lemma obsGatePin_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (z w)) : False := by
  have hcancel := bool_xor_solve
  cases isX₂
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩)
    · exact (Obs1.of_boolBin isX p q).ne_xor_highSeedBits hobs hQ5 hP5 hPQ.symm fun w => by
        have hQz := heq w; rw [boolBin_false, hf w, Bool.and_self, hz w] at hQz
        rw [hQz]; exact hcancel _ _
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
        exact bool_xor_cancel_right _ _
    · exact (Obs1.of_boolBin isX p q).xor_bit_ne_xor_highSeedBits hobs hQ5 hP5 hPQ.symm r fun w => by
        rw [heq w, boolBin_true, hr w, hz w]
        exact (by decide : ∀ x y z : Bool, (x ^^ z) = ((x ^^ (y ^^ z)) ^^ y)) _ _ _
    · obtain ⟨w, hall, hp0, hq0⟩ := hobs.highBits_one_obs_zero_zero {Q, m, P} p q
        (Finset.card_le_three.trans (by norm_num)) (by simp [hQ5, hm5, hP5])
      have hw := heq w
      rw [boolBin_true, hm w, hz w, hall Q (by simp), hall m (by simp), hall P (by simp), hp0,
        hq0] at hw
      revert hw; cases isX <;> decide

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
        SeedObsAtom obs Q x) → EvenShape obs Q x := fun hx =>
    hx.elim (pred_of_pointwise (.obs1 (Obs1.of_boolBin isX p q))) SeedObsAtom.evenShape
  rcases hg with hg | hg
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz hf fun w => by rw [heq w, hg w]
  rcases hf with hf | hf
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz (Or.inr hg) fun w => by
      rw [heq w, hf w, boolBin_comm]
  · exact evenShape_bin_ne_highBit hobs hQ5 isX₂ (hlin hf) (hlin hg) heq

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

lemma BaseAtom.pinned {obs : u64 → u64} {P Q b : Fin 64} (hb : b = P ∨ b = Q)
    {f : u64 → Bool} (hf : BaseAtom obs P Q f) (T : Finset (Fin 64)) : PinnedAtom obs T b f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmP hmQ hm =>
    exact .seedBit hm5 (by rcases hb with rfl | rfl <;> assumption) hm

lemma outputFirst_pin {obs : u64 → u64} (hobs : EvenParityObsProps obs) {P p q : Fin 64}
    (hP5 : 5 ≤ P.val) (isXL isX₀ : Bool) (D : (u64 → Bool) → Prop) {δ : u64 → Bool}
    (hδ : D δ ∨ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ ∀ w, δ w = w.getLsbD m.val)
    (hPeq : ∀ w, w.getLsbD P.val =
      boolBin isX₀ (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) (δ w)) :
    isX₀ = true ∧ D δ := by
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
  exact (Obs1.of_boolBin isXL p q).ne_xor_highSeedBits hobs hP5 hm5 hmP.symm fun w => by
    rw [hPeq w, boolBin_true, hm w]; exact bool_xor_solve_left _ _

inductive OutLeaf (obs : u64 → u64) (P Q : Fin 64) (α f : u64 → Bool) : Prop
  | base : BaseAtom obs P Q f → OutLeaf obs P Q α f
  | digit : (∀ w, f w = α w) → OutLeaf obs P Q α f
  | seedP : (∀ w, f w = w.getLsbD P.val) → OutLeaf obs P Q α f

inductive OutWire (obs : u64 → u64) (P Q : Fin 64) (α X f : u64 → Bool) : Prop
  | leaf : OutLeaf obs P Q α f → OutWire obs P Q α X f
  | extra : (∀ w, f w = X w) → OutWire obs P Q α X f

inductive OutExtra (obs : u64 → u64) (P Q : Fin 64) (α : u64 → Bool) (isXL : Bool)
    (p q : Fin 64) (X : u64 → Bool) : Prop
  | lhs : (∀ w, X w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) →
      OutExtra obs P Q α isXL p q X
  | shape : p = q → isXL = false → EvenShape obs Q X → OutExtra obs P Q α isXL p q X
  | mix (isXN : Bool) (a b : u64 → Bool) : p = q → isXL = false → OutLeaf obs P Q α a →
      OutLeaf obs P Q α b → (∀ w, X w = boolBin isXN (a w) (b w)) → OutExtra obs P Q α isXL p q X

lemma OutLeaf.elim {obs : u64 → u64} {P Q : Fin 64} {α f : u64 → Bool}
    {C : (u64 → Bool) → Prop} (hf : OutLeaf obs P Q α f) (hB : ∀ x, BaseAtom obs P Q x → C x)
    (hα : C α) (hP : C fun w => w.getLsbD P.val) : C f := by
  rcases hf with hf | hf | hf
  · exact hB _ hf
  · exact pred_of_pointwise hα hf
  · exact pred_of_pointwise hP hf

lemma OutWire.elim {obs : u64 → u64} {P Q : Fin 64} {α X f : u64 → Bool}
    {C : (u64 → Bool) → Prop} (hf : OutWire obs P Q α X f) (hB : ∀ x, BaseAtom obs P Q x → C x)
    (hα : C α) (hP : C fun w => w.getLsbD P.val) (hX : C X) : C f := by
  rcases hf with hf | hf
  · exact hf.elim hB hα hP
  · exact pred_of_pointwise hX hf

lemma outputFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isXL isX₂ : Bool)
    {α X f g : u64 → Bool}
    (hPeq : ∀ w, w.getLsbD P.val =
      (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) ^^ α w))
    (hX : OutExtra obs P Q α isXL p q X) (hf : OutWire obs P Q α X f) (hg : OutWire obs P Q α X g)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, BaseAtom obs P Q x → C x) → C α →
      C (fun w => w.getLsbD P.val) → C X → C f ∧ C g := fun C hB hα hP' hX' =>
    ⟨hf.elim hB hα hP' hX', hg.elim hB hα hP' hX'⟩
  have hαe : ∀ w, α w = (w.getLsbD P.val ^^
      boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := fun w => by
    rw [hPeq w]; exact bool_xor_solve _ _
  have hαpin : p = q → isXL = false → PinAtom obs P Q p α := by
    rintro rfl rfl
    exact .pin fun w => by rw [hαe w, boolBin_false, Bool.and_self]
  rcases hX with hX | ⟨rfl, rfl, hX⟩ | ⟨isXN, a, b, rfl, rfl, ha, hb, hXe⟩
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => (∀ w, x w = α w) ∨
        (∀ w, x w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x)
      (fun _ hx => Or.inr (Or.inr hx.atomQ)) (Or.inl fun _ => rfl) (Or.inr (Or.inr hPatom))
      (Or.inr (Or.inl hX))
    exact obsGatePin_gate_ne_highBit hobs hP5 hQ5 hPQ isXL isX₂ hαe hCf hCg hQeq
  · obtain ⟨hCf, hCg⟩ := hcls (EvenShape obs Q) (fun _ hx => hx.atomQ.evenShape)
      ((hαpin rfl rfl).evenShape hP5 hPQ) hPatom.evenShape hX
    exact evenShape_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  · have hatom : ∀ {a : u64 → Bool}, OutLeaf obs P Q α a → PinAtom obs P Q p a := fun ha =>
      ha.elim (fun _ hx => .atom hx.atomQ) (hαpin rfl rfl) (.atom hPatom)
    obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q p x ∨ ∀ w, x w = boolBin isXN (a w) (b w))
      (fun _ hx => Or.inl (.atom hx.atomQ)) (Or.inl (hαpin rfl rfl)) (Or.inl (.atom hPatom))
      (Or.inr hXe)
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXN isX₂ (hatom ha) (hatom hb) hCf hCg hQeq

inductive MixInput (obs : u64 → u64) (P Q : Fin 64) (α N u : u64 → Bool) : Prop
  | base : BaseAtom obs P Q u → MixInput obs P Q α N u
  | digit : (∀ w, u w = α w) → MixInput obs P Q α N u
  | gate : (∀ w, u w = N w) → MixInput obs P Q α N u

inductive MixWire (obs : u64 → u64) (P Q : Fin 64) (α N : u64 → Bool) (s : Fin 64)
    (f : u64 → Bool) : Prop
  | input : MixInput obs P Q α N f → MixWire obs P Q α N s f
  | seed : (∀ w, f w = w.getLsbD s.val) → MixWire obs P Q α N s f

lemma mixFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₀ isX₁ isX₂ : Bool)
    {α N u v f g : u64 → Bool}
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (α w))
    (hu : MixInput obs P Q α N u) (hv : MixInput obs P Q α N v)
    (hPeq : ∀ w, w.getLsbD P.val = boolBin isX₁ (u w) (v w))
    (hf : MixWire obs P Q α N P f) (hg : MixWire obs P Q α N P g)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hobsA : ∀ {T : Fin 64} (s : Fin 64), SeedObsAtom obs T (fun w => (obs w).getLsbD s.val) :=
    fun s => .obsBit s fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, SeedObsAtom obs Q x → C x) → C α → C N →
      C f ∧ C g := by
    intro C hA hα' hN'
    have key : ∀ {x : u64 → Bool}, MixWire obs P Q α N P x → C x := fun hx => by
      rcases hx with (hx | hx | hx) | hx
      · exact hA _ hx.atomQ
      · exact pred_of_pointwise hα' hx
      · exact pred_of_pointwise hN' hx
      · exact hA _ (pred_of_pointwise hPatom hx)
    exact ⟨key hf, key hg⟩
  have finLin : EvenShape obs Q α → EvenShape obs Q N → False := fun hα' hN' => by
    obtain ⟨hCf, hCg⟩ := hcls (EvenShape obs Q) (fun _ hx => hx.evenShape) hα' hN'
    exact evenShape_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  have finPin : ∀ (s : Fin 64) (isXg : Bool) {a b : u64 → Bool}, PinAtom obs P Q s a →
      PinAtom obs P Q s b → (PinAtom obs P Q s α ∨ ∀ w, α w = boolBin isXg (a w) (b w)) →
      (PinAtom obs P Q s N ∨ ∀ w, N w = boolBin isXg (a w) (b w)) → False := by
    intro s isXg a b ha hb hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q s x ∨ ∀ w, x w = boolBin isXg (a w) (b w))
      (fun _ hx => Or.inl (.atom hx)) hα' hN'
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXg isX₂ ha hb hCf hCg hQeq
  have finSeed2 : ∀ (m p : Fin 64), 5 ≤ m.val → m ≠ Q → Seed2Partner obs Q P m p α →
      Seed2Partner obs Q P m p N → False := by
    intro m p hm5 hmQ hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (Seed2Partner obs Q P m p) (fun _ hx => hx.seed2Partner) hα' hN'
    exact seed2Partner_gate_ne_highBit hobs hQ5 hP5 hm5 hPQ hmQ isX₂ hCf hCg hQeq
  have hxor_cancel := bool_xor_solve_left
  have hαα : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (α w)) → False := fun h => by
    cases isX₁
    · have hαA : SeedObsAtom obs Q α :=
        pred_of_pointwise hPatom fun w => by rw [h w, boolBin_false, Bool.and_self]
      exact finLin hαA.evenShape (pred_of_pointwise ((hobsA i).bin_evenShape hαA isX₀) hN)
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
  have hNN : (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (N w)) → False := fun h => by
    cases isX₁
    swap
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
    have hPN : ∀ w, w.getLsbD P.val = boolBin isX₀ ((obs w).getLsbD i.val) (α w) := fun w => by
      rw [h w, boolBin_false, Bool.and_self, hN w]
    cases isX₀
    · exact hobs.obs_and_ne_highBit i P hP5 α fun w => by rw [hPN w, boolBin_false]
    · have hα : PinAtom obs P Q i α := .pin fun w => by
        rw [hPN w, boolBin_true]
        exact bool_xor_solve _ _
      exact finLin (hα.evenShape hP5 hPQ)
        (pred_of_pointwise hPatom.evenShape fun w => by rw [hN w, ← hPN w])
  have hαB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 α fun w => by rw [h w, boolBin_false, Bool.and_comm]
    have hα : ∀ w, α w = (w.getLsbD P.val ^^ b w) := fun w => by
      rw [h w, boolBin_true]; exact hxor_cancel _ _
    have hα0 : ∀ {m : Fin 64}, (∀ w, b w = w.getLsbD m.val) → ∀ w : u64,
        w.getLsbD P.val = false → w.getLsbD m.val = false → α w = false :=
      fun hm w h1 h2 => by rw [hα w, hm w, h1, h2]; rfl
    cases isX₀ <;> cases hb
    case false.obsBit s hs | true.obsBit s hs =>
      have hαs : PinAtom obs P Q s α := .pin fun w => by rw [hα w, hs w]
      exact finPin s _ (.atom (hobsA i)) hαs (Or.inl hαs) (Or.inr hN)
    case false.seed m hm5 _ hmQ hm =>
      exact finLin (EvenShape.zeroOnFalse₂ hP5 hm5 hPQ hmQ (hα0 hm))
        (EvenShape.zeroOnFalse₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by
          rw [hN w, boolBin_false, hα0 hm w h1 h2, Bool.and_false])
    case true.seed m hm5 _ hmQ hm =>
      exact finSeed2 m i hm5 hmQ (Seed2Partner.zeroOnFalse₂ hP5 hm5 hPQ hmQ (hα0 hm))
        (.self fun w => by
          rw [hN w, boolBin_true, hα w, hm w]
          simp [Bool.xor_comm])
  have hNB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 N fun w => by rw [h w, boolBin_false, Bool.and_comm]
    cases isX₀ <;> cases hb
    case false.obsBit s hs =>
      exact obs_xor_and_ne_highBit_even hobs false s i P hP5 α fun w => by
        rw [h w, boolBin_true, hN w, boolBin_false, hs w]
        simp [Bool.xor_comm]
    case false.seed m hm5 hmP _ hm =>
      exact obs_and_ne_xor_highBits_even hobs i P m hmP.symm hP5 hm5 α fun w => by
        rw [h w, boolBin_true, hN w, boolBin_false, hm w]; exact hxor_cancel _ _
    case true.obsBit s hs =>
      have hNs : PinAtom obs P Q s N := .pin fun w => by
        rw [h w, boolBin_true, hs w]; exact hxor_cancel _ _
      exact finPin s true (.atom (hobsA i)) hNs (Or.inr fun w => by
          rw [hN w, boolBin_true, boolBin_true]
          exact (bool_xor_cancel_left _ _).symm) (Or.inl hNs)
    case true.seed m hm5 _ hmQ hm =>
      have hNe : ∀ w, N w = (w.getLsbD P.val ^^ w.getLsbD m.val) := fun w => by
        rw [h w, boolBin_true, hm w]; exact hxor_cancel _ _
      refine finSeed2 m i hm5 hmQ (.self fun w => ?_)
        (Seed2Partner.zeroOnFalse₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by rw [hNe w, h1, h2]; rfl)
      have hw := hN w
      rw [boolBin_true, hNe w] at hw
      rw [hw]; exact bool_xor_solve _ _
  have hαN : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (N w)) → False := fun h => by
    obtain ⟨w₁, hP₁, hi₁⟩ := hobs.highBit_one_obs_true hP5 i
    obtain ⟨w₂, hP₂, hi₂⟩ := hobs.highBits_one_obs_false {P} i (by simp) (by simpa using hP5)
    have h1 := h w₁; have h2 := h w₂
    rw [hN w₁, hP₁, hi₁] at h1
    rw [hN w₂, hP₂ P (Finset.mem_singleton_self P), hi₂] at h2
    exact (by decide : ∀ x₀ x₁ a b : Bool, true = boolBin x₁ a (boolBin x₀ true a) →
      true = boolBin x₁ b (boolBin x₀ false b) → False) isX₀ isX₁ _ _ h1 h2
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact evenShape_ne_highBit hobs hP5 (hu.atomP.bin_evenShape hv.atomP isX₁) hPeq
  · exact hαB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hNB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hαB hv fun w => by rw [hPeq w, hu w]
  · exact hαα fun w => by rw [hPeq w, hu w, hv w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w]
  · exact hNB hv fun w => by rw [hPeq w, hu w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w, boolBin_comm]
  · exact hNN fun w => by rw [hPeq w, hu w, hv w]

lemma notMem_outputsOf_of_mem {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x y : WireClass}
    {k : Fin 64} (hk : k ∈ outputsOf c x) (hxy : x ≠ y := by simp) : k ∉ outputsOf c y :=
  fun h' => hxy ((mem_outputsOf.mp hk).symm.trans (mem_outputsOf.mp h'))

lemma mem_outputsOf_of_gate {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x : WireClass} {a : Fin 64}
    {r : Fin c.size} (ha : c.outputs a = .gate r) (hr : r ∈ gatesOf c x) : a ∈ outputsOf c x :=
  mem_outputsOf.mpr (ha ▸ mem_gatesOf.mp hr)

lemma gatesOf_card_zero_absurd {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x : WireClass}
    (h0 : (gatesOf c x).card = 0) {q : Fin c.size} (hq : wireClass c (.gate q) = x) : False :=
  Finset.notMem_empty q (Finset.card_eq_zero.mp h0 ▸ mem_gatesOf.mpr hq)

lemma guessInput_of_no_guessGates {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    (hGg : (gatesOf c .guess).card = 0) {u : Wire (64 + D) c.size} (hu : wireClass c u = .guess) :
    ∃ j : Fin D, u = .input (Fin.natAdd 64 j) := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · rw [wireClass_castAdd] at hu; simp at hu
  · exact ⟨j, rfl⟩
  · exact (gatesOf_card_zero_absurd hGg hu).elim

lemma twoPow_bits_false_of_notMem {a : Fin 64} {S : Finset (Fin 64)} (haS : a ∉ S) :
    ∀ k ∈ S, (BitVec.twoPow 64 a.val).getLsbD k.val = false := fun k hk => by
  rw [twoPow_getLsbD, decide_eq_false (fun h' => by subst h'; exact haS hk)]

lemma twoPow_getLsbD_ne {a k : Fin 64} (h : k ≠ a) :
    (BitVec.twoPow 64 k.val).getLsbD a.val = false := by
  rw [twoPow_getLsbD, decide_eq_false (Ne.symm h)]

lemma obs_low_twoPow_self {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {i : Fin 64} (hi5 : i.val < 5) :
    (obs (BitVec.twoPow 64 i.val)).getLsbD i.val = true := by
  rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD_self]

lemma obs_low_twoPow_ne {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {i k : Fin 64} (hi5 : i.val < 5) (hki : k ≠ i) :
    (obs (BitVec.twoPow 64 k.val)).getLsbD i.val = false := by
  rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD_ne hki]

lemma xor_cleared_at_twoPow {a k : Fin 64} {x g : u64 → Bool} (hka : k ≠ a)
    (hx : x (BitVec.twoPow 64 k.val) = true) (hg : g (BitVec.twoPow 64 k.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w ^^ g w)) : False := by
  have hw := hval (BitVec.twoPow 64 k.val)
  rw [twoPow_getLsbD_ne hka, hx, hg, Bool.xor_false] at hw
  exact Bool.noConfusion hw

lemma xor_cleared_self_at_twoPow {a : Fin 64} {x g : u64 → Bool}
    (hx : x (BitVec.twoPow 64 a.val) = false) (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w ^^ g w)) : False := by
  have hw := hval (BitVec.twoPow 64 a.val)
  rw [twoPow_getLsbD_self, hx, hg, Bool.xor_false] at hw
  exact Bool.noConfusion hw

lemma and_cleared_self_at_twoPow {a : Fin 64} {x g : u64 → Bool}
    (hx : x (BitVec.twoPow 64 a.val) = true) (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w && g w)) : False := by
  have hw := hval (BitVec.twoPow 64 a.val)
  rw [twoPow_getLsbD_self, hx, hg, Bool.and_false] at hw
  exact Bool.noConfusion hw

lemma xor_lowObs_cleared_ne_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a i : Fin 64} (hi5 : i.val < 5) (hia : i ≠ a) {g : u64 → Bool}
    (hg : g (BitVec.twoPow 64 i.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD i.val ^^ g w)) : False :=
  xor_cleared_at_twoPow hia (obs_low_twoPow_self hobs hi5) hg hval

lemma and_lowObs_cleared_self_ne_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a : Fin 64} (ha5 : a.val < 5) {g : u64 → Bool}
    (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD a.val && g w)) : False :=
  and_cleared_self_at_twoPow (obs_low_twoPow_self hobs ha5) hg hval

lemma mix_card_add_one_le_of_unused {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r : Fin c.size} (hr : r ∈ gatesOf c .mix)
    (hout : ∀ k, c.outputs k ≠ .gate r) : (outputsOf c .mix).card + 1 ≤ (gatesOf c .mix).card := by
  simpa using S_mix_card_add_unused_le c hinj {r} (Finset.singleton_subset_iff.mpr hr)
    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hout

lemma covered_card_guess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    (outputsOf I.c .guess).card = digitWidth I.rs :=
  (digitWidth_of_prod_eq_two_pow I.rs _ h.prod_eq).symm

lemma covered_card_obs_le5 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    (outputsOf I.c .obs).card ≤ 5 :=
  card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub

lemma covered_guess_surj_of_card (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hJ : (guessInIndices I.c).card = (outputsOf I.c .guess).card) :
    ∀ j : Fin (digitWidth I.rs),
      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun j => by
  have huniv : guessInIndices I.c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hJ, covered_card_guess I h, Fintype.card_fin])
  have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

lemma covered_guess_surj (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) :
    ∀ j : Fin (digitWidth I.rs),
      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) :=
  covered_guess_surj_of_card I h (card_guessInIndices I.c I.outputs_injective hGg)

lemma covered_guess_highSeed (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) (h5 : ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val)
    {a : Fin 64} {r : Fin I.c.size} (ha : I.c.outputs a = .gate r) (j : Fin (digitWidth I.rs)) :
    ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, hmo⟩ := covered_guess_surj I h hGg j
  exact ⟨m, h5 m (notMem_outputsOf_of_mem hmS), (fun h' => by rw [h', ha] at hmo; cases hmo),
    I.digit_of_output hmo⟩

lemma notObs_high_of_obs5 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h5 : (outputsOf I.c .obs).card = 5) :
    ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val := fun k hk => by
  have h5card := card_lowBits (n := 5) (by decide)
  have heq : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le h.obs_sub (by omega)
  rw [heq, mem_lowBits] at hk
  omega

lemma notBothLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h4 : 4 ≤ (outputsOf I.c .obs).card) :
    ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val := fun x y hxy hxO hyO => by
  by_contra hcon
  push Not at hcon
  have h5card := card_lowBits (n := 5) (by decide)
  have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_lowBits.mpr hcon.1
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_lowBits.mpr hcon.2
    · exact h.obs_sub hk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
    Finset.card_insert_of_notMem hyO, h5card] at hcard
  omega

lemma uniqLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h4 : 4 ≤ (outputsOf I.c .obs).card) :
    ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y := fun x y hx hy hxO hyO => by
  by_contra hxy
  rcases notBothLow_of_obs4 I h h4 x y hxy hxO hyO with h1 | h2 <;> omega

lemma guessWire_constFalse_is_gate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {u : Wire (64 + digitWidth I.rs) I.c.size} (hu : wireClass I.c u = .guess)
    (h0 : ∀ w : u64, I.tr w u = false) : ∃ r_g, u = .gate r_g := by
  have hguessD := covered_card_guess I h
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j_g, rfl⟩ | ⟨r_g, rfl⟩
  · rw [wireClass_castAdd] at hu; simp at hu
  · exfalso
    let F : Fin I.rs.prod → (outputsOf I.c .guess → Bool) := fun g k =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val)
    have hFbij : Function.Bijective F :=
      (Fintype.bijective_iff_surjective_and_card F).mpr ⟨I.guess_eval_surjective, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h.prod_eq]⟩
    have hGsurj : Function.Surjective I.guess := fun g => by
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
        if hk : k ∈ outputsOf I.c .guess then F g ⟨k, hk⟩ else false
      refine ⟨w, hFbij.1 (funext fun ⟨k, hk⟩ => ?_)⟩
      have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by rw [mem_outputsOf.mp hk]
      have htr' := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
      change I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = _
      rw [← htr']
      have hout := I.tr_output w k
      dsimp only [InvCircuit.tr, InvCircuit.env] at hout
      rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
    have hzero : ∀ g : Fin I.rs.prod, digitBits I.rs g j_g = false := fun g => by
      obtain ⟨w, rfl⟩ := hGsurj g
      simpa [I.tr_guess] using h0 w
    have hdigInj : Function.Injective (digitBits I.rs) := fun g₁ g₂ hdig =>
      hFbij.1 (funext fun k => by simp only [F, inputWires, hdig])
    have hdigBij : Function.Bijective (digitBits I.rs) :=
      (Fintype.bijective_iff_injective_and_card (digitBits I.rs)).mpr ⟨hdigInj, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact h.prod_eq.trans (congrArg (2 ^ ·) hguessD)⟩
    obtain ⟨g, hg⟩ := hdigBij.2 (fun _ => true)
    have h1 := congrFun hg j_g
    rw [hzero g] at h1
    exact Bool.noConfusion h1
  · exact ⟨r_g, rfl⟩

lemma guessWire_seed_of_no_guessGates (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) {r₀ : Fin I.c.size} {a : Fin 64}
    (ha : I.c.outputs a = .gate r₀) {uGuess : Wire (64 + digitWidth I.rs) I.c.size}
    (huGuess : wireClass I.c uGuess = .guess) :
    ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val := by
  obtain ⟨j, rfl⟩ := guessInput_of_no_guessGates hGg huGuess
  obtain ⟨m, hmS, hm⟩ := covered_guess_surj I h hGg j
  exact ⟨m, hmS, (fun h' => by rw [h', hm] at ha; cases ha),
    fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩

lemma covered_r0_out_obsInput_noGuess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} {a i : Fin 64} (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card = 0) : False := by
  obtain ⟨m, _, ham, hmw⟩ := guessWire_seed_of_no_guessGates I h hGg ha huGuess
  cases isXor
  · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) fun w => by
      simpa [boolBin_false, hmw w, Bool.and_comm] using hval w
  · exact obs_ne_xor_seedBits_even I.hobs i a m ham fun w => by
      rw [hval w, boolBin_true, hmw w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma covered_r0_out_obsInput_guessClear_high (I : EvenParityInv)
    (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    {a i : Fin 64} (ha : I.c.outputs a = .gate r₀) (ha5 : 5 ≤ a.val) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card = 0)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
    h.prod_eq (Finset.card_eq_zero.mp hGc) 2 (by omega) (by omega) uGuess huGuess
  by_cases hAllHigh : ∀ k ∈ S, 5 ≤ k.val
  · exact I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 isXor (fun w => I.tr w uGuess)
      S hScard hAllHigh hZ hval
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haNotS : a ∉ S := fun haS => (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (hSsub haS)
  have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
    by_contra hge5
    have h5 := notObs_high_of_obs5 I h (by omega)
    exact hAllHigh fun k hk => h5 k (notMem_outputsOf_of_mem (hSsub hk))
  have huniqLow := uniqLow_of_obs4 I h (by omega)
  obtain ⟨b₀, hb₀S, hb₀5⟩ : ∃ b₀ ∈ S, b₀.val < 5 := by
    by_contra hno; push Not at hno; exact hAllHigh hno
  have hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ha5
    · obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
      by_contra hlt
      exact hpne (huniqLow p b₀ (by omega) hb₀5
        (notMem_outputsOf_of_mem (hSsub hpS))
        (notMem_outputsOf_of_mem (hSsub hb₀S)))
  cases isXor
  · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
  · by_cases hi5 : i.val < 5
    · by_cases hib : i = b₀
      · subst hib
        have hai : a ≠ i := fun heq => by rw [heq] at ha5; omega
        exact xor_cleared_self_at_twoPow (obs_low_twoPow_ne I.hobs hi5 hai)
          (hZ _ (twoPow_bits_false_of_notMem haNotS)) fun w => by
            simpa [boolBin_true] using hval w
      · have hia : i ≠ a := fun heq => by rw [heq] at hi5; omega
        exact xor_lowObs_cleared_ne_seed I.hobs hi5 hia
          (hZ _ (twoPow_bits_false_of_notMem fun hiS => hib (huniqLow i b₀ hi5 hb₀5
            (notMem_outputsOf_of_mem (hSsub hiS)) (notMem_outputsOf_of_mem (hSsub hb₀S)))))
          fun w => by simpa [boolBin_true] using hval w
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
      rw [boolBin_true, hZ0, hiT, hwhi a (by simp)] at hw
      exact Bool.noConfusion hw

lemma covered_r0_out_obsInput_guessClear_low (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (ha5 : ¬ 5 ≤ a.val) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card = 0)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
    h.prod_eq (Finset.card_eq_zero.mp hGc) 2 (by omega) (by omega) uGuess huGuess
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  have haNotS : a ∉ S := fun haS => (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (hSsub haS)
  have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
    by_contra hge5
    exact ha5 (notObs_high_of_obs5 I h (by omega) a haO)
  have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have huniqLow := uniqLow_of_obs4 I h (by omega)
  have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk => by
    by_contra hlt
    exact haNotS (huniqLow a k (by omega) (by omega) haO
      (notMem_outputsOf_of_mem (hSsub hk)) ▸ hk)
  cases isXor
  · by_cases hia : i = a
    · subst hia
      exact and_lowObs_cleared_self_ne_seed I.hobs (Nat.lt_of_not_ge ha5)
        (hZ _ (twoPow_bits_false_of_notMem haNotS)) fun w => by
          simpa [boolBin_false] using hval w
    · by_cases hi5 : i.val < 5
      · exact highBit_ne_bit_and hia (fun w => I.tr w uGuess) fun w => by
          have hw := hval w; rwa [boolBin_false, I.hobs.low_lt5 w i.val hi5] at hw
      · obtain ⟨w, hwa, _, hi0⟩ := I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i
          (by omega) le_rfl (by omega)
        have hw := hval w
        rw [boolBin_false, hwa, hi0, Bool.false_and] at hw
        exact Bool.noConfusion hw
  · by_cases hia : i = a
    · have huG0 : ∀ w : u64, I.tr w uGuess = false := fun w => by
        have hw := hval w
        rw [hia, boolBin_true, I.hobs.low_lt5 _ _ (by omega : a.val < 5)] at hw
        exact (by decide : ∀ x y : Bool, x = (x ^^ y) → y = false) _ _ hw
      obtain ⟨r_g, hr_g⟩ := guessWire_constFalse_is_gate I h huGuess huG0
      have hr_g_mem : r_g ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr_g ▸ huGuess)
      have hr_g_not_out : ∀ k ∈ outputsOf I.c .guess, I.c.outputs k ≠ .gate r_g := fun k _ hk =>
        not_const_highBit k false fun w => by rw [← I.tr_gate_of_output hk w, ← hr_g, huG0 w]
      have hcov' := covered_guess_surj_of_card I h (card_guessInIndices_of_no_gate_out I.c hinj
        (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g_mem) hr_g_not_out)
      obtain ⟨b₁, hb₁S, hb₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
      obtain ⟨r₁, hr₁M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
      have hb₁5 : 5 ≤ b₁.val := by
        by_contra hlt
        exact hb₁ne (huniqLow b₁ a (by omega) (by omega)
          (notMem_outputsOf_of_mem hb₁S) haO)
      obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
      have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → EvenShape I.obs b₁ (fun w => I.tr w u) := by
        intro u hult
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact .obsBit p fun w => I.tr_obs w p
        · obtain ⟨m, hmS, hmo⟩ := hcov' j
          have hm5 : 5 ≤ m.val := by
            by_contra hlt
            have hma : m = a := huniqLow m a (by omega) (by omega)
              (notMem_outputsOf_of_mem hmS) haO
            rw [hma, ha] at hmo; cases hmo
          exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
            rw [I.tr_guess, I.digit_of_output hmo w]
        · cases hqc : wireClass I.c (.gate q) with
          | mk ho hg =>
            cases ho <;> cases hg
            · exact (gatesOf_card_zero_absurd hGc hqc).elim
            · have hqeq : q = r_g :=
                Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr hqc) r_g hr_g_mem
              exact .const false fun w => by rw [hqeq, ← hr_g, huG0 w]
            · exact (gatesOf_card_zero_absurd hGo0 hqc).elim
            · have hr01 : r₀ ≠ r₁ := fun h' => hb₁ne (hinj (hb₁.trans (h'.symm ▸ ha.symm)))
              have hpair : gatesOf I.c .mix = {r₀, r₁} :=
                (Finset.eq_of_subset_of_card_le
                  (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
                  (by rw [Finset.card_pair hr01, hGm2])).symm
              have hqeq : q = r₀ := by
                rcases Finset.mem_insert.mp (hpair ▸ mem_gatesOf.mpr hqc) with rfl | hq1
                · rfl
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
              exact .obsBit a fun w => by
                rw [hqeq, I.tr_gate_of_output ha w, I.hobs.low_lt5 _ _ (by omega : a.val < 5)]
      exact evenShape_bin_ne_highBit I.hobs hb₁5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
        (hLin G₁.rhs G₁.rhs_lt) fun w =>
          (I.tr_gate_of_output hb₁ w).symm.trans (G₁.trace_eq (I.env w))
    · by_cases hi5 : i.val < 5
      · exact xor_lowObs_cleared_ne_seed I.hobs hi5 hia
          (hZ _ (twoPow_bits_false_of_notMem fun hiS => by have := hShigh i hiS; omega))
          fun w => by simpa [boolBin_true] using hval w
      · obtain ⟨w, hwa, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i S
          (by omega) (by omega) hScard hShigh
        have hw := hval w
        rw [boolBin_true, hZ w hwhi, hwa, hiT, Bool.xor_false] at hw
        exact Bool.noConfusion hw

lemma covered_r0_out_obsInput_guessClear (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card = 0) : False := by
  by_cases ha5 : 5 ≤ a.val
  · exact covered_r0_out_obsInput_guessClear_high I h hmin ha ha5 isXor huGuess hGg hGc hval
  · exact covered_r0_out_obsInput_guessClear_low I h hmin ha ha5 isXor huGuess hGg hGc hval

lemma covered_r0_out_obsInput_constGuess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {a i : Fin 64} (haM : a ∈ outputsOf I.c .mix) (haO : a ∉ outputsOf I.c .obs) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card ≠ 0) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  have hguessD := covered_card_guess I h
  have hGc1 : (gatesOf I.c .const).card = 1 := by omega
  have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have h5 := notObs_high_of_obs5 I h hSo5
  have ha5 : 5 ≤ a.val := h5 a haO
  have hGuessHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
    h5 m (notMem_outputsOf_of_mem hm)
  obtain ⟨r_c, hr_c⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .const).card)
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hrc_val : ∀ w : u64, I.tr w (.gate r_c) = I.tr 0#64 (.gate r_c) := fun w =>
    trace_const_of_empty_support I.c _ (mem_gatesOf.mp hr_c) (I.env w) (I.env 0#64)
  cases isXor
  · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
  by_cases hrg_out : ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .gate r_g
  · obtain ⟨m, hmS, hmg⟩ := hrg_out
    have hm5 : 5 ≤ m.val := hGuessHigh m hmS
    have ham : a ≠ m := fun h' =>
      (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (h' ▸ hmS)
    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hjJ).2
        exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m' hm'S) true fun w => by
          rw [hval w, I.tr_guess, I.digit_of_output hm' w]
      · obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
        have hJcard : (guessInIndices I.c).card = digitWidth I.rs - 1 := by
          rw [card_guessInIndices_erase_gate I.c hinj
            (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g) hmS hmg, hguessD]
        have hJ_compl : ∀ j' : Fin (digitWidth I.rs), j' ∉ guessInIndices I.c → j' = j :=
          fun j' hj' => eq_of_notMem_of_card_le (by omega) hj' hjJ
        have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
        have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ q, u = .gate q → q < r_g) → (wireClass I.c u).hasObs = false →
            EvenShape I.obs m (fun w => I.tr w u) := fun u hult huO => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨q, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · by_cases hj'J : j' ∈ guessInIndices I.c
            · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hj'J).2
              exact .seed (hGuessHigh m' hm'S) (fun h' => by rw [h', hmg] at hm'; cases hm')
                fun w => by rw [I.tr_guess, I.digit_of_output hm' w]
            · exact .seedXorObs a i ha5 ham fun w => by
                have hw := hval w
                rw [boolBin_true] at hw
                rw [hJ_compl j' hj'J, hw]
                exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
          · cases hqg : (wireClass I.c (.gate q)).hasGuess
            · have hqeq : q = r_c :=
                Finset.card_le_one.mp hGc1.le q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_c hr_c
              exact .const (I.tr 0#64 (.gate r_c)) fun w => by rw [hqeq, hrc_val w]
            · have hqeq : q = r_g :=
                Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_g hr_g
              exact absurd (hqeq ▸ hult q rfl) (lt_irrefl _)
        exact evenShape_bin_ne_highBit I.hobs hm5 Gg.isXor (hLin Gg.lhs Gg.lhs_lt hlO)
          (hLin Gg.rhs Gg.rhs_lt hrO) fun w =>
            (I.tr_gate_of_output hmg w).symm.trans (Gg.trace_eq (I.env w))
    · have hqeq : q = r_g := Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr huGuess) r_g hr_g
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        rw [hval w, hqeq, I.tr_gate_of_output hmg w]
  · push Not at hrg_out
    have hcov' := covered_guess_surj_of_card I h (card_guessInIndices_of_no_gate_out I.c hinj
      (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g) hrg_out)
    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
    · obtain ⟨m, hmS, hmo⟩ := hcov' j
      exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m hmS) true fun w => by
        rw [hval w, I.tr_guess, I.digit_of_output hmo w]
    · have hqeq : q = r_g := Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr huGuess) r_g hr_g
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
          · have hkeq : k = r_c :=
              Finset.card_le_one.mp hGc1.le k (mem_gatesOf.mpr (WireClass.ext huO hkg)) r_c hr_c
            exact ⟨∅, I.tr 0#64 (.gate r_c), by simp, by simp, fun w _ => by rw [hkeq, hrc_val w]⟩
          · have hkeq : k = q :=
              Finset.card_le_one.mp hGg1.le k (mem_gatesOf.mpr (WireClass.ext huO hkg)) q hr_g
            exact absurd (hkeq ▸ hult k rfl) (lt_irrefl _)
      obtain ⟨S₁, b₁, hS₁c, hS₁h, hS₁⟩ := hchild_g Gg.lhs Gg.lhs_lt hlO
      obtain ⟨S₂, b₂, hS₂c, hS₂h, hS₂⟩ := hchild_g Gg.rhs Gg.rhs_lt hrO
      have hSc : (insert a (S₁ ∪ S₂)).card ≤ 3 := by
        have h1 := Finset.card_insert_le a (S₁ ∪ S₂)
        have h2 := Finset.card_union_le S₁ S₂
        omega
      have hSh : ∀ p ∈ insert a (S₁ ∪ S₂), 5 ≤ p.val := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha5
        rcases Finset.mem_union.mp hp with hp | hp
        exacts [hS₁h p hp, hS₂h p hp]
      have hobs_eq : ∀ w : u64, (∀ p ∈ insert a (S₁ ∪ S₂), w.getLsbD p.val = false) →
          (I.obs w).getLsbD i.val = boolBin Gg.isXor b₁ b₂ := fun w hlow => by
        have hw := hval w
        rw [boolBin_true, hlow a (Finset.mem_insert_self a _),
          InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
          hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
          hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)))] at hw
        exact (by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw
      cases hb : boolBin Gg.isXor b₁ b₂
      · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true _ i (by omega) hSh
        exact Bool.noConfusion (hi.symm.trans ((hobs_eq w hlow).trans hb))
      · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_false _ i hSc hSh
        exact Bool.noConfusion (hi.symm.trans ((hobs_eq w hlow).trans hb))

lemma covered_even_r0_out_obsInput (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · exact covered_r0_out_obsInput_noGuess I h ha isXor huGuess hval hGg
  by_cases hGc : (gatesOf I.c .const).card = 0
  · exact covered_r0_out_obsInput_guessClear I h hmin ha isXor huGuess hval hGg hGc
  · exact covered_r0_out_obsInput_constGuess I h haM haO isXor huGuess hval hGg hGc

lemma covered_even_r0_out_obsGate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ r' : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr'O : r' ∈ gatesOf I.c .obs) {a : Fin 64} (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (I.tr w uGuess)) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  have hGo_pos : 1 ≤ (gatesOf I.c .obs).card := Finset.card_pos.mpr ⟨r', hr'O⟩
  have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2 := by omega
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  have hobs1_of_unique : (gatesOf I.c .obs).card = 1 → (gatesOf I.c .const).card = 0 →
      Obs1 I.obs (fun w => I.tr w (.gate r')) := fun hGo1 hGc0 =>
    obs1_of_guessFree_prev_le1 I (by rw [mem_gatesOf.mp hr'O]) fun s hs => by
      obtain rfl := Wire.gate.inj hs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk hlt
      rcases Finset.mem_union.mp hk with hkC | hkO
      · exact (gatesOf_card_zero_absurd hGc0 (mem_gatesOf.mp hkC)).elim
      · exact lt_irrefl _ ((Finset.card_le_one.mp hGo1.le k hkO r' hr'O) ▸ hlt)
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · obtain ⟨m, hmS, ham, hmw⟩ := guessWire_seed_of_no_guessGates I h hGg ha huGuess
    cases isXor
    · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) fun w => by
        simpa [boolBin_false, hmw w, Bool.and_comm] using hval w
    have hxor_eq : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
      have hw := hval w; rw [boolBin_true, hmw w] at hw
      rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    by_cases hboth5 : 5 ≤ a.val ∧ 5 ≤ m.val
    · exact obsGate_le2_ne_xor_highSeedBits I hr'O hSmall hboth5.1 hboth5.2 ham hxor_eq
    have hSo_lt5 : (outputsOf I.c .obs).card < 5 := by
      by_contra hge5
      have h5 := notObs_high_of_obs5 I h (by omega)
      exact hboth5 ⟨h5 a haO, h5 m (notMem_outputsOf_of_mem hmS)⟩
    have hr'1 := hobs1_of_unique (by omega) (by omega)
    have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hmS
    have hkill_lo_hi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
        (∀ w : u64, I.tr w (.gate r') = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False :=
      fun lo hi hlo hhi heq =>
        obs1_bin_ne_highBit I.hobs hhi true hr'1 (.bit lo fun _ => rfl) fun w => by
          rw [boolBin_true, heq w, I.hobs.low_lt5 _ _ hlo]
          exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    rcases notBothLow_of_obs4 I h (by omega) a m ham haO hmO with ha5 | hm5
    · exact hkill_lo_hi m a (by omega) ha5 fun w => by rw [hxor_eq w, Bool.xor_comm]
    · exact hkill_lo_hi a m (by omega) hm5 hxor_eq
  · have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
    have hGc0 : (gatesOf I.c .const).card = 0 := by omega
    have h5 := notObs_high_of_obs5 I h (by omega)
    have ha5 : 5 ≤ a.val := h5 a haO
    obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
      h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl uGuess huGuess
    have haNotS : a ∉ S := fun haS => (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (hSsub haS)
    have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk =>
      h5 k (notMem_outputsOf_of_mem (hSsub hk))
    exact evenShape_bin_ne_highBit I.hobs ha5 isXor (.obs1 (hobs1_of_unique hGo1 hGc0))
      (.zeroOnFalse S hScard haNotS hShigh hZ) hval

lemma covered_3mix_r1_and_gateObs (I : EvenParityInv)
    {r₀ : Fin I.c.size} {a i i₀ m₀ : Fin 64} {isXor₀ : Bool}
    {j₀ : Fin (digitWidth I.rs)}
    (hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀))
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin false (I.tr w (.gate r₀)) (I.tr w (.input (Fin.castAdd (digitWidth I.rs) i))))
    (hm₀a : m₀ ≠ a) (hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val)
    (hnotBothLow : ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val)
    (haO : a ∉ outputsOf I.c .obs) (hm₀O : m₀ ∉ outputsOf I.c .obs) : False := by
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
            rwa [boolBin_false, I.tr_obs, I.hobs.low_lt5 w i.val hi5, Bool.and_comm] at hw
      · obtain ⟨w, hwa, _, hi0⟩ :=
          I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
        have hw := hval w
        rw [boolBin_false, I.tr_obs, hwa, hi0, Bool.and_false] at hw
        exact Bool.noConfusion hw

lemma covered_3mix_r1_xor_gateObs (I : EvenParityInv)
    {r₀ : Fin I.c.size} {a i i₀ m₀ : Fin 64} {isXor₀ : Bool}
    {j₀ : Fin (digitWidth I.rs)}
    (hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀))
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin true (I.tr w (.gate r₀)) (I.tr w (.input (Fin.castAdd (digitWidth I.rs) i))))
    (hm₀a : m₀ ≠ a) (hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val)
    (hnotBothLow : ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val)
    (haO : a ∉ outputsOf I.c .obs) (hm₀O : m₀ ∉ outputsOf I.c .obs) : False := by
    cases isXor₀
    · by_cases ha5 : 5 ≤ a.val
      · by_cases hm₀5 : 5 ≤ m₀.val
        · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
            Bool.and_false, Bool.false_xor] at hw
          exact Bool.noConfusion hw
        · exact obs_xor_and_ne_highBit_even I.hobs false i i₀ a ha5 (fun w => w.getLsbD m₀.val) fun w => by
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
            have hne_m0i : m₀ ≠ i := fun h' => by subst h'; omega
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
            rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
        · exact affine3_ne_highBit I.hobs i₀ i m₀ a false ha5 fun w => by
            have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
            rw [hw, Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : m₀.val < 5)]
            exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ z) = (x ^^ z ^^ y)) _ _ _
      · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
        exact affine3_ne_highBit I.hobs i₀ i a m₀ false hm₀5 fun w => by
          have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
          rw [Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : a.val < 5), hw]
          exact (by decide : ∀ x y z : Bool, y = (x ^^ z ^^ ((x ^^ y) ^^ z))) _ _ _

structure Covered3MixSnap (I : EvenParityInv) where
  h : EvenCovered I.toInvCircuit
  r₀ : Fin I.c.size
  r₁ : Fin I.c.size
  hsize3 : I.c.size = 3
  hr₀0 : r₀.val = 0
  hr₁1 : r₁.val = 1
  hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀
  hGm3 : (gatesOf I.c .mix).card = 3
  hGguess : (gatesOf I.c .guess).card = 0
  isXor₀ : Bool
  i₀ : Fin 64
  j₀ : Fin (digitWidth I.rs)
  htr₀ : ∀ x : Fin (64 + digitWidth I.rs) → Bool,
    I.c.program.trace gf2Interp x (.gate r₀) =
      boolBin isXor₀ (x (Fin.castAdd _ i₀)) (x (Fin.natAdd 64 j₀))
  G₁ : BinGate I.c.program r₁
  hshape₁ : Gate1MixedShape r₀ G₁.lhs G₁.rhs

lemma covered_3mix_r1_xor_gateGuess {I : EvenParityInv} (S : Covered3MixSnap I)
    {a : Fin 64} (ha : I.c.outputs a = .gate S.r₁)
    {j : Fin (digitWidth I.rs)}
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin true (I.tr w (.gate S.r₀)) (I.tr w (.input (Fin.natAdd 64 j)))) :
    False := by
    rcases S with ⟨h, r₀, r₁, hsize3, hr₀0, hr₁1, hr₀_notOut, hGm3, hGguess,
      isXor₀, i₀, j₀, htr₀, _G₁, _hshape₁⟩
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    have hcov := covered_guess_surj I h hGguess
    obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov j₀
    have hm₀a : m₀ ≠ a := fun h' => by rw [h', ha] at hm₀o; cases hm₀o
    have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
    have huniv : gatesOf I.c .mix = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
    have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
    have h1 := mix_card_add_one_le_of_unused I.c I.outputs_injective
      (by rw [huniv]; exact Finset.mem_univ r₀) hr₀_notOut
    have hmixLe2 : (outputsOf I.c .mix).card ≤ 2 := by omega
    have hcount := h.obs_add_mix
    have hobsLe5 := covered_card_obs_le5 I h
    have hnotBothLow := notBothLow_of_obs4 I h (by omega)
    have haO : a ∉ outputsOf I.c .obs :=
      notMem_outputsOf_of_mem (mem_outputsOf_of_gate ha hr₁mix)
    have hm₀O : m₀ ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hm₀S
    have hinj := I.outputs_injective
    obtain ⟨m', hm'S, hm'o⟩ := hcov j
    have hm'a : m' ≠ a := fun h' => by rw [h', ha] at hm'o; cases hm'o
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
          simpa [hg0, I.tr_guess, boolBin_true, hm₀, hm', Bool.xor_assoc, Bool.xor_self,
            Bool.xor_false] using hw
        by_cases ha5 : 5 ≤ a.val
        · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
            rw [hwa_obs w, Bool.xor_false]
        · by_cases hi₀a : i₀ = a
          · subst i₀
            have hSo4 : (outputsOf I.c .obs).card = 4 := by
              by_contra hne4; exact ha5 (notObs_high_of_obs5 I h (by omega) a haO)
            obtain ⟨b₁, hb₁S, hb₁a⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
            obtain ⟨r₂, hr₂M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
            have hb₁O : b₁ ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hb₁S
            have hb₁5 : 5 ≤ b₁.val := (hnotBothLow a b₁ hb₁a.symm haO hb₁O).resolve_left ha5
            have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
            have hm₀b₁ : m₀ ≠ b₁ := fun h' => by rw [h', hb₁] at hm₀o; cases hm₀o
            obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp hr₂M])
            have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, u = .gate k → k < r₂) → EvenShape I.obs b₁ (fun w => I.tr w u) := by
              intro u hult
              rcases wire_cases u with ⟨p, rfl⟩ | ⟨j₂, rfl⟩ | ⟨q, rfl⟩
              · exact .obsBit p fun w => I.tr_obs w p
              · obtain ⟨m, hmS, hmo⟩ := hcov j₂
                have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hmS
                have hm5 : 5 ≤ m.val :=
                  (hnotBothLow a m (fun h' => by rw [h'.symm, ha] at hmo; cases hmo) haO hmO).resolve_left ha5
                exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
                  rw [I.tr_guess, I.digit_of_output hmo w]
              · have hr₂2 : r₂.val = 2 := by
                  have hne0 : r₂ ≠ r₀ := fun h' => hr₀_notOut b₁ (h' ▸ hb₁)
                  have hne1 : r₂ ≠ r₁ := fun h' => hb₁a (hinj (hb₁.trans (h' ▸ ha.symm)))
                  have : r₂.val < 3 := by omega
                  omega
                have hqlt : q.val < r₂.val := hult q rfl
                rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1'
                · have hq0 : q = r₀ := Fin.ext (by omega)
                  exact .seedXorObs m₀ a hm₀5 hm₀b₁ fun w => by
                    rw [hq0, hg0, boolBin_true, hm₀, Bool.xor_comm]
                · have hq1 : q = r₁ := Fin.ext (by omega)
                  exact .obsBit a fun w => by rw [hq1, I.tr_gate_of_output ha w, hwa_obs w]
            exact evenShape_bin_ne_highBit I.hobs hb₁5 G₂.isXor (hLin G₂.lhs G₂.lhs_lt)
              (hLin G₂.rhs G₂.rhs_lt) fun w =>
                (I.tr_gate_of_output hb₁ w).symm.trans (G₂.trace_eq (I.env w))
          · by_cases hi₀5 : i₀.val < 5
            · have hw := hwa_obs (BitVec.twoPow 64 a.val)
              simp only [I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD, decide_true,
                decide_eq_false hi₀a] at hw
              exact Bool.noConfusion hw
            · obtain ⟨w, hwa, _, hi₀T⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i₀ ∅
                (by omega) (by omega) (by simp) (by simp)
              have hw := hwa_obs w; rw [hwa, hi₀T] at hw; exact Bool.noConfusion hw
      · have hm'O : m' ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hm'S
        have hrew : ∀ w, (I.obs w).getLsbD i₀.val =
            (w.getLsbD a.val ^^ w.getLsbD m₀.val ^^ w.getLsbD m'.val) := fun w => by
          have hw := hval w; simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm'] at hw
          rw [hw]; exact (by decide : ∀ x y z : Bool, x = ((x ^^ y ^^ z) ^^ y ^^ z)) _ _ _
        by_cases h3high : 5 ≤ a.val ∧ 5 ≤ m₀.val ∧ 5 ≤ m'.val
        · exact zeroPinned_obsBit_ne_highBit I.hobs h3high.1 (Finset.card_le_two.trans (by decide))
            (highPair_ge h3high.2.1 h3high.2.2) i₀ fun w hw => by
              rw [hrew w, hw m₀ (by simp), hw m' (by simp),
                Bool.xor_false, Bool.xor_false]
        · have hkill_1lo_2hi : ∀ (lo hi₁ hi₂ : Fin 64), lo.val < 5 → 5 ≤ hi₁.val →
              5 ≤ hi₂.val → hi₁ ≠ hi₂ →
              (∀ w, (I.obs w).getLsbD i₀.val =
                (w.getLsbD lo.val ^^ w.getLsbD hi₁.val ^^ w.getLsbD hi₂.val)) → False :=
            fun lo hi₁ hi₂ hlo h1' h2' h12 heq =>
              I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ lo hi₁ hi₂ h1' h2' h12 fun w => by
                rw [heq w, I.hobs.low_lt5 _ _ hlo]
                exact (by decide : ∀ x y z : Bool, ((x ^^ y ^^ z) ^^ x) = (y ^^ z)) _ _ _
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

lemma covered_even_3mix_r1_out {I : EvenParityInv} (S : Covered3MixSnap I)
    {a : Fin 64} (ha : I.c.outputs a = .gate S.r₁) : False := by
  let S₀ := S
  rcases S with ⟨h, r₀, r₁, hsize3, hr₀0, hr₁1, hr₀_notOut, hGm3, hGguess,
    isXor₀, i₀, j₀, htr₀, G₁, hshape₁⟩
  have huniv : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
  have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
  have h1 := mix_card_add_one_le_of_unused I.c I.outputs_injective
    (by rw [huniv]; exact Finset.mem_univ r₀) hr₀_notOut
  have hcount := h.obs_add_mix
  have hobsLe5 := covered_card_obs_le5 I h
  have hcov := covered_guess_surj I h hGguess
  obtain ⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩ := G₁
  have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
    rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
  have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output ha w).symm.trans (htr₁ (I.env w))
  obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov j₀
  have hm₀a : m₀ ≠ a := fun h' => by rw [h', ha] at hm₀o; cases hm₀o
  have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
  have hnotBothLow := notBothLow_of_obs4 I h (by omega)
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem (mem_outputsOf_of_gate ha hr₁mix)
  have hm₀O : m₀ ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hm₀S
  cases isXor₁ with
  | false =>
    cases hshape₁ with
    | gateGate =>
      cases isXor₀
      · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val) fun w => by
          simpa [boolBin_false, Bool.and_self, hg0, hm₀, Bool.and_comm] using hval w
      · exact obs_ne_xor_seedBits_even I.hobs i₀ a m₀ hm₀a.symm fun w => by
          have hw := hval w
          rw [boolBin_false, Bool.and_self, hg0, boolBin_true, hm₀] at hw
          rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    | gateObs i =>
      exact covered_3mix_r1_and_gateObs I hg0 hval hm₀a hm₀ hnotBothLow haO hm₀O
    | gateGuess j =>
      obtain ⟨m, _, hmo⟩ := hcov j
      have hma : m ≠ a := fun h' => by rw [h', ha] at hmo; cases hmo
      exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
        simpa [boolBin_false, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
    | obsGuess i j =>
      obtain ⟨m, _, hmo⟩ := hcov j
      have hma : m ≠ a := fun h' => by rw [h', ha] at hmo; cases hmo
      exact highBit_ne_bit_and hma (fun w => (I.obs w).getLsbD i.val) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
  | true =>
    cases hshape₁ with
    | gateGate =>
      exact not_const_highBit a false fun w => by
        simpa [boolBin_true, Bool.xor_self] using hval w
    | gateObs i =>
      exact covered_3mix_r1_xor_gateObs I hg0 hval hm₀a hm₀ hnotBothLow haO hm₀O
    | gateGuess j =>
      exact covered_3mix_r1_xor_gateGuess S₀ ha hval
    | obsGuess i j =>
      obtain ⟨m', _, hm'o⟩ := hcov j
      have hm'a : m' ≠ a := fun h' => by rw [h', ha] at hm'o; cases hm'o
      exact obs_ne_xor_seedBits_even I.hobs i a m' hm'a.symm fun w => by
        have hw := hval w
        rw [boolBin_true, I.tr_obs, I.tr_guess, I.digit_of_output hm'o] at hw
        rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma highBit_not_zeroPinned (a : Fin 64) (S : Finset (Fin 64)) (haS : a ∉ S)
    (hZ : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD a.val = false) : False := by
  have h1 := hZ (BitVec.twoPow 64 a.val) (twoPow_bits_false_of_notMem haS)
  rw [twoPow_getLsbD, decide_eq_true rfl] at h1
  exact Bool.noConfusion h1

inductive R1ZeroForm (obs : u64 → u64) (a m₀ : Fin 64) (isXor₀ : Bool) (i₀ : Fin 64)
    (g0 f : u64 → Bool) : Prop
  | zero (S₁ : Finset (Fin 64)) : S₁.card ≤ 2 → (insert m₀ S₁).card ≤ 2 → a ∉ S₁ →
      (∀ x ∈ S₁, 5 ≤ x.val) → (∀ w : u64, (∀ x ∈ S₁, w.getLsbD x.val = false) → f w = false) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | obsBit (S₁ : Finset (Fin 64)) (k : Fin 64) : S₁.card ≤ 2 → (insert m₀ S₁).card ≤ 2 →
      a ∉ S₁ → (∀ x ∈ S₁, 5 ≤ x.val) →
      (∀ w : u64, (∀ x ∈ S₁, w.getLsbD x.val = false) → f w = (obs w).getLsbD k.val) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | andObs (i : Fin 64) : isXor₀ = true → (∀ w : u64, w.getLsbD m₀.val = false →
      f w = ((obs w).getLsbD i₀.val && (obs w).getLsbD i.val)) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | xorObs (i : Fin 64) : isXor₀ = true → (∀ w : u64, f w = (g0 w ^^ (obs w).getLsbD i.val)) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f

inductive R1Partner (obs : u64 → u64) (a : Fin 64) (g0 u : u64 → Bool) : Prop
  | obsBit (p : Fin 64) : (∀ w, u w = (obs w).getLsbD p.val) → R1Partner obs a g0 u
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ a → (∀ w : u64, u w = w.getLsbD m.val) →
      R1Partner obs a g0 u
  | gate0 : (∀ w, u w = g0 w) → R1Partner obs a g0 u

lemma R1ZeroForm.kill {obs : u64 → u64} (hobs : EvenParityObsProps obs) {a m₀ i₀ : Fin 64}
    {isXor₀ : Bool} {g0 f u : u64 → Bool} (ha5 : 5 ≤ a.val) (hm₀5 : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a)
    (hg0 : ∀ w, g0 w = boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hf : R1ZeroForm obs a m₀ isXor₀ i₀ g0 f) (hu : R1Partner obs a g0 u) (isX : Bool)
    (heq : ∀ w, w.getLsbD a.val = boolBin isX (u w) (f w)) : False := by
  have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
      g0 w = if isXor₀ then (obs w).getLsbD i₀.val else false := fun w hm0 => by
    rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
  have haS₀ : a ∉ ({m₀} : Finset (Fin 64)) := by simpa using hm₀a.symm
  cases isX
  · rcases hu with ⟨p, hu⟩ | ⟨m, -, hma, hu⟩ | hu
    · exact hobs.obs_and_ne_highBit p a ha5 f fun w => by
        simpa [boolBin_false, hu w] using (heq w).symm
    · exact highBit_ne_bit_and hma f fun w => by simpa [boolBin_false, hu w] using heq w
    · cases isXor₀
      · exact highBit_ne_bit_and hm₀a (fun w => (obs w).getLsbD i₀.val && f w) fun w => by
          have hw := heq w; rw [boolBin_false, hu w, hg0, boolBin_false] at hw
          rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
      · obtain ⟨w, hhigh, hi₀1⟩ := hobs.highBits_one_obs_true {a, m₀} i₀
          (Finset.card_le_two.trans (by norm_num)) (highPair_ge ha5 hm₀5)
        have hw := heq w
        rw [boolBin_false, hu w, hg0, boolBin_true, hi₀1, hhigh a (by simp),
          hhigh m₀ (by simp), Bool.xor_self, Bool.false_and] at hw
        exact Bool.noConfusion hw
  have heq' : ∀ w, w.getLsbD a.val = (f w ^^ u w) := fun w => by
    simpa [boolBin_true, Bool.xor_comm] using heq w
  cases hu <;> cases hf
  case obsBit.zero p hu S₁ hSc _ _ hSh hr1Z =>
    exact zeroPinned_obsBit_ne_highBit hobs ha5 (hSc.trans (by decide)) hSh p fun w hw => by
      rw [heq' w, hr1Z w hw, hu w, Bool.false_xor]
  case obsBit.obsBit p hu S₁ k hSc _ haS₁ hSh hr1B =>
    exact (Obs1.xor2 k p fun _ => rfl).zeroPinned_ne_highBit hobs ha5 hSc haS₁ hSh
      fun w hw => by rw [heq' w, hr1B w hw, hu w]
  case obsBit.andObs p hu i hX hr1A =>
    subst hX
    by_cases hpi₀ : p = i₀
    · subst hpi₀
      by_cases hpi : p = i
      · subst hpi
        exact highBit_not_zeroPinned a {m₀} haS₀ fun w hw => by
          rw [heq' w, hr1A w (hw m₀ (Finset.mem_singleton_self m₀)), hu w,
            Bool.and_self, Bool.xor_self]
      · obtain ⟨w, hlow, hp1, hi0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} p i
          Finset.card_le_two (highPair_ge ha5 hm₀5) hpi
        have hw := heq' w
        rw [hr1A w (hlow m₀ (by simp)), hlow a (by simp), hu w, hp1, hi0] at hw
        exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hp1, hi₀0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} p i₀
        Finset.card_le_two (highPair_ge ha5 hm₀5) hpi₀
      have hw := heq' w
      rw [hr1A w (hlow m₀ (by simp)), hlow a (by simp), hu w, hp1, hi₀0] at hw
      exact Bool.noConfusion hw
  case obsBit.xorObs p hu i hX hr1X =>
    subst hX
    exact (Obs1.xor2 i p fun _ => rfl).xor_bit_ne_xor_highSeedBits hobs ha5 hm₀5
      hm₀a.symm i₀ fun w => by
        have hw := heq' w; rw [hr1X w, hg0 w, boolBin_true, hu w] at hw
        rw [hw]
        exact (by decide : ∀ x y z t : Bool, (x ^^ (z ^^ t)) = ((((x ^^ y) ^^ z) ^^ t) ^^ y))
          _ _ _ _
  case seed.zero m _ hma hm S₁ _ _ haS₁ _ hr1Z =>
    exact highBit_not_zeroPinned a (insert m S₁) (by simp [hma.symm, haS₁]) fun w hw => by
      rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hm w, hw m (by simp), Bool.xor_false]
  case seed.obsBit m hm5 _ hm S₁ k hSc _ _ hSh hr1B =>
    exact zeroPinned_obsBit_ne_highBit hobs ha5
      ((Finset.card_insert_le m S₁).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨hm5, hSh⟩) k fun w hw => by
        rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hm w, hw m (by simp),
          Bool.xor_false]
  case seed.andObs m hm5 hma hm i _ hr1A =>
    exact (Obs1.and2 i₀ i fun _ => rfl).zeroPinned_ne_highBit hobs ha5
      Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
        rw [heq' w, hr1A w (hw m₀ (by simp)), hm w, hw m (by simp), Bool.xor_false]
  case seed.xorObs m hm5 hma hm i hX hr1X =>
    subst hX
    exact (Obs1.xor2 i₀ i fun _ => rfl).zeroPinned_ne_highBit hobs ha5
      Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
        rw [heq' w, hr1X w, hzero_r0 w (hw m₀ (by simp)), hm w, hw m (by simp)]
        simp only [↓reduceIte, Bool.xor_false]
  case gate0.zero hu S₁ _ hS0c haS₁ hSh hr1Z =>
    cases isXor₀
    · exact highBit_not_zeroPinned a (insert m₀ S₁) (by simp [hm₀a.symm, haS₁]) fun w hw => by
        rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hu w, hzero_r0 w (hw m₀ (by simp))]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · exact zeroPinned_obsBit_ne_highBit hobs ha5 (hS0c.trans (by decide))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) i₀ fun w hw => by
          rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [↓reduceIte, Bool.false_xor]
  case gate0.obsBit hu S₁ k _ hS0c haS₁ hSh hr1B =>
    cases isXor₀
    · exact zeroPinned_obsBit_ne_highBit hobs ha5 (hS0c.trans (by decide))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) k fun w hw => by
          rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · exact (Obs1.xor2 k i₀ fun _ => rfl).zeroPinned_ne_highBit hobs ha5 hS0c
        (by simp [hm₀a.symm, haS₁])
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) fun w hw => by
          rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [↓reduceIte]
  case gate0.andObs hu i hX hr1A =>
    subst hX
    by_cases hi : i₀ = i
    · subst hi
      exact highBit_not_zeroPinned a {m₀} haS₀ fun w hw => by
        rw [heq' w, hr1A w (hw m₀ (Finset.mem_singleton_self m₀)), hu w,
          hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))]
        simp only [↓reduceIte, Bool.and_self, Bool.xor_self]
    · obtain ⟨w, hlow, hi₀1, hi0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} i₀ i
        Finset.card_le_two (highPair_ge ha5 hm₀5) hi
      have hw := heq' w
      rw [hr1A w (hlow m₀ (by simp)), hu w, hzero_r0 w (hlow m₀ (by simp)),
        hlow a (by simp)] at hw
      simp only [↓reduceIte] at hw
      rw [hi₀1, hi0] at hw
      exact Bool.noConfusion hw
  case gate0.xorObs hu i _ hr1X =>
    exact affine1_ne_highBit hobs i a false ha5 fun w => by
      rw [heq' w, hr1X w, hu w, Bool.xor_false]
      exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _

lemma covered_even_3mix_r1_internal {I : EvenParityInv} (S : Covered3MixSnap I)
    (hr₁_notOut : ∀ k, I.c.outputs k ≠ .gate S.r₁) : False := by
  rcases S with ⟨h, r₀, r₁, hsize3, hr₀0, hr₁1, hr₀_notOut, hGm3, hGguess,
    isXor₀, i₀, j₀, htr₀, G₁, hshape₁⟩
  have huniv : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
  have hcount := h.obs_add_mix
  have hobsLe5 := covered_card_obs_le5 I h
  have hne01 : r₀ ≠ r₁ := fun h' => by have := congrArg Fin.val h'; omega
  have h2 := S_mix_card_add_unused_le I.c I.outputs_injective {r₀, r₁}
    (by rw [huniv]; exact Finset.subset_univ _)
    (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hr₀_notOut
      · rw [Finset.mem_singleton.mp hr]; exact hr₁_notOut)
  rw [Finset.card_pair hne01] at h2
  have h5 := notObs_high_of_obs5 I h (by omega)
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
  obtain ⟨r_a, _, hra⟩ := S_mix_output_is_gate I.c a haS
  have hr₂ : r_a = r₂ := Fin.ext (by
    have hne0 : r_a ≠ r₀ := fun h' => hr₀_notOut a (h' ▸ hra)
    have hne1 : r_a ≠ r₁ := fun h' => hr₁_notOut a (h' ▸ hra)
    have : r_a.val < 3 := by omega
    show r_a.val = 2; omega)
  subst hr₂
  have ha5 : 5 ≤ a.val := h5 a (notMem_outputsOf_of_mem haS)
  have hU := covered_guess_highSeed I h hGguess h5 hra
  obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
  obtain ⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩ := G₁
  have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (w.getLsbD m₀.val) := fun w => by
    rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    exact congrArg _ (hm₀ w)
  have hg1 : ∀ w : u64, I.tr w (.gate r₁) = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) :=
    fun w => htr₁ (I.env w)
  have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
      I.tr w (.gate r₀) = if isXor₀ then (I.obs w).getLsbD i₀.val else false := fun w hm0 => by
    rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
  have hS₀c : ({m₀} : Finset (Fin 64)).card ≤ 2 := by simp
  have haS₀ : a ∉ ({m₀} : Finset (Fin 64)) := by simpa using hm₀a.symm
  have hS₀h : ∀ x ∈ ({m₀} : Finset (Fin 64)), 5 ≤ x.val := by simpa using hm₀5
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (huniv ▸ Finset.mem_univ r₂)])
  have hval2 : ∀ w : u64, w.getLsbD a.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hra w).symm.trans (G₂.trace_eq (I.env w))
  have hLin_r0 : EvenShape I.obs a (fun w => I.tr w (.gate r₀)) := by
    cases isXor₀
    · exact .zeroOnFalse {m₀} hS₀c haS₀ hS₀h fun w hw => by
        rw [hg0, hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false]
    · exact .seedXorObs m₀ i₀ hm₀5 hm₀a fun w => by rw [hg0, boolBin_true, Bool.xor_comm]
  have hL1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (u = .gate r₀ ∨ (∃ p, u = .input (Fin.castAdd _ p)) ∨ ∃ j, u = .input (Fin.natAdd 64 j)) →
      EvenShape I.obs a (fun w => I.tr w u) := fun u hu => by
    rcases hu with rfl | ⟨p, rfl⟩ | ⟨j, rfl⟩
    · exact hLin_r0
    · exact .obsBit p fun w => I.tr_obs w p
    · obtain ⟨m, hm5, hma, hm⟩ := hU j
      exact .seed hm5 hma fun w => by rw [I.tr_guess, hm w]
  have hq_r0 : ∀ q : Fin I.c.size, q < r₂ →
      (Wire.gate q : Wire (64 + digitWidth I.rs) I.c.size) ≠ .gate r₁ → q = r₀ :=
    fun q hlt hne1 => Fin.ext (by
      have : q.val < 2 := hlt
      have : q.val ≠ 1 := fun h' => hne1 (congrArg Wire.gate (Fin.ext (by omega)))
      omega)
  have hLin_nonR1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ → EvenShape I.obs a (fun w => I.tr w u) := by
    intro u hult hne1
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact hL1 _ (.inr (.inl ⟨p, rfl⟩))
    · exact hL1 _ (.inr (.inr ⟨j, rfl⟩))
    · exact hL1 _ (.inl (congrArg Wire.gate (hq_r0 q (hult q rfl) hne1)))
  have hkill_eq_r1 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₁)) → False := fun heq => by
    have hsub1 : (u₁ = .gate r₀ ∨ (∃ p, u₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, u₁ = .input (Fin.natAdd 64 j)) ∧
        (v₁ = .gate r₀ ∨ (∃ p, v₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, v₁ = .input (Fin.natAdd 64 j)) := by
      cases hshape₁ with
      | gateGate => exact ⟨Or.inl rfl, Or.inl rfl⟩
      | gateObs i => exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨i, rfl⟩)⟩
      | gateGuess j => exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨j, rfl⟩)⟩
      | obsGuess i j => exact ⟨Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)⟩
    exact evenShape_bin_ne_highBit I.hobs ha5 isXor₁ (hL1 u₁ hsub1.1) (hL1 v₁ hsub1.2) fun w =>
      (heq w).trans (hg1 w)
  have hr1_forms : R1ZeroForm I.obs a m₀ isXor₀ i₀ (fun w => I.tr w (.gate r₀))
      (fun w => I.tr w (.gate r₁)) := by
    cases hshape₁ with
    | gateGate =>
      cases isXor₁
      · cases isXor₀
        · exact .zero {m₀} hS₀c (by simp) haS₀ hS₀h fun w hw => by
            rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (by simp))]; rfl
        · exact .obsBit {m₀} i₀ hS₀c (by simp) haS₀ hS₀h fun w hw => by
            rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (by simp))]; rfl
      · exact .zero ∅ (by simp) (by simp) (by simp) (by simp) fun w _ => by
          rw [hg1, boolBin_true, Bool.xor_self]
    | gateObs i =>
      cases isXor₁ <;> cases isXor₀
      · exact .zero {m₀} hS₀c (by simp) haS₀ hS₀h fun w hw => by
          rw [hg1, boolBin_false, hzero_r0 w (hw m₀ (by simp))]; rfl
      · exact .andObs i rfl fun w hm0 => by
          rw [hg1, boolBin_false, hzero_r0 w hm0, I.tr_obs]; rfl
      · exact .obsBit {m₀} i hS₀c (by simp) haS₀ hS₀h fun w hw => by
          rw [hg1, boolBin_true, hzero_r0 w (hw m₀ (by simp)), I.tr_obs]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      · exact .xorObs i rfl fun w => by rw [hg1, boolBin_true, I.tr_obs]
    | gateGuess j' =>
      obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
      cases isXor₁
      · exact .zero {m'} (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (by simp), Bool.and_false]
      · cases isXor₀
        · exact .zero {m₀, m'} Finset.card_le_two
            (by simpa using (Finset.card_le_two (a := m₀) (b := m')))
            (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
              rw [hg1, boolBin_true, I.tr_guess, hm', hzero_r0 w (hw m₀ (by simp)), hw m' (by simp)]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        · exact .obsBit {m₀, m'} i₀ Finset.card_le_two
            (by simpa using (Finset.card_le_two (a := m₀) (b := m')))
            (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
              rw [hg1, boolBin_true, I.tr_guess, hm', hzero_r0 w (hw m₀ (by simp)), hw m' (by simp)]
              simp only [↓reduceIte, Bool.xor_false]
    | obsGuess i j' =>
      obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
      cases isXor₁
      · exact .zero {m'} (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (by simp), Bool.and_false]
      · exact .obsBit {m'} i (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm', hw m' (by simp), Bool.xor_false]

  have hpartner : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
      u ≠ .gate r₁ → R1Partner I.obs a (fun w => I.tr w (.gate r₀)) (fun w => I.tr w u) := by
    intro u hult hne1
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact .obsBit p fun w => I.tr_obs w p
    · obtain ⟨m, hm5, hma, hm⟩ := hU j
      exact .seed m hm5 hma fun w => by rw [I.tr_guess, hm w]
    · obtain rfl := hq_r0 q (hult q rfl) hne1
      exact .gate0 fun _ => rfl
  by_cases hL1 : G₂.lhs = .gate r₁
  · by_cases hR1 : G₂.rhs = .gate r₁
    · cases his2 : G₂.isXor
      · exact hkill_eq_r1 fun w => by
          simpa [his2, hL1, hR1, boolBin_false, Bool.and_self] using hval2 w
      · exact not_const_highBit a false fun w => by
          simpa [his2, hL1, hR1, boolBin_true, Bool.xor_self] using hval2 w
    · exact hr1_forms.kill I.hobs ha5 hm₀5 hm₀a hg0 (hpartner G₂.rhs G₂.rhs_lt hR1) G₂.isXor
        fun w => by rw [hval2 w, hL1, boolBin_comm]
  · by_cases hR1 : G₂.rhs = .gate r₁
    · exact hr1_forms.kill I.hobs ha5 hm₀5 hm₀a hg0 (hpartner G₂.lhs G₂.lhs_lt hL1) G₂.isXor
        fun w => by rw [hval2 w, hR1]
    · exact evenShape_bin_ne_highBit I.hobs ha5 G₂.isXor
        (hLin_nonR1 G₂.lhs G₂.lhs_lt hL1) (hLin_nonR1 G₂.rhs G₂.rhs_lt hR1) hval2

lemma covered_even_r0_internal_3mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm3 : (gatesOf I.c .mix).card = 3) : False := by
  have hsize := I.hsize
  have hsum := gate_classes_card I.c
  have hsize3 : I.c.size = 3 := by omega
  have huniv : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hr₀0 : r₀.val = 0 := by
    have hle : r₀.val ≤ 0 := hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
    omega
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
  obtain ⟨G₁, hshape₁⟩ := gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
  let S : Covered3MixSnap I :=
    { h, r₀, r₁, hsize3, hr₀0, hr₁1 := rfl, hr₀_notOut, hGm3, hGguess,
      isXor₀, i₀, j₀, htr₀, G₁, hshape₁ }
  by_cases hr₁out : ∃ a, I.c.outputs a = .gate r₁
  · obtain ⟨a, ha⟩ := hr₁out
    exact covered_even_3mix_r1_out S ha
  · push Not at hr₁out
    exact covered_even_3mix_r1_internal S hr₁out

lemma covered_even_r0_internal_2mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm2 : (gatesOf I.c .mix).card = 2) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hobsLe5 := covered_card_obs_le5 I h
  have h1 := mix_card_add_one_le_of_unused I.c hinj hmin.1 hr₀_notOut
  have h5 := notObs_high_of_obs5 I h (by omega)
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
  obtain ⟨r₁, hr₁M, ha⟩ := S_mix_output_is_gate I.c a haS
  have ha5 : 5 ≤ a.val := h5 a (notMem_outputsOf_of_mem haS)
  have hne01 : r₀ ≠ r₁ := fun h' => hr₀_notOut a (h' ▸ ha)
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
  have hmix_lt : ∀ q : Fin I.c.size, wireClass I.c (.gate q) = .mix → q < r₁ → q = r₀ :=
    fun q hq hlt => by
      rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hq) with hq0 | hq1
      · exact hq0
      · exact absurd (Finset.mem_singleton.mp hq1) hlt.ne
  have hlin_r0 : (∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u)) →
      EvenShape I.obs a (fun w => I.tr w (.gate r₀)) → False := fun hLin_nonR0 hr₀ => by
    have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → EvenShape I.obs a (fun w => I.tr w u) := fun u hult => by
      by_cases h0 : u = .gate r₀
      · subst h0; exact hr₀
      · exact hLin_nonR0 u hult h0
    exact evenShape_bin_ne_highBit I.hobs ha5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
      (hLin G₁.rhs G₁.rhs_lt) hval1
  have hsplit_r0 : (∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u)) →
      ((∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False) →
      (∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ →
        (∀ w, w.getLsbD a.val = boolBin G₁.isXor (I.tr w u) (I.tr w (.gate r₀))) → False) →
      False := fun hLin_nonR0 hkill_eq_r0 hkill_with_r0 => by
    by_cases hL0 : G₁.lhs = .gate r₀
    · by_cases hR0 : G₁.rhs = .gate r₀
      · cases his1 : G₁.isXor
        · exact hkill_eq_r0 fun w => by
            simpa [his1, hL0, hR0, boolBin_false, Bool.and_self] using hval1 w
        · exact not_const_highBit a false fun w => by
            simpa [his1, hL0, hR0, boolBin_true, Bool.xor_self] using hval1 w
      · exact hkill_with_r0 G₁.rhs G₁.rhs_lt hR0 fun w => by rw [hval1 w, hL0, boolBin_comm]
    · by_cases hR0 : G₁.rhs = .gate r₀
      · exact hkill_with_r0 G₁.lhs G₁.lhs_lt hL0 fun w => by rw [hval1 w, hR0]
      · exact evenShape_bin_ne_highBit I.hobs ha5 G₁.isXor
          (hLin_nonR0 G₁.lhs G₁.lhs_lt hL0) (hLin_nonR0 G₁.rhs G₁.rhs_lt hR0) hval1
  by_cases hGg : (gatesOf I.c .guess).card = 0
  ·
    have hU := covered_guess_highSeed I h hGg h5 ha
    obtain ⟨j₀, hj₀⟩ := guessInput_of_no_guessGates hGg (u := uGuess₀) huGuess₀
    obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ (I.tr w uObs₀) (w.getLsbD m₀.val) := fun w => by
      rw [hg0, hj₀, I.tr_guess, hm₀]
    have hSmall : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
      have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
        Finset.disjoint_left.mpr fun x h1' h2' => by
          simpa using (mem_gatesOf.mp h1').symm.trans (mem_gatesOf.mp h2')
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hgf_obs1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (wireClass I.c u).hasGuess = false → Obs1 I.obs (fun w => I.tr w u) := fun u hu =>
      obs1_of_guessFree_prev_le1 I hu fun s hs => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hlt
        have hsG : s ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := by
          rcases wire_cases_guessFree (hs ▸ hu) with ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
          · cases hp
          · exact (Wire.gate.inj hs') ▸ hs'G
        exact lt_irrefl _ ((Finset.card_le_one.mp hSmall k hk s hsG) ▸ hlt)
    have huObs₀_1 : Obs1 I.obs (fun w => I.tr w uObs₀) := hgf_obs1 uObs₀ (by rw [huObs₀])
    have hguess_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → (wireClass I.c u).hasGuess = true →
        ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, I.tr w u = w.getLsbD m.val := by
      intro u hult hne0 hgu
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rw [wireClass_castAdd] at hgu; cases hgu
      · obtain ⟨m, hm5, hma, hm⟩ := hU j
        exact ⟨m, hm5, hma, fun w => by rw [I.tr_guess, hm w]⟩
      · cases hqo : (wireClass I.c (.gate q)).hasObs
        · exact (gatesOf_card_zero_absurd hGg (WireClass.ext hqo hgu)).elim
        · exact absurd (congrArg Wire.gate (hmix_lt q (WireClass.ext hqo hgu) (hult q rfl))) hne0
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      cases hgu : (wireClass I.c u).hasGuess
      · exact .obs1 (hgf_obs1 u hgu)
      · obtain ⟨m, hm5, hma, hm⟩ := hguess_in u hult hne0 hgu
        exact .seed hm5 hma hm
    cases isXor₀
    · exact hlin_r0 hLin_nonR0 (.zeroOnFalse {m₀} (by simp) (by simpa using hm₀a.symm)
        (by simpa using hm₀5) fun w hw => by
          rw [hg0', hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false])
    ·
      have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq =>
        huObs₀_1.ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm fun w => by
          have hw := heq w; rw [hg0', boolBin_true] at hw
          rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
      refine hsplit_r0 hLin_nonR0 hkill_eq_r0 ?_
      intro u hult hne0 heq
      cases his1 : G₁.isXor
      · cases hgu : (wireClass I.c u).hasGuess
        · have hu1 := (hgf_obs1 u hgu).and_eq_highBit_imp_true I.hobs ha5
            fun w => by simpa [his1, boolBin_false] using heq w
          exact hkill_eq_r0 fun w => by rw [heq w, his1, boolBin_false, hu1 w, Bool.true_and]
        · obtain ⟨m, _, hma, hm⟩ := hguess_in u hult hne0 hgu
          exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
            simpa [his1, boolBin_false, hm] using heq w
      · cases hgu : (wireClass I.c u).hasGuess
        ·
          have hxor : ∀ w, (I.tr w u ^^ I.tr w uObs₀) = (w.getLsbD a.val ^^ w.getLsbD m₀.val) :=
            fun w => by
              have hw := heq w; rw [his1, boolBin_true, hg0', boolBin_true] at hw
              rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ y) = ((x ^^ (y ^^ z)) ^^ z)) _ _ _
          rcases wire_cases_guessFree hgu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
          · exact huObs₀_1.xor_bit_ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm p fun w => by
              simpa [I.tr_obs] using hxor w
          · rcases wire_cases_guessFree (by rw [huObs₀] : (wireClass I.c uObs₀).hasGuess = false) with
              ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
            · exact (hgf_obs1 (.gate s) hgu).xor_bit_ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm p
                fun w => by simpa [hp, I.tr_obs, Bool.xor_comm] using hxor w
            · have hss : s = s' := Finset.card_le_one.mp hSmall s hsG s' hs'G
              exact const_ne_xor_bits hm₀a.symm false fun w => by
                simpa [hs', hss, Bool.xor_self] using (hxor w).symm
        · obtain ⟨m, hm5, hma, hm⟩ := hguess_in u hult hne0 hgu
          exact huObs₀_1.zeroPinned_ne_highBit I.hobs ha5 Finset.card_le_two
            (highPair_notMem hma hm₀a) (highPair_ge hm5 hm₀5) fun w hw => by
              have h' := heq w
              rw [his1, boolBin_true, hm, hg0', boolBin_true, hw m (by simp), hw m₀ (by simp),
                Bool.false_xor, Bool.xor_false] at h'
              exact h'
  ·
    have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGc0 : (gatesOf I.c .const).card = 0 := by omega
    have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
    have hObs_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        wireClass I.c u = .obs → ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hu => by
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨p, rfl⟩
      · rw [wireClass_natAdd] at hu; simp at hu
      · exact (gatesOf_card_zero_absurd hGo0 hu).elim
    obtain ⟨i₀, hi₀⟩ := hObs_in uObs₀ huObs₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
      rw [hg0, hi₀, I.tr_obs]
    have hclear : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, wireClass I.c u = .guess →
        ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ a ∉ S ∧ (∀ k ∈ S, 5 ≤ k.val) ∧
          ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w u = false := fun u hu => by
      obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
        h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl u hu
      exact ⟨S, by omega, fun haS' => (notMem_outputsOf_of_mem haS : a ∉ outputsOf I.c .guess) (hSsub haS'),
        fun k hk => h5 k (notMem_outputsOf_of_mem (hSsub hk)), hZ⟩
    obtain ⟨S₀, hS₀c, haS₀, hS₀h, hZ₀⟩ := hclear uGuess₀ huGuess₀
    have hcls : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) →
        u ≠ .gate r₀ → wireClass I.c u = .guess ∨ wireClass I.c u = .obs := by
      intro u hult hne0
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact .inr (wireClass_castAdd _ _)
      · exact .inl (wireClass_natAdd _ _)
      · cases hcu : wireClass I.c (.gate q) with
        | mk ho hg =>
          cases ho <;> cases hg
          · exact (gatesOf_card_zero_absurd hGc0 hcu).elim
          · exact .inl rfl
          · exact .inr rfl
          · exact absurd (congrArg Wire.gate (hmix_lt q hcu (hult q rfl))) hne0
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      rcases hcls u hult hne0 with hcu | hcu
      · obtain ⟨S, hSc, haS', hSh, hZ⟩ := hclear u hcu
        exact .zeroOnFalse S hSc haS' hSh hZ
      · obtain ⟨p, hp⟩ := hObs_in u hcu
        exact .obsBit p fun w => by rw [hp, I.tr_obs]
    cases isXor₀
    · exact hlin_r0 hLin_nonR0 (.zeroOnFalse S₀ hS₀c haS₀ hS₀h fun w hw => by
        rw [hg0', boolBin_false, hZ₀ w hw, Bool.and_false])
    ·
      refine hsplit_r0 hLin_nonR0 (fun heq =>
        zeroPinned_obsBit_ne_highBit I.hobs ha5 (by omega) hS₀h i₀ fun w hw => by
          rw [heq w, hg0', boolBin_true, hZ₀ w hw, Bool.xor_false]) ?_
      intro u hult hne0 heq
      rcases hcls u hult hne0 with hcu | hcu
      · obtain ⟨S₁, hS₁c, haS₁, hS₁h, hZ₁⟩ := hclear u hcu
        cases his1 : G₁.isXor
        · have hw := heq (BitVec.twoPow 64 a.val)
          rw [his1, boolBin_false, hZ₁ _ (twoPow_bits_false_of_notMem haS₁), Bool.false_and,
            twoPow_getLsbD_self] at hw
          exact Bool.noConfusion hw
        · exact zeroPinned_obsBit_ne_highBit I.hobs ha5
            ((Finset.card_union_le S₀ S₁).trans (by omega))
            (fun k hk => (Finset.mem_union.mp hk).elim (hS₀h k) (hS₁h k)) i₀ fun w hw => by
              have h' := heq w
              rw [his1, boolBin_true, hg0', boolBin_true,
                hZ₀ w (fun k hk => hw k (Finset.mem_union_left _ hk)),
                hZ₁ w (fun k hk => hw k (Finset.mem_union_right _ hk)),
                Bool.false_xor, Bool.xor_false] at h'
              exact h'
      · obtain ⟨p, hp⟩ := hObs_in u hcu
        cases his1 : G₁.isXor
        · exact I.hobs.obs_and_ne_highBit p a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
            simpa [his1, boolBin_false, hp, I.tr_obs] using (heq w).symm
        · exact (Obs1.xor2 p i₀ fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 hS₀c haS₀ hS₀h
            fun w hw => by
              have h' := heq w
              rw [his1, boolBin_true, hp, I.tr_obs, hg0', boolBin_true, hZ₀ w hw,
                Bool.xor_false] at h'
              exact h'

lemma covered_impossible_even (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases hr₀_out : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := hr₀_out
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    dsimp only at huObs huGuess
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · exact covered_even_r0_out_obsInput I h hmin ha isXor huGuess fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs]
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · exact covered_even_r0_out_obsGate I h hmin (mem_gatesOf.mpr huObs) ha isXor huGuess fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr]
  · push Not at hr₀_out
    have h1 := mix_card_add_one_le_of_unused I.c hinj hmin.1 hr₀_out
    by_cases hGm3 : (gatesOf I.c .mix).card = 3
    · exact covered_even_r0_internal_3mix I h hmin hr₀_out hGm3
    · exact covered_even_r0_internal_2mix I h hmin hr₀_out (by omega)

lemma EvenParityObsProps.exists_pins_one_obs_false {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 8)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ w.getLsbD x.val = true ∧
      (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert x S) i
    ((Finset.card_insert_le x S).trans (by omega)) ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, hSh⟩)
  exact ⟨w, fun p hp => hw p (Finset.mem_insert_of_mem hp), hw x (Finset.mem_insert_self x S), hi⟩

lemma EvenParityObsProps.exists_pins_two_obs_true {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 7)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) (i : Fin 64) :
    ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ w.getLsbD x.val = true ∧
      w.getLsbD y.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true (insert x (insert y S)) i
    (by have := Finset.card_insert_le x (insert y S); have := Finset.card_insert_le y S; omega)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, (Finset.forall_mem_insert _ _ _).mpr ⟨hy, hSh⟩⟩)
  exact ⟨w, fun p hp => hw p (by simp [hp]), hw x (by simp), hw y (by simp), hi⟩

lemma EvenParityObsProps.xor_obs_not_forced {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 8)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x i : Fin 64} (hx : 5 ≤ x.val) {d : u64 → Bool}
    (hd : ∀ w, d w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val))
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  obtain ⟨w, hw, hx1, hi⟩ := hobs.exists_pins_one_obs_false hSc hSh hx i
  have h' := hF w hw
  rw [hd w, hx1, hi] at h'
  exact Bool.noConfusion h'

lemma EvenParityInv.kill_forced_partner (I : EvenParityInv) {c : Fin 64} (hc5 : 5 ≤ c.val)
    {S : Finset (Fin 64)} (hSc : S.card ≤ 4) (hSh : ∀ p ∈ S, 5 ≤ p.val) (hcS : c ∉ S)
    {d f : u64 → Bool} (hF : ∀ w, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false)
    (isX : Bool) (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (d w))
    (hf : PinnedAtom I.obs S c f) : False :=
  pinnedAtom_ne_highBit I.hobs hc5 hcS hSh hSc hf
    (forcedGate_eq hF isX fun w => by rw [heq w, boolBin_comm])

lemma not_forced_of_hit {S : Finset (Fin 64)} {d e : u64 → Bool} (hd : ∀ w, d w = e w)
    (hhit : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ e w = true)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  obtain ⟨w, hw, he⟩ := hhit
  rw [← hd w, hF w hw] at he
  exact Bool.noConfusion he

inductive Gate1Digit (I : EvenParityInv) (a b : Fin 64) (d : u64 → Bool) : Prop
  | obsXor (i : Fin 64) :
      (∀ w, d w = (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val)) → Gate1Digit I a b d
  | seedXor : (∀ w, d w = (w.getLsbD a.val ^^ w.getLsbD b.val)) → Gate1Digit I a b d

lemma Gate1Digit.not_forced {I : EvenParityInv} {a b : Fin 64} {d : u64 → Bool}
    (hd : Gate1Digit I a b d) (hab : a ≠ b) {S : Finset (Fin 64)} (hbS : b ∉ S)
    (hxor : ∀ i : Fin 64, ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val) = true)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  cases hd with
  | obsXor i h1 => exact not_forced_of_hit h1 (hxor i) hF
  | seedXor h1 =>
    refine not_forced_of_hit h1 ⟨pinSeed (insert a S),
      fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), ?_⟩ hF
    rw [pinSeed_mem (Finset.mem_insert_self a S), pinSeed_not_mem (by
      rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, hbS⟩)]
    rfl

lemma EvenParityInv.obsXorDigit (I : EvenParityInv) {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) {i : Fin 64}
    {j : Fin (digitWidth I.rs)}
    (hval : ∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) :
    j ∉ guessInIndices I.c ∧
      ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
  refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact bool_xor_solve _ _⟩
  obtain ⟨m, -, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  have hsolve : ∀ p q : Bool, p = ((p ^^ q) ^^ q) := by decide
  exact obs_ne_xor_seedBits_even I.hobs i x m (Ne.symm (hmg hx)) fun w => by
    rw [hval w, hm w]; exact hsolve _ _

structure ThreeMixSnap (I : EvenParityInv) where
  a : Fin 64
  b : Fin 64
  c : Fin 64
  hsize : I.c.size = 3
  hoa : I.c.outputs a = .gate ⟨0, by omega⟩
  hob : I.c.outputs b = .gate ⟨1, by omega⟩
  hoc : I.c.outputs c = .gate ⟨2, by omega⟩
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  hGguess : (gatesOf I.c .guess).card = 0
  hGmix : gatesOf I.c .mix = Finset.univ

lemma three_mix_snap (I : EvenParityInv) (hmix : (outputsOf I.c .mix).card = 3) :
    Nonempty (ThreeMixSnap I) := by
  have hsize := I.hsize
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c I.outputs_injective _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c I.outputs_injective (by omega) (hGmix ▸ Finset.mem_univ r)
  have hne : ∀ {x y : Fin 64} {r s : Fin I.c.size}, I.c.outputs x = .gate r →
      I.c.outputs y = .gate s → r.val ≠ s.val → x ≠ y := fun hx hy hrs h' =>
    hrs (congrArg Fin.val (Wire.gate.inj (hx.symm.trans (h' ▸ hy))))
  obtain ⟨a, hoa⟩ := honto ⟨0, by omega⟩
  obtain ⟨b, hob⟩ := honto ⟨1, by omega⟩
  obtain ⟨c, hoc⟩ := honto ⟨2, by omega⟩
  exact ⟨⟨a, b, c, hsize3, hoa, hob, hoc, hne hoa hob (by simp), hne hoa hoc (by simp),
    hne hob hoc (by simp), by omega, hGmix⟩⟩

namespace ThreeMixSnap

variable {I : EvenParityInv} (M : ThreeMixSnap I)

include M

lemma hmix (r : Fin I.c.size) : wireClass I.c (.gate r) = .mix :=
  mem_gatesOf.mp (M.hGmix ▸ Finset.mem_univ r)

lemma out_notMem {x : Fin 64} {r : Fin I.c.size} {k : WireClass} (hx : I.c.outputs x = .gate r)
    (hk : k ≠ .mix) : x ∉ outputsOf I.c k := fun h' =>
  hk ((mem_outputsOf.mp h').symm.trans (by rw [hx, M.hmix]))

lemma coveredDigit {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) :
    ∃ m ∈ outputsOf I.c .guess, (m ≠ M.a ∧ m ≠ M.b ∧ m ≠ M.c) ∧
      ∀ w, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  exact ⟨m, hmS, ⟨hmg M.hoa, hmg M.hob, hmg M.hoc⟩, hm⟩

lemma early_gate {q : Fin I.c.size} (hq : q.val < 2) :
    (∀ w, I.tr w (.gate q) = w.getLsbD M.a.val) ∨ ∀ w, I.tr w (.gate q) = w.getLsbD M.b.val := by
  have hsize := M.hsize
  rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
  · exact .inl fun w => by rw [show q = ⟨0, by omega⟩ from Fin.ext hq0, I.tr_gate_of_output M.hoa]
  · exact .inr fun w => by rw [show q = ⟨1, by omega⟩ from Fin.ext hq1, I.tr_gate_of_output M.hob]

lemma gate0 : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (α₀ : Fin (digitWidth I.rs)), ∀ w : u64,
    w.getLsbD M.a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := by
  have hsize := M.hsize
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := ⟨0, by omega⟩) rfl (by rw [M.hGmix]; exact Finset.mem_univ _)
  exact ⟨isXor₀, i₀, α₀, fun w => by
    rw [← I.tr_gate_of_output M.hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]⟩

lemma gate1 : ∃ (isXor₁ : Bool) (u₁ v₁ : Wire (64 + digitWidth I.rs) I.c.size),
    Gate1MixedShape ⟨0, by have := M.hsize; omega⟩ u₁ v₁ ∧
      ∀ w : u64, w.getLsbD M.b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := by
  have hsize := M.hsize
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := ⟨0, by omega⟩) (r₁ := ⟨1, by omega⟩) rfl rfl
      (by rw [M.hGmix]; exact Finset.mem_univ _)
  exact ⟨isXor₁, u₁, v₁, hshape₁, fun w =>
    (I.tr_gate_of_output M.hob w).symm.trans (htr₁ (I.env w))⟩

lemma gate2 : ∃ (isXor₂ : Bool) (u₂ v₂ : Wire (64 + digitWidth I.rs) I.c.size),
    (∀ k, u₂ = .gate k → k.val < 2) ∧ (∀ k, v₂ = .gate k → k.val < 2) ∧
      ∀ w : u64, w.getLsbD M.c.val = boolBin isXor₂ (I.tr w u₂) (I.tr w v₂) := by
  have hsize := M.hsize
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c ⟨2, by omega⟩ (by simp [M.hmix])
  exact ⟨G₂.isXor, G₂.lhs, G₂.rhs, G₂.lhs_lt, G₂.rhs_lt, fun w =>
    (I.tr_gate_of_output M.hoc w).symm.trans (G₂.trace_eq (I.env w))⟩

lemma digit0 (ha5 : 5 ≤ M.a.val) : ∃ (i₀ : Fin 64) (α₀ : Fin (digitWidth I.rs)),
    α₀ ∉ guessInIndices I.c ∧
      ∀ w, I.digit w α₀ = (w.getLsbD M.a.val ^^ (I.obs w).getLsbD i₀.val) := by
  obtain ⟨isXor₀, i₀, α₀, hg0⟩ := M.gate0
  cases isXor₀
  · exact (I.hobs.obs_and_ne_highBit i₀ M.a ha5 (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
  · exact ⟨i₀, α₀, I.obsXorDigit M.hoa hg0⟩

lemma digit1 (ha5 : 5 ≤ M.a.val) (hb5 : 5 ≤ M.b.val) {i₀ : Fin 64} {α₀ : Fin (digitWidth I.rs)}
    (h0 : ∀ w, I.digit w α₀ = (w.getLsbD M.a.val ^^ (I.obs w).getLsbD i₀.val)) :
    ∃ α₁ : Fin (digitWidth I.rs), α₁ ∉ guessInIndices I.c ∧ α₁ ≠ α₀ ∧
      Gate1Digit I M.a M.b (fun w => I.digit w α₁) := by
  obtain ⟨isXor₁, u₁, v₁, hshape₁, hg1⟩ := M.gate1
  cases hshape₁ with
  | gateGate =>
    exact (highBit_ne_boolBin_bits M.hab M.hab isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output M.hoa]).elim
  | gateObs i =>
    exact (I.hobs.obs_bin_seedBit_impossible hb5 ha5 isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output M.hoa, I.tr_obs, boolBin_comm]).elim
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD M.b.val = boolBin isXor₁ (w.getLsbD M.a.val) (I.digit w j) :=
      fun w => by rw [hg1 w, I.tr_gate_of_output M.hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, -, ⟨-, hmb, -⟩, hmw⟩ := M.coveredDigit hj
      exact (highBit_ne_boolBin_bits M.hab hmb isXor₁ fun w => by rw [hv w, hmw]).elim
    cases isXor₁
    · exact (highBit_ne_bit_and M.hab (fun w => I.digit w j) hv).elim
    by_cases hj0 : j = α₀
    · subst hj0
      exact (affine1_ne_highBit I.hobs i₀ M.b false hb5 fun w => by
        have hw := hv w; rw [boolBin_true, h0 w] at hw
        rw [hw, Bool.xor_false]
        exact bool_xor_cancel_left _ _).elim
    · exact ⟨j, hj, hj0, .seedXor fun w => by
        have hw := hv w; rw [boolBin_true] at hw
        rw [hw]; exact (bool_xor_cancel_left _ _).symm⟩
  | obsGuess i j =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i M.b hb5 (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
    obtain ⟨hj, h1⟩ := I.obsXorDigit M.hob fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
    by_cases hj0 : j = α₀
    · subst hj0
      have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
      exact (I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i M.a M.b ha5 hb5 M.hab fun w =>
        hxor _ _ _ _ ((h0 w).symm.trans (h1 w))).elim
    · exact ⟨j, hj, hj0, .obsXor i h1⟩

end ThreeMixSnap

structure TwoSlackSnap (I : EvenParityInv) extends ThreeMixSnap I where
  hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val
  hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card

lemma twoSlack_snap (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) :
    Nonempty (TwoSlackSnap I) := by
  obtain ⟨M⟩ := three_mix_snap I h.mix_card
  have hM56 : (outputsOf I.c .guess).card = 56 := by
    have hsum' := I.toInvCircuit.card_outputs_classes
    have hobs5 : (outputsOf I.c .obs).card = 5 := by
      rw [h.obs_eq]; exact card_lowBits (n := 5) (by decide)
    have := h.mix_card
    omega
  have hprod := h.prod_le
  rw [hM56] at hprod
  have hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
    rw [card_guessInIndices I.c I.outputs_injective M.hGguess, hM56]
    exact hprod.trans (by norm_num)
  exact ⟨{ M with hge5 := le_of_hasGuess I.c h.obs_eq, hle }⟩

namespace TwoSlackSnap

variable {I : EvenParityInv} (S : TwoSlackSnap I)

include S

lemma ha5 : 5 ≤ S.a.val := S.hge5 S.a (by rw [S.hoa, S.hmix])

lemma hb5 : 5 ≤ S.b.val := S.hge5 S.b (by rw [S.hob, S.hmix])

lemma hc5 : 5 ≤ S.c.val := S.hge5 S.c (by rw [S.hoc, S.hmix])

lemma guessOut {p : Fin 64} (hp : p ∈ outputsOf I.c .guess) :
    5 ≤ p.val ∧ p ≠ S.a ∧ p ≠ S.b ∧ p ≠ S.c := by
  have hpS := mem_outputsOf.mp hp
  refine ⟨S.hge5 p (by rw [hpS]), ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp [S.hoa, S.hob, S.hoc, S.hmix] at hpS

lemma highCoveredDigit {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) :
    ∃ m : Fin 64, (5 ≤ m.val ∧ m ≠ S.a ∧ m ≠ S.b ∧ m ≠ S.c) ∧
      ∀ w, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, -, hm⟩ := S.coveredDigit hj
  exact ⟨m, S.guessOut hmS, hm⟩

end TwoSlackSnap

structure TwoSlackDigits (I : EvenParityInv) extends TwoSlackSnap I where
  i₀ : Fin 64
  α₀ : Fin (digitWidth I.rs)
  α₁ : Fin (digitWidth I.rs)
  hα₀ : α₀ ∉ guessInIndices I.c
  hα₁ : α₁ ∉ guessInIndices I.c
  hα₁₀ : α₁ ≠ α₀
  h0 : ∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
  h1 : Gate1Digit I a b (fun w => I.digit w α₁)

lemma TwoSlackSnap.digits {I : EvenParityInv} (S : TwoSlackSnap I) : Nonempty (TwoSlackDigits I) := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := S.digit0 S.ha5
  obtain ⟨α₁, hα₁, hα₁₀, h1⟩ := S.digit1 S.ha5 S.hb5 h0
  exact ⟨{ S with i₀, α₀, α₁, hα₀, hα₁, hα₁₀, h0, h1 }⟩

namespace TwoSlackDigits

variable {I : EvenParityInv} (D : TwoSlackDigits I)

include D

lemma xor_hit {S : Finset (Fin 64)} (hS : S ⊆ outputsOf I.c .guess) (hSc : S.card ≤ 2)
    {x : Fin 64} (hx5 : 5 ≤ x.val) (i : Fin 64) : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) = true := by
  obtain ⟨w, hw, hx1, hi⟩ :=
    I.hobs.exists_pins_one_obs_false (by omega) (fun p hp => (D.guessOut (hS hp)).1) hx5 i
  exact ⟨w, hw, by rw [hx1, hi]; rfl⟩

lemma digit_not_forced {γ : Fin (digitWidth I.rs)} (hγ : γ = D.α₀ ∨ γ = D.α₁)
    {S : Finset (Fin 64)} (hS : S ⊆ outputsOf I.c .guess) (hSc : S.card ≤ 2)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false) : False := by
  rcases hγ with rfl | rfl
  · exact not_forced_of_hit D.h0 (D.xor_hit hS hSc D.ha5 D.i₀) hF
  · exact D.h1.not_forced D.hab (fun hbS => D.out_notMem D.hob (by simp) (hS hbS))
      (D.xor_hit hS hSc D.hb5) hF

lemma force {γ : Fin (digitWidth I.rs)} (hγ : γ ∉ guessInIndices I.c) (hγ₀ : γ ≠ D.α₀)
    (hγ₁ : γ ≠ D.α₁) : ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 2 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
  obtain ⟨S, hS, hSc, e, he, hF⟩ :=
    I.three_forcing D.hle D.hα₀ D.hα₁ hγ D.hα₁₀.symm (Ne.symm hγ₀) (Ne.symm hγ₁)
  rcases he with rfl | rfl | rfl
  · exact (D.digit_not_forced (.inl rfl) hS hSc hF).elim
  · exact (D.digit_not_forced (.inr rfl) hS hSc hF).elim
  · exact ⟨S, hS, hSc, hF⟩

lemma digit_pinned (j : Fin (digitWidth I.rs)) (T : Finset (Fin 64)) :
    PinnedAtom I.obs T D.c (fun w => I.digit w j) := by
  by_cases hj : j ∈ guessInIndices I.c
  · obtain ⟨m, ⟨hm5, -, -, hmc⟩, hm⟩ := D.highCoveredDigit hj
    exact .seedBit hm5 hmc hm
  by_cases hj0 : j = D.α₀
  · subst hj0; exact .seedXorObs D.ha5 D.hac D.i₀ D.h0
  by_cases hj1 : j = D.α₁
  · subst hj1
    rcases D.h1 with ⟨i₁, h1⟩ | h1
    · exact .seedXorObs D.hb5 D.hbc i₁ h1
    · exact .seedXorSeed D.ha5 D.hac D.hb5 D.hbc h1
  obtain ⟨S, hS, hSc, hF⟩ := D.force hj hj0 hj1
  exact .zeroOnTrue S hSc (fun p hp => ⟨(D.guessOut (hS hp)).1, (D.guessOut (hS hp)).2.2.2⟩) hF

lemma wire_pinned (u : Wire (64 + digitWidth I.rs) I.c.size) (hult : ∀ k, u = .gate k → k.val < 2)
    (T : Finset (Fin 64)) : PinnedAtom I.obs T D.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · exact pred_of_pointwise (D.digit_pinned j T) fun w => I.tr_guess w j
  · rcases D.early_gate (hult q rfl) with h | h
    · exact .seedBit D.ha5 D.hac h
    · exact .seedBit D.hb5 D.hbc h

lemma knownWire_shape (u : Wire (64 + digitWidth I.rs) I.c.size)
    (hult : ∀ k, u = .gate k → k.val < 2)
    (hjok : ∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁) :
    EvenShape I.obs D.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · rcases hjok j rfl with hj | rfl | rfl
    · obtain ⟨m, ⟨hm5, -, -, hmc⟩, hm⟩ := D.highCoveredDigit hj
      exact .seed hm5 hmc fun w => by rw [I.tr_guess, hm w]
    · exact .seedXorObs D.a D.i₀ D.ha5 D.hac fun w => by rw [I.tr_guess, D.h0 w]
    · rcases D.h1 with ⟨i₁, h1⟩ | h1
      · exact .seedXorObs D.b i₁ D.hb5 D.hbc fun w => by rw [I.tr_guess, h1 w]
      · exact .seedXorSeed D.ha5 D.hb5 D.hac D.hbc fun w => by rw [I.tr_guess, h1 w]
  · rcases D.early_gate (hult q rfl) with h | h
    · exact .seed D.ha5 D.hac h
    · exact .seed D.hb5 D.hbc h

lemma kill_fresh {isX : Bool} (u : Wire (64 + digitWidth I.rs) I.c.size)
    (hult : ∀ k, u = .gate k → k.val < 2) {α₂ : Fin (digitWidth I.rs)}
    (hα₂ : α₂ ∉ guessInIndices I.c) (hα₂₀ : α₂ ≠ D.α₀) (hα₂₁ : α₂ ≠ D.α₁)
    (heq : ∀ w, w.getLsbD D.c.val = boolBin isX (I.tr w u) (I.digit w α₂)) : False := by
  obtain ⟨S, hS, hSc, hF⟩ := D.force hα₂ hα₂₀ hα₂₁
  exact I.kill_forced_partner D.hc5 (by omega) (fun p hp => (D.guessOut (hS hp)).1)
    (fun hcS => (D.guessOut (hS hcS)).2.2.2 rfl) hF isX heq (D.wire_pinned u hult S)

lemma kill : False := by
  obtain ⟨isX, u, v, hu, hv, hval⟩ := D.gate2
  by_cases hL : ∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁
  · by_cases hR : ∀ j : Fin (digitWidth I.rs), v = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁
    · exact evenShape_bin_ne_highBit I.hobs D.hc5 isX
        (D.knownWire_shape u hu hL) (D.knownWire_shape v hv hR) hval
    · push Not at hR
      obtain ⟨α₂, rfl, hα₂, hα₂₀, hα₂₁⟩ := hR
      exact D.kill_fresh u hu hα₂ hα₂₀ hα₂₁ fun w => by simpa [I.tr_guess] using hval w
  · push Not at hL
    obtain ⟨α₂, rfl, hα₂, hα₂₀, hα₂₁⟩ := hL
    exact D.kill_fresh v hv hα₂ hα₂₀ hα₂₁ fun w => by
      simpa [I.tr_guess, boolBin_comm] using hval w

end TwoSlackDigits

lemma twoSlack_impossible (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) : False := by
  obtain ⟨S⟩ := twoSlack_snap I h
  obtain ⟨D⟩ := S.digits
  exact D.kill

inductive LateInput (I : InvCircuit) (c : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (p : Fin 64) : (∀ w, f w = (I.obs w).getLsbD p.val) → LateInput I c f
  | seed (y : Fin 64) : 5 ≤ y.val → y ≠ c → (∀ w, f w = w.getLsbD y.val) → LateInput I c f
  | digit (j : Fin (digitWidth I.rs)) : (∀ w, f w = I.digit w j) → LateInput I c f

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
    obtain ⟨m, hmS, -, hm⟩ := I.coveredDigit_copies_seed hj
    exact ⟨m, hGhigh m hmS, fun h => hcG (h ▸ hmS), hmS, hm⟩
  have hLin : ∀ {f : u64 → Bool}, LateInput I.toInvCircuit c f →
      (¬ ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ) → EvenShape I.obs c f := by
    intro f hf hnf
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, hy⟩ | ⟨j, hj⟩
    · exact .obsBit p hp
    · exact .seed hy5 hyc hy
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact .seed hm5 hmc fun w => by rw [hj w, hm w]
      · by_cases hjα : j = α
        · subst hjα; exact .seedXorObs x i hx5 hxc fun w => by rw [hj w, hαv w]
        · exact (hnf ⟨j, hjJ, hjα, hj⟩).elim
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα hγ (Ne.symm hγα)
    rcases he with rfl | rfl
    · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => hGhigh p (hS hp)) hx5 hαv hF).elim
    · exact ⟨S, hS, hSc, hF⟩
  have hfresh : ∀ {f : u64 → Bool} (γ : Fin (digitWidth I.rs)), LateInput I.toInvCircuit c f →
      γ ∉ guessInIndices I.c → γ ≠ α →
      (∀ w, w.getLsbD c.val = boolBin isX (f w) (I.digit w γ)) → False := by
    intro f γ hf hγ hγα heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce γ hγ hγα
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => hGhigh p (hS hp)
    have hcS : c ∉ S := fun h => hcG (hS h)
    have hkill := I.kill_forced_partner hc5 (by omega) hSh hcS hF isX heq
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, hy⟩ | ⟨j, hj⟩
    · exact hkill (.obsBit p hp)
    · exact hkill (.seedBit hy5 hyc hy)
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact hkill (.seedBit hm5 hmc fun w => (hj w).trans (hm w))
      by_cases hjα : j = α
      · subst hjα; exact hkill (.seedXorObs hx5 hxc i fun w => (hj w).trans (hαv w))
      · obtain ⟨S', hS', hS'c, hF'⟩ := hforce j hjJ hjα
        exact hkill (.zeroOnTrue S' (by omega)
          (fun p hp => ⟨hGhigh p (hS' hp), fun h => hcG (h ▸ hS' hp)⟩)
          fun w hw => (hj w).trans (hF' w hw))
  by_cases hfn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hfγ⟩ := hfn
    exact hfresh γ hg hγ hγα fun w => by rw [heq w, hfγ w, boolBin_comm]
  by_cases hgn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, g w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hgγ⟩ := hgn
    exact hfresh γ hf hγ hγα fun w => by rw [heq w, hgγ w]
  exact evenShape_bin_ne_highBit I.hobs hc5 isX (hLin hf hfn) (hLin hg hgn) heq

structure Obs4Snap (I : EvenParityInv) extends ThreeMixSnap I where
  hobsSub : outputsOf I.c .obs ⊆ lowBits 5
  hobs4 : (outputsOf I.c .obs).card = 4
  hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card

lemma obs4_snap (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) :
    Nonempty (Obs4Snap I) := by
  have hcount := h.obs_add_mix
  obtain ⟨M⟩ := three_mix_snap I (by omega)
  have hprod := h.prod_le
  rw [hM57] at hprod
  have hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [card_guessInIndices I.c I.outputs_injective M.hGguess, hM57]
    exact hprod.trans (by norm_num)
  exact ⟨{ M with hobsSub := h.obs_sub, hobs4 := hSo4, hle }⟩

namespace Obs4Snap

variable {I : EvenParityInv} (O : Obs4Snap I)

include O

lemma notObs {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) :
    x ∉ outputsOf I.c .obs := O.out_notMem hx (by simp)

lemma notGuess {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) :
    x ∉ outputsOf I.c .guess := O.out_notMem hx (by simp)

lemma notBothLow {x y : Fin 64} (hxy : x ≠ y) (hxO : x ∉ outputsOf I.c .obs)
    (hyO : y ∉ outputsOf I.c .obs) : 5 ≤ x.val ∨ 5 ≤ y.val := by
  by_contra hcon; push Not at hcon
  have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
    intro k hk
    simp only [Finset.mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · exact mem_lowBits.mpr hcon.1
    · exact mem_lowBits.mpr hcon.2
    · exact O.hobsSub hk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
    Finset.card_insert_of_notMem hyO, O.hobs4, card_lowBits (n := 5) (by decide)] at hcard
  omega

lemma high_of_low {x y : Fin 64} {r s : Fin I.c.size} (hx : I.c.outputs x = .gate r)
    (hy : I.c.outputs y = .gate s) (hxy : x ≠ y) (hx5 : ¬ 5 ≤ x.val) : 5 ≤ y.val :=
  (O.notBothLow hxy (O.notObs hx) (O.notObs hy)).resolve_left hx5

lemma guessHigh {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r)
    (hx5 : ¬ 5 ≤ x.val) : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
  (O.notBothLow (fun h' : x = m => O.notGuess hx (h' ▸ hm)) (O.notObs hx) fun h' => by
    have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this).resolve_left hx5

lemma lateInput (ha : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.a.val))
    (hb : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.b.val))
    (u : Wire (64 + digitWidth I.rs) I.c.size) (hult : ∀ k, u = .gate k → k.val < 2) :
    LateInput I.toInvCircuit O.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · exact .digit j fun w => I.tr_guess w j
  · rcases O.early_gate (hult q rfl) with h | h
    · exact pred_of_pointwise ha h
    · exact pred_of_pointwise hb h

lemma kill_late {z : Fin 64} {r : Fin I.c.size} (hz : I.c.outputs z = .gate r) (hz5 : ¬ 5 ≤ z.val)
    (hc5 : 5 ≤ O.c.val) (ha : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.a.val))
    (hb : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.b.val)) {x i : Fin 64}
    (hx5 : 5 ≤ x.val) (hxc : x ≠ O.c) {α : Fin (digitWidth I.rs)} (hα : α ∉ guessInIndices I.c)
    (hαv : ∀ w, I.digit w α = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val)) : False := by
  obtain ⟨isX, u, v, hu, hv, hval⟩ := O.gate2
  exact lateGate_one_free_digit_impossible I O.hle (O.guessHigh hz hz5) hc5 (O.notGuess O.hoc)
    hx5 hxc hα hαv isX (O.lateInput ha hb u hu) (O.lateInput ha hb v hv) hval

lemma kill_high_high (ha5 : 5 ≤ O.a.val) (hb5 : 5 ≤ O.b.val) : False := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := O.digit0 ha5
  obtain ⟨α₁, hα₁, hα₁₀, h1⟩ := O.digit1 ha5 hb5 h0
  obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing O.hle hα₀ hα₁ (Ne.symm hα₁₀)
  rcases he with rfl | rfl
  · exact not_forced_of_hit h0
      (I.hobs.exists_pins_xor_obs hSc ha5 (fun h' => O.notGuess O.hoa (hS h')) i₀) hF
  · exact h1.not_forced O.hab (fun h' => O.notGuess O.hob (hS h'))
      (I.hobs.exists_pins_xor_obs hSc hb5 fun h' => O.notGuess O.hob (hS h')) hF

lemma kill_high_low (ha5 : 5 ≤ O.a.val) (hb5 : ¬ 5 ≤ O.b.val) : False := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := O.digit0 ha5
  exact O.kill_late O.hob hb5 (O.high_of_low O.hob O.hoc O.hbc hb5)
    (.seed O.a ha5 O.hac fun _ => rfl)
    (.obsBit O.b fun w => (I.hobs.low_lt5 w O.b.val (by omega)).symm) ha5 O.hac hα₀ h0

lemma digit1_low (ha5 : ¬ 5 ≤ O.a.val) : ∃ (α₁ : Fin (digitWidth I.rs)) (p₁ : Fin 64),
    α₁ ∉ guessInIndices I.c ∧
      ∀ w : u64, I.digit w α₁ = (w.getLsbD O.b.val ^^ (I.obs w).getLsbD p₁.val) := by
  have hb5 := O.high_of_low O.hoa O.hob O.hab ha5
  have hlow : ∀ w, (I.obs w).getLsbD O.a.val = w.getLsbD O.a.val := fun w =>
    I.hobs.low_lt5 w O.a.val (by omega)
  obtain ⟨isXor₁, u₁, v₁, hshape₁, hg1⟩ := O.gate1
  cases hshape₁ with
  | gateGate =>
    exact (highBit_ne_boolBin_bits O.hab O.hab isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output O.hoa]).elim
  | gateObs i =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i O.b hb5 (fun w => w.getLsbD O.a.val) fun w => by
        rw [hg1 w, boolBin_false, I.tr_gate_of_output O.hoa, I.tr_obs, Bool.and_comm]).elim
    · exact (affine2_ne_highBit I.hobs O.a i O.b false hb5 fun w => by
        rw [hg1 w, boolBin_true, I.tr_gate_of_output O.hoa, I.tr_obs, hlow w, Bool.xor_false]).elim
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD O.b.val = boolBin isXor₁ (w.getLsbD O.a.val) (I.digit w j) :=
      fun w => by rw [hg1 w, I.tr_gate_of_output O.hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, -, ⟨-, hmb, -⟩, hm⟩ := O.coveredDigit hj
      exact (highBit_ne_boolBin_bits O.hab hmb isXor₁ fun w => by rw [hv w, hm w]).elim
    cases isXor₁
    · exact (highBit_ne_bit_and O.hab (fun w => I.digit w j) hv).elim
    · exact ⟨j, O.a, hj, fun w => by
        have hw := hv w; rw [boolBin_true, ← hlow w] at hw
        rw [hw]; exact bool_xor_solve _ _⟩
  | obsGuess i j =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i O.b hb5 (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
    obtain ⟨hj, h1⟩ := I.obsXorDigit O.hob fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
    exact ⟨j, i, hj, h1⟩

lemma kill_low (ha5 : ¬ 5 ≤ O.a.val) : False := by
  have hb5 := O.high_of_low O.hoa O.hob O.hab ha5
  obtain ⟨α₁, p₁, hα₁, h1⟩ := O.digit1_low ha5
  exact O.kill_late O.hoa ha5 (O.high_of_low O.hoa O.hoc O.hac ha5)
    (.obsBit O.a fun w => (I.hobs.low_lt5 w O.a.val (by omega)).symm)
    (.seed O.b hb5 O.hbc fun _ => rfl) hb5 O.hbc hα₁ h1

end Obs4Snap

lemma oneSlack_obs4_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) : False := by
  obtain ⟨O⟩ := obs4_snap I h hM57 hSo4
  by_cases ha5 : 5 ≤ O.a.val
  · by_cases hb5 : 5 ≤ O.b.val
    · exact O.kill_high_high ha5 hb5
    · exact O.kill_high_low ha5 hb5
  · exact O.kill_low ha5

inductive GuessGateFirst (I : EvenParityInv) (r_g : Fin I.c.size) (a i₀ : Fin 64) : Prop
  | digit (α₀ : Fin (digitWidth I.rs)) : α₀ ∉ guessInIndices I.c →
      (∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → GuessGateFirst I r_g a i₀
  | gate : (∀ w, I.tr w (.gate r_g) = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) →
      GuessGateFirst I r_g a i₀

structure GuessGateSnap (I : EvenParityInv) where
  h : EvenOneSlack I.toInvCircuit
  hM57 : (outputsOf I.c .guess).card = 57
  r_g : Fin I.c.size
  hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g
  isXorG : Bool
  j₁ : Fin (digitWidth I.rs)
  j₂ : Fin (digitWidth I.rs)
  hrg_val : ∀ w : u64, I.tr w (.gate r_g) = boolBin isXorG (I.digit w j₁) (I.digit w j₂)
  a : Fin 64
  b : Fin 64
  ha5 : 5 ≤ a.val
  hb5 : 5 ≤ b.val
  hab : a ≠ b
  haM : wireClass I.c (I.c.outputs a) = .mix
  hbM : wireClass I.c (I.c.outputs b) = .mix
  i₀ : Fin 64
  hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val
  hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
    5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val
  hgate1 : SmallPinnedAtom I.obs b (fun w => I.tr w (.gate r_g)) →
    (∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs b (fun w => I.digit w j)) → False
  first : GuessGateFirst I r_g a i₀

structure GuessGateOut (I : EvenParityInv) extends GuessGateSnap I where
  m_g : Fin 64
  hm_gS : m_g ∈ outputsOf I.c .guess
  hmg : I.c.outputs m_g = .gate r_g
  α₀ : Fin (digitWidth I.rs)
  hα₀ : α₀ ∉ guessInIndices I.c
  h0 : ∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)

namespace GuessGateOut

variable {I : EvenParityInv} (G : GuessGateOut I)

include G

lemma hmg5 : 5 ≤ G.m_g.val := G.hge5 G.m_g (by rw [mem_outputsOf.mp G.hm_gS])

lemma hmga : G.m_g ≠ G.a := fun h' => by
  have := (mem_outputsOf.mp G.hm_gS).symm.trans (h' ▸ G.haM); simp at this

lemma hmgb : G.m_g ≠ G.b := fun h' => by
  have := (mem_outputsOf.mp G.hm_gS).symm.trans (h' ▸ G.hbM); simp at this

lemma hmg_eq (w : u64) :
    w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.j₁) (I.digit w G.j₂) :=
  (I.tr_gate_of_output G.hmg w).symm.trans (G.hrg_val w)

lemma covered_ne {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) {m : Fin 64}
    (hm : ∀ w, I.digit w j = w.getLsbD m.val) : m ≠ G.m_g := fun h' => by
  have := I.output_of_digit_eq hj hm; rw [h', G.hmg] at this; cases this

lemma hJcard : (guessInIndices I.c).card = 56 := by
  rw [card_guessInIndices_erase_gate I.c I.outputs_injective G.hr_g_uniq G.hm_gS G.hmg, G.hM57]

lemma hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
  have hprod := G.h.prod_le
  rw [G.hJcard]; rw [G.hM57] at hprod; exact hprod.trans (by norm_num)

lemma copies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
    (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b ∧ m ≠ G.m_g) := fun j hj => by
  obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
  exact ⟨m, ⟨hm5, hma, hmb, G.covered_ne hj hm⟩, hm⟩

lemma force3 {e₁ e₂ : Fin (digitWidth I.rs)} (h₁ : e₁ ∉ guessInIndices I.c)
    (h₂ : e₂ ∉ guessInIndices I.c) (h12 : e₁ ≠ e₂) (h₁0 : e₁ ≠ G.α₀) (h₂0 : e₂ ≠ G.α₀) :
    ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g) ∧
      ∃ e, (e = e₁ ∨ e = e₂) ∧
        ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ :=
    G.copies.three_forcing G.hle G.hα₀ h₁ h₂ (Ne.symm h₁0) (Ne.symm h₂0) h12
  rcases he with rfl | he
  · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 G.h0 hF).elim
  · exact ⟨S, hSc, hSP, e, he, hF⟩

lemma vanish {γ : Fin (digitWidth I.rs)} {S : Finset (Fin 64)} (hSc : S.card ≤ 2)
    (hSP : ∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false) :
    SmallPinnedAtom I.obs G.b (fun w => I.digit w γ) :=
  ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2.1⟩, PinnedAtom.zero hF⟩

lemma r1 (hcl : ∀ j ∉ guessInIndices I.c, j ≠ G.α₀ →
    SmallPinnedAtom I.obs G.b (fun w => I.digit w j)) : False :=
  G.hgate1 (PinnedAtom.seedBit G.hmg5 G.hmgb (I.tr_gate_of_output G.hmg)).small fun j hj => by
    by_cases hj0 : j = G.α₀
    · rw [hj0]; exact (PinnedAtom.seedXorObs G.ha5 G.hab G.i₀ G.h0).small
    · exact hcl j hj hj0

lemma class_rest {e : Fin (digitWidth I.rs)} (heJ : e ∉ guessInIndices I.c) (he0 : e ≠ G.α₀)
    (hpin : SmallPinnedAtom I.obs G.b (fun w => I.digit w e))
    (hkill : ∀ S : Finset (Fin 64), S.card ≤ 2 →
      (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g) →
      (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false) → False) : False :=
  G.r1 fun j hj hj0 => by
    by_cases hje : j = e
    · subst hje; exact hpin
    obtain ⟨S, hSc, hSP, e', he', hF⟩ := G.force3 heJ hj (Ne.symm hje) he0 hj0
    rcases he' with rfl | rfl
    · exact (hkill S hSc hSP hF).elim
    · exact G.vanish hSc hSP hF

lemma kill_α₀_partner {v : Fin (digitWidth I.rs)}
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.α₀) (I.digit w v)) :
    False := by
  have hα : EvenShape I.obs G.m_g (fun w => I.digit w G.α₀) :=
    .seedXorObs G.a G.i₀ G.ha5 G.hmga.symm G.h0
  by_cases hvJ : v ∈ guessInIndices I.c
  · obtain ⟨m, _, hm5, _, _, hm⟩ := G.hJw v hvJ
    exact evenShape_bin_ne_highBit I.hobs G.hmg5 G.isXorG hα (.seed hm5 (G.covered_ne hvJ hm) hm) huv
  by_cases hvu : v = G.α₀
  · rw [hvu] at huv
    exact evenShape_bin_ne_highBit I.hobs G.hmg5 G.isXorG hα hα huv
  cases his : G.isXorG
  · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {G.m_g, G.a} G.i₀
      (Finset.card_le_two.trans (by norm_num)) (highPair_ge G.hmg5 G.ha5)
    have hw := huv w
    rw [his, boolBin_false, G.h0 w, hhigh G.m_g (Finset.mem_insert_self G.m_g _),
      hhigh G.a (Finset.mem_insert_of_mem (Finset.mem_singleton_self G.a)),
      hi₀1, Bool.xor_self, Bool.false_and] at hw
    exact Bool.noConfusion hw
  · have hv_eq : ∀ w : u64,
        I.digit w v = (w.getLsbD G.m_g.val ^^ w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val) :=
      fun w => by
        have hw := huv w; rw [his, boolBin_true, G.h0 w] at hw
        rw [hw]; exact (by decide : ∀ x y z : Bool, z = (((x ^^ y) ^^ z) ^^ x ^^ y)) _ _ _
    refine G.class_rest hvJ hvu
      ((PinnedAtom.seed2 G.hmg5 G.hmgb G.ha5 G.hab true true G.i₀ fun w => by
        rw [hv_eq w, boolBin_true, Bool.true_and]).small) fun S _ hSP hF => ?_
    obtain ⟨w, hw, hmg1, ha1, hi⟩ := I.hobs.exists_pins_two_obs_true (by omega)
      (fun p hp => (hSP p hp).1) G.hmg5 G.ha5 G.i₀
    have hd := hF w hw
    rw [hv_eq w, hmg1, ha1, hi] at hd
    exact Bool.noConfusion hd

lemma kill_covered_partner {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hu0 : u ≠ G.α₀) (hvJ : v ∈ guessInIndices I.c)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  obtain ⟨m, _, hm5, -, hmb, hm⟩ := G.hJw v hvJ
  have hmmg : m ≠ G.m_g := G.covered_ne hvJ hm
  cases his : G.isXorG
  · exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
      simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
  · have hu_eq : ∀ w : u64, I.digit w u = (w.getLsbD G.m_g.val ^^ w.getLsbD m.val) := fun w => by
      have hw := huv w; rw [his, boolBin_true, hm w] at hw
      rw [hw]; exact bool_xor_solve_left _ _
    refine G.class_rest hu hu0
      ((PinnedAtom.seedXorSeed G.hmg5 G.hmgb hm5 hmb hu_eq).small) fun S _ hSP hF => ?_
    refine not_forced_of_hit hu_eq ⟨pinSeed (insert m S),
      fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), ?_⟩ hF
    rw [pinSeed_mem (p := m) (Finset.mem_insert_self m S), pinSeed_not_mem (p := G.m_g) (by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hmmg, fun h' => (hSP G.m_g h').2.2.2 rfl⟩)]
    rfl

lemma kill_self {u : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c) (hu0 : u ≠ G.α₀)
    (huu : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w u)) : False := by
  cases his : G.isXorG
  · have hmg_u : ∀ w : u64, I.digit w u = w.getLsbD G.m_g.val := fun w => by
      have hw := huu w; rw [his, boolBin_false, Bool.and_self] at hw; exact hw.symm
    have hcopies' : CopiesSeeds I.toInvCircuit (insert u (guessInIndices I.c))
        (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b) := fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨G.m_g, ⟨G.hmg5, G.hmga, G.hmgb⟩, hmg_u⟩
      · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
        exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩
    have hle' : I.rs.prod ≤ 2 * 2 ^ (insert u (guessInIndices I.c)).card := by
      have hprod := G.h.prod_le
      rw [Finset.card_insert_of_notMem hu, G.hJcard]; rw [G.hM57] at hprod
      exact hprod.trans (by norm_num)
    refine G.r1 fun j hj hj0 => ?_
    by_cases hju : j = u
    · subst hju
      exact (PinnedAtom.seedBit G.hmg5 G.hmgb hmg_u).small
    obtain ⟨S, hSc, hSP, e, he, hF⟩ := hcopies'.pair_forcing hle' (e₀ := G.α₀) (e₁ := j)
      (by simp [Ne.symm hu0, G.hα₀]) (by simp [hju, hj]) (Ne.symm hj0)
    rcases he with rfl | rfl
    · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 G.h0 hF).elim
    · exact ⟨S, hSc.trans (by norm_num), fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩,
        PinnedAtom.zero hF⟩
  · exact not_const_highBit G.m_g false fun w => by
      simpa [his, boolBin_true, Bool.xor_self] using huu w

lemma finish {e₁ o : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c) (ho0 : o ≠ G.α₀)
    {S₁ : Finset (Fin 64)} (hS₁c : S₁.card ≤ 2)
    (hS₁P : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g)
    (hF₁ : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false)
    (ho_eq : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
      I.digit w o = w.getLsbD G.m_g.val) : False := by
  have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.b := fun p hp => ⟨(hS₁P p hp).1, (hS₁P p hp).2.2.1⟩
  refine G.r1 fun j hj hj0 => ?_
  by_cases hje : j = e₁
  · subst hje; exact ⟨S₁, hS₁c, hS₁b, PinnedAtom.zero hF₁⟩
  by_cases hjo : j = o
  · subst hjo
    exact ⟨S₁, hS₁c, hS₁b, {G.m_g}, true, false, 0, by simp, by simpa using ⟨G.hmg5, G.hmgb⟩,
      fun w hw hY => by
        show I.digit w _ = _
        rw [ho_eq w hw, hY G.m_g (Finset.mem_singleton_self G.m_g)]; rfl⟩
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.force3 ho hj (Ne.symm hjo) ho0 hj0
  rcases he with rfl | rfl
  · have h1 := ho_eq (pinSeed (insert G.m_g (S₁ ∪ S))) fun p hp => pinSeed_mem (by simp [hp])
    rw [hF _ fun p hp => pinSeed_mem (by simp [hp]), pinSeed_mem (p := G.m_g) (by simp)] at h1
    exact Bool.noConfusion h1
  · exact G.vanish hSc hSP hF

lemma kill_free_pair {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hu0 : u ≠ G.α₀) (hvJ : v ∉ guessInIndices I.c) (hv0 : v ≠ G.α₀) (hvu : v ≠ u)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.force3 hu hvJ (Ne.symm hvu) hu0 hv0
  cases his : G.isXorG
  · have hw := huv (pinSeed (insert G.m_g S))
    have hpins : ∀ p ∈ S, (pinSeed (insert G.m_g S)).getLsbD p.val = true := fun p hp =>
      pinSeed_mem (Finset.mem_insert_of_mem hp)
    rw [his, boolBin_false, pinSeed_mem (p := G.m_g) (Finset.mem_insert_self G.m_g S)] at hw
    rcases he with rfl | rfl
    · rw [hF _ hpins, Bool.false_and] at hw; exact Bool.noConfusion hw
    · rw [hF _ hpins, Bool.and_false] at hw; exact Bool.noConfusion hw
  · rcases he with rfl | rfl
    · exact G.finish hvJ hv0 hSc hSP hF fun w hw => by
        have h' := huv w; rw [his, boolBin_true, hF w hw, Bool.false_xor] at h'; exact h'.symm
    · exact G.finish hu hu0 hSc hSP hF fun w hw => by
        have h' := huv w; rw [his, boolBin_true, hF w hw, Bool.xor_false] at h'; exact h'.symm

lemma kill_partner {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hvα : u = G.α₀ ∨ v ≠ G.α₀)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  by_cases hu0 : u = G.α₀
  · rw [hu0] at huv; exact G.kill_α₀_partner huv
  by_cases hvJ : v ∈ guessInIndices I.c
  · exact G.kill_covered_partner hu hu0 hvJ huv
  by_cases hvu : v = u
  · rw [hvu] at huv; exact G.kill_self hu hu0 huv
  exact G.kill_free_pair hu hu0 hvJ (hvα.resolve_left hu0) hvu huv

lemma notBothJ : G.j₁ ∉ guessInIndices I.c ∨ G.j₂ ∉ guessInIndices I.c := by
  by_contra hcon; push Not at hcon
  obtain ⟨m₁, _, _, _, _, hm₁⟩ := G.hJw G.j₁ hcon.1
  obtain ⟨m₂, _, _, _, _, hm₂⟩ := G.hJw G.j₂ hcon.2
  exact highBit_ne_boolBin_bits (G.covered_ne hcon.1 hm₁) (G.covered_ne hcon.2 hm₂) G.isXorG
    fun w => by rw [G.hmg_eq w, hm₁ w, hm₂ w]

lemma kill : False := by
  have hswap : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.j₂) (I.digit w G.j₁) :=
    fun w => by rw [G.hmg_eq w, boolBin_comm]
  by_cases hj₁0 : G.j₁ = G.α₀
  · exact G.kill_partner (by rw [hj₁0]; exact G.hα₀) (.inl hj₁0) G.hmg_eq
  by_cases hj₂0 : G.j₂ = G.α₀
  · exact G.kill_partner (by rw [hj₂0]; exact G.hα₀) (.inl hj₂0) hswap
  rcases G.notBothJ with hj₁' | hj₂'
  · exact G.kill_partner hj₁' (.inr hj₂0) G.hmg_eq
  · exact G.kill_partner hj₂' (.inr hj₁0) hswap

end GuessGateOut

lemma GuessGateSnap.kill_out {I : EvenParityInv} (S : GuessGateSnap I) {m_g : Fin 64}
    (hm_gS : m_g ∈ outputsOf I.c .guess) (hmg : I.c.outputs m_g = .gate S.r_g) : False := by
  cases S.first with
  | digit α₀ hα₀ h0 => exact GuessGateOut.kill { S with m_g, hm_gS, hmg, α₀, hα₀, h0 }
  | gate hq =>
    have hsolve : ∀ x y : Bool, x = (y ^^ (x ^^ y)) := by decide
    exact I.hobs.obs_bin_seedBit_impossible S.ha5 (S.hge5 m_g (by rw [mem_outputsOf.mp hm_gS]))
      true fun w => by rw [boolBin_true, ← I.tr_gate_of_output hmg w, hq w]; exact hsolve _ _

structure GuessGateInner (I : EvenParityInv) extends GuessGateSnap I where
  hrg_out : ∀ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g ≠ .gate r_g

namespace GuessGateInner

variable {I : EvenParityInv} (G : GuessGateInner I)

include G

lemma hJcard : (guessInIndices I.c).card = 57 := by
  rw [card_guessInIndices_of_no_gate_out I.c I.outputs_injective G.hr_g_uniq G.hrg_out, G.hM57]

lemma hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
  have hprod := G.h.prod_le
  rw [G.hJcard]; rw [G.hM57] at hprod; exact hprod.trans (by norm_num)

lemma copies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
    (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b) := fun j hj => by
  obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
  exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩

lemma pair {o j : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c)
    (hj : j ∉ guessInIndices I.c) (hoj : o ≠ j)
    (hno : ∀ S : Finset (Fin 64), S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b) →
      (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w o = false) → False) :
    ∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.b) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.copies.pair_forcing G.hle ho hj hoj
  rcases he with rfl | rfl
  · exact (hno S hSc hSP hF).elim
  · exact ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩, hF⟩

lemma kill_digit {α₀ : Fin (digitWidth I.rs)} (hα₀ : α₀ ∉ guessInIndices I.c)
    (h0 : ∀ w, I.digit w α₀ = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  have hkind : ∀ j, DigitKind I.obs G.b G.a G.i₀ (fun w => I.digit w j) := fun j => by
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, _, hm5, _, hmb, hm⟩ := G.hJw j hj
      exact .seed m hm5 hmb hm
    by_cases hj0 : j = α₀
    · subst hj0; exact .seedXorObs h0
    obtain ⟨S, hSc, hSP, hF⟩ := G.pair hα₀ hj (Ne.symm hj0) fun S hSc hSP hF =>
      I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 h0 hF
    exact .zeroOnTrue S hSc hSP hF
  exact G.hgate1 (pred_of_pointwise
      (DigitKind.boolBin_small G.ha5 G.hab (hkind G.j₁) (hkind G.j₂) G.isXorG) G.hrg_val)
    fun j _ => (hkind j).small G.ha5 G.hab

lemma r1_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    (hcl : ∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs G.b (fun w => I.digit w j)) : False :=
  G.hgate1 (PinnedAtom.seedXorObs G.ha5 G.hab G.i₀ hrg_a).small hcl

lemma oneInJ
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    {u v : Fin (digitWidth I.rs)} (hu : u ∈ guessInIndices I.c) (hv : v ∉ guessInIndices I.c)
    (huv : ∀ w, boolBin G.isXorG (I.digit w u) (I.digit w v) =
      (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  obtain ⟨m, _, hm5, _, hmb, hm⟩ := G.hJw u hu
  cases his : G.isXorG
  · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {G.a, m} G.i₀
      (Finset.card_le_two.trans (by decide)) (highPair_ge G.ha5 hm5)
    have hw := huv w
    rw [his, boolBin_false, hm w, hlow G.a (by simp), hlow m (by simp), hi₀1,
      Bool.false_and] at hw
    exact Bool.noConfusion hw
  · have hv_eq : ∀ w : u64, I.digit w v = (boolBin true (w.getLsbD m.val) (w.getLsbD G.a.val) ^^
        (true && (I.obs w).getLsbD G.i₀.val)) := fun w => by
      have hw := huv w; rw [his, boolBin_true, hm w] at hw
      rw [boolBin_true, Bool.true_and, Bool.xor_assoc, ← hw]
      exact (bool_xor_cancel_left _ _).symm
    refine G.r1_gate hrg_a fun j hj => ?_
    by_cases hjv : j = v
    · subst hjv; exact (PinnedAtom.seed2 hm5 hmb G.ha5 G.hab true true G.i₀ hv_eq).small
    obtain ⟨S, hSc, hSP, hF⟩ := G.pair hv hj (Ne.symm hjv) fun S hSc hSP hF => by
      obtain ⟨w, hw, hm1, ha1, hi⟩ := I.hobs.exists_pins_two_obs_true (by omega)
        (fun p hp => (hSP p hp).1) hm5 G.ha5 G.i₀
      have hd := hF w hw
      rw [hv_eq w, hm1, ha1, hi] at hd
      exact Bool.noConfusion hd
    exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩

lemma finish_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    {S₁ : Finset (Fin 64)} (hS₁c : S₁.card ≤ 1) (hS₁P : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b)
    {e₁ o : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c)
    (hF₁ : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false)
    (ho_eq : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
      I.digit w o = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.b := fun p hp => ⟨(hS₁P p hp).1, (hS₁P p hp).2.2⟩
  refine G.r1_gate hrg_a fun j hj => ?_
  by_cases hje : j = e₁
  · subst hje; exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, PinnedAtom.zero hF₁⟩
  by_cases hjo : j = o
  · subst hjo
    exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, {G.a}, true, true, G.i₀, by simp,
      by simpa using ⟨G.ha5, G.hab⟩, fun w hw hY => by
        show I.digit w _ = _
        rw [ho_eq w hw, hY G.a (Finset.mem_singleton_self G.a), Bool.true_and]⟩
  obtain ⟨S, hSc, hSP, hF⟩ := G.pair ho hj (Ne.symm hjo) fun S hSc hSP hF => by
    obtain ⟨w, hw, ha1, hi⟩ := I.hobs.exists_pins_one_obs_false (S := S₁ ∪ S)
      (by have := Finset.card_union_le S₁ S; omega) (fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp
        exacts [(hS₁P p hp).1, (hSP p hp).1]) G.ha5 G.i₀
    have h' := ho_eq w fun p hp => hw p (Finset.mem_union_left _ hp)
    rw [hF w fun p hp => hw p (Finset.mem_union_right _ hp), ha1, hi] at h'
    exact Bool.noConfusion h'
  exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩

lemma kill_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) :
    False := by
  have hrg0 : ∀ w : u64, boolBin G.isXorG (I.digit w G.j₁) (I.digit w G.j₂) =
      (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val) := fun w => by
    rw [← G.hrg_val w, hrg_a w]
  by_cases h1 : G.j₁ ∈ guessInIndices I.c <;> by_cases h2 : G.j₂ ∈ guessInIndices I.c
  · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := G.hJw G.j₁ h1
    obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := G.hJw G.j₂ h2
    obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {G.a, m₁, m₂} G.i₀
      (by have := Finset.card_insert_le G.a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
      ((Finset.forall_mem_insert _ _ _).mpr ⟨G.ha5, highPair_ge hm₁5 hm₂5⟩)
    have hw := hrg0 w
    rw [hm₁ w, hm₂ w, hlow G.a (by simp), hlow m₁ (by simp), hlow m₂ (by simp), hi₀1] at hw
    revert hw; cases G.isXorG <;> decide
  · exact G.oneInJ hrg_a h1 h2 hrg0
  · exact G.oneInJ hrg_a h2 h1 fun w => by rw [boolBin_comm, hrg0 w]
  by_cases hj12 : G.j₁ = G.j₂
  · rw [← hj12] at hrg0
    cases his : G.isXorG
    · exact G.kill_digit h1 fun w => by
        have hw := hrg0 w; rwa [his, boolBin_false, Bool.and_self] at hw
    · exact affine1_ne_highBit I.hobs G.i₀ G.a false G.ha5 fun w => by
        have hw := hrg0 w; rw [his, boolBin_true, Bool.xor_self] at hw
        rw [Bool.xor_false]
        exact bool_false_eq_xor _ _ hw
  obtain ⟨S₁, hS₁c, hS₁P, e₁, he₁, hF₁⟩ := G.copies.pair_forcing G.hle h1 h2 hj12
  cases his : G.isXorG
  · obtain ⟨w, hw, ha1, hi⟩ := I.hobs.exists_pins_one_obs_false (by omega)
      (fun p hp => (hS₁P p hp).1) G.ha5 G.i₀
    have hd := hF₁ w hw
    have h' := hrg0 w
    rw [his, boolBin_false, ha1, hi] at h'
    rcases he₁ with rfl | rfl
    · rw [hd, Bool.false_and] at h'; exact Bool.noConfusion h'
    · rw [hd, Bool.and_false] at h'; exact Bool.noConfusion h'
  · rcases he₁ with rfl | rfl
    · exact G.finish_gate hrg_a hS₁c hS₁P h2 hF₁ fun w hw => by
        have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.false_xor] at h'
    · exact G.finish_gate hrg_a hS₁c hS₁P h1 hF₁ fun w hw => by
        have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.xor_false] at h'

lemma kill : False := by
  cases G.first with
  | digit α₀ hα₀ h0 => exact G.kill_digit hα₀ h0
  | gate hq => exact G.kill_gate hq

end GuessGateInner

lemma oneSlack_guessGate_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hGg1 : (gatesOf I.c .guess).card = 1) : False := by
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card hobsSub5
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hGc0 : (gatesOf I.c .const).card = 0 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 :=
    Finset.eq_of_subset_of_card_le hobsSub5 (by rw [hSo5, card_lowBits (n := 5) (by decide)])
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsEq5
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g := fun q hq =>
    Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g
  have hneMix : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hneMix
  have hmin := (gatesOf I.c .mix).isLeast_min' hneMix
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
      rw [hw]; exact bool_xor_solve _ _
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hg1 : ∀ w : u64, w.getLsbD b.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (G₁.trace_eq (I.env w))
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]), hmg hoa, hmg hob, hm⟩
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
        · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hqc) with rfl | hq1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
  have hgate1 : SmallPinnedAtom I.obs b (fun w => I.tr w (.gate r_g)) →
      (∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs b (fun w => I.digit w j)) → False := by
    intro hrg hcl
    have hin : ∀ x : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, x = .gate k → k < r₁) →
        SmallPinnedAtom I.obs b (fun w => I.tr w x) := fun x hult => by
      rcases hwire1 x hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
      · exact (PinnedAtom.obsBit p fun w => I.tr_obs w p).small
      · rw [show (fun w => I.tr w (.input (Fin.natAdd 64 j))) = fun w => I.digit w j from
          funext fun w => I.tr_guess w j]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
          exact (PinnedAtom.seedBit hm5 hmb hm).small
        · exact hcl j hj
      · exact (PinnedAtom.seedBit ha5 hab (I.tr_gate_of_output hoa)).small
      · exact hrg
    exact pinnedGate_ne_highBit I.hobs hb5 (hin G₁.lhs G₁.lhs_lt) (hin G₁.rhs G₁.rhs_lt)
      G₁.isXor hg1
  have first : GuessGateFirst I r_g a i₀ := by
    rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
    · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
      rw [hp, wireClass_castAdd] at hwc; simp at hwc
    · have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
        fun w => by have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
      refine .digit α₀ (fun hmem => ?_) h0
      obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        have hw := h0 w; rw [hm w] at hw
        rw [boolBin_true, hw]; exact (bool_xor_cancel_right _ _).symm
    · have hqg : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
      exact .gate fun w => by rw [← hqg, ← hq, huG0_eq w]
  let ctx : GuessGateSnap I :=
    { h, hM57, r_g, hr_g_uniq, isXorG := Gg.isXor, j₁, j₂, hrg_val, a, b, ha5, hb5, hab,
      haM := hoa ▸ mem_gatesOf.mp hmin.1, hbM := hob ▸ mem_gatesOf.mp hr₁M,
      i₀, hge5, hJw, hgate1, first }
  by_cases hrg_out : ∃ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g = .gate r_g
  · obtain ⟨m_g, hm_gS, hmg⟩ := hrg_out
    exact ctx.kill_out hm_gS hmg
  · push Not at hrg_out
    exact GuessGateInner.kill { ctx with hrg_out }

def missingDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ j ∉ guessInIndices I.c, ∀ w, d w = I.digit w j

def forcedDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false

lemma missingDigit_pair (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    {d d' : u64 → Bool} (hd : missingDigit I d) (hd' : missingDigit I d') :
    (∀ w, d w = d' w) ∨ forcedDigit I d ∨ forcedDigit I d' := by
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hd'
  by_cases hjj : j = j'
  · subst hjj; exact Or.inl fun w => (hdj w).trans (hdj' w).symm
  obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing (by rw [← pow_succ']; exact hle) hj hj' hjj
  rcases he with rfl | rfl
  · exact Or.inr (Or.inl ⟨S, hS, hSc, fun w hw => (hdj w).trans (hF w hw)⟩)
  · exact Or.inr (Or.inr ⟨S, hS, hSc, fun w hw => (hdj' w).trans (hF w hw)⟩)

structure Obs5Snap (I : EvenParityInv) where
  h : EvenOneSlack I.toInvCircuit
  hM57 : (outputsOf I.c .guess).card = 57
  hSo5 : (outputsOf I.c .obs).card = 5
  hGg0 : (gatesOf I.c .guess).card = 0
  P : Fin 64
  Q : Fin 64
  rP : Fin I.c.size
  rQ : Fin I.c.size
  hPQ : P ≠ Q
  hoP : I.c.outputs P = .gate rP
  hoQ : I.c.outputs Q = .gate rQ
  hPmix : wireClass I.c (.gate rP) = .mix
  hQmix : wireClass I.c (.gate rQ) = .mix
  hrPQ : rP < rQ

inductive Obs5Pair {I : EvenParityInv} (ctx : Obs5Snap I) : Fin 64 → Fin 64 → Prop
  | pq : Obs5Pair ctx ctx.P ctx.Q
  | qp : Obs5Pair ctx ctx.Q ctx.P

lemma Obs5Pair.swap {I : EvenParityInv} {ctx : Obs5Snap I} {b c : Fin 64}
    (hbc : Obs5Pair ctx b c) : Obs5Pair ctx c b := by
  cases hbc
  exacts [.qp, .pq]

lemma Obs5Pair.left {I : EvenParityInv} {ctx : Obs5Snap I} {b c : Fin 64}
    (hbc : Obs5Pair ctx b c) : b = ctx.P ∨ b = ctx.Q := by
  cases hbc
  exacts [.inl rfl, .inr rfl]

inductive Obs5Class {I : EvenParityInv} (ctx : Obs5Snap I) (u : Wire (64 + digitWidth I.rs) I.c.size) :
    Prop
  | base : BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) → Obs5Class ctx u
  | missing : missingDigit I.toInvCircuit (fun w => I.tr w u) → Obs5Class ctx u
  | gateP : u = .gate ctx.rP → Obs5Class ctx u
  | gateQ : u = .gate ctx.rQ → Obs5Class ctx u
  | extra (k : Fin I.c.size) : k ≠ ctx.rP → k ≠ ctx.rQ → u = .gate k → Obs5Class ctx u

lemma Obs5Snap.hge5 {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
  le_of_hasGuess I.c
    (Finset.eq_of_subset_of_card_le ctx.h.obs_sub (by rw [ctx.hSo5, card_lowBits (n := 5) (by decide)]))

lemma Obs5Snap.hP5 {I : EvenParityInv} (ctx : Obs5Snap I) : 5 ≤ ctx.P.val :=
  ctx.hge5 ctx.P (by rw [ctx.hoP, ctx.hPmix])

lemma Obs5Snap.hQ5 {I : EvenParityInv} (ctx : Obs5Snap I) : 5 ≤ ctx.Q.val :=
  ctx.hge5 ctx.Q (by rw [ctx.hoQ, ctx.hQmix])

lemma Obs5Snap.hle {I : EvenParityInv} (ctx : Obs5Snap I) :
    I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1) := by
  rw [card_guessInIndices I.c I.outputs_injective ctx.hGg0]; exact ctx.h.prod_le

lemma Obs5Snap.hJw {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ ctx.P ∧ m ≠ ctx.Q ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j hj => by
  obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  exact ⟨m, ctx.hge5 m (by rw [mem_outputsOf.mp hmS]), hmg ctx.hoP, hmg ctx.hoQ, hm⟩

lemma Obs5Snap.hwire {I : EvenParityInv} (ctx : Obs5Snap I)
    (u : Wire (64 + digitWidth I.rs) I.c.size) : Obs5Class ctx u := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact .base (.obsBit p fun w => I.tr_obs w p)
  · by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, hm5, hmP, hmQ, hm⟩ := ctx.hJw j hj
      exact .base (.seed m hm5 hmP hmQ fun w => by rw [I.tr_guess, hm w])
    · exact .missing ⟨j, hj, fun w => I.tr_guess w j⟩
  · by_cases hkP : k = ctx.rP
    · exact .gateP (congrArg Wire.gate hkP)
    by_cases hkQ : k = ctx.rQ
    · exact .gateQ (congrArg Wire.gate hkQ)
    · exact .extra k hkP hkQ rfl

lemma Obs5Snap.hextra {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ k k' : Fin I.c.size, k ≠ ctx.rP → k ≠ ctx.rQ → k' ≠ ctx.rP → k' ≠ ctx.rQ → k = k' := by
  intro k k' hkP hkQ hk'P hk'Q
  by_contra hkk
  have h4 : ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size)).card = 4 := by
    simp [ctx.hrPQ.ne, hkP.symm, hk'P.symm, hkQ.symm, hk'Q.symm, hkk]
  have hle4 := Finset.card_le_univ ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size))
  have hsize := I.hsize
  rw [h4, Fintype.card_fin] at hle4
  omega

lemma Obs5Snap.hobsGate {I : EvenParityInv} (ctx : Obs5Snap I)
    (k : Fin I.c.size) (hkobs : wireClass I.c (.gate k) = .obs) :
    ∃ (isX : Bool) (p q : Fin 64), ∀ w, I.tr w (.gate k) =
      boolBin isX ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
  have hkP : k ≠ ctx.rP := fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs
  have hkQ : k ≠ ctx.rQ := fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs
  obtain ⟨Gk⟩ := binGate_of_nonconst I.c k (by simp [hkobs])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess Gk.wireClass_eq.symm).trans (by rw [hkobs]))
  have hleaf : ∀ v : Wire (64 + digitWidth I.rs) I.c.size, (∀ j, v = .gate j → j < k) →
      (wireClass I.c v).hasGuess = false → ∃ i : Fin 64, v = .input (Fin.castAdd _ i) :=
    fun v hvlt hv => (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
      have hne : ∀ r, wireClass I.c (.gate r) = .mix → j ≠ r := fun r hr h' => by
        have := hjG; rw [h'] at this
        rcases Finset.mem_union.mp this with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hr <;> cases hr
      exact lt_irrefl _ (ctx.hextra j k (hne _ ctx.hPmix) (hne _ ctx.hQmix) hkP hkQ ▸ hvlt j hj)
  obtain ⟨i₁, hi₁⟩ := hleaf Gk.lhs Gk.lhs_lt hl
  obtain ⟨i₂, hi₂⟩ := hleaf Gk.rhs Gk.rhs_lt hr
  refine ⟨Gk.isXor, i₁, i₂, fun w => (Gk.trace_eq (I.env w)).trans ?_⟩
  rw [hi₁, hi₂]
  exact congrArg₂ (boolBin Gk.isXor) (I.tr_obs w i₁) (I.tr_obs w i₂)

lemma Obs5Snap.hpins {I : EvenParityInv} (ctx : Obs5Snap I)
    {b c : Fin 64} (hbc : Obs5Pair ctx b c) :
    5 ≤ b.val ∧ ∀ x ∈ insert c (outputsOf I.c .guess), 5 ≤ x.val ∧ x ≠ b := by
  have hsub : ∀ x ∈ outputsOf I.c .guess, 5 ≤ x.val ∧ x ≠ ctx.P ∧ x ≠ ctx.Q := fun x hx => by
    have hxg := mem_outputsOf.mp hx
    refine ⟨ctx.hge5 x (by rw [hxg]), fun h' => ?_, fun h' => ?_⟩
    · rw [h', ctx.hoP, ctx.hPmix] at hxg; cases hxg
    · rw [h', ctx.hoQ, ctx.hQmix] at hxg; cases hxg
  cases hbc
  · refine ⟨ctx.hP5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hQ5, ctx.hPQ.symm⟩, ⟨(hsub x hx).1, (hsub x hx).2.1⟩]
  · refine ⟨ctx.hQ5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hP5, ctx.hPQ⟩, ⟨(hsub x hx).1, (hsub x hx).2.2⟩]

lemma Obs5Snap.hforced {I : EvenParityInv} (ctx : Obs5Snap I)
    {b c : Fin 64} {d : u64 → Bool} (hbc : Obs5Pair ctx b c)
    (hd : forcedDigit I.toInvCircuit d) : PinnedAtom I.obs ∅ b d := by
  obtain ⟨S, hS, hSc, hS0⟩ := hd
  exact ⟨S, false, false, 0, by omega,
    fun x hx => (ctx.hpins hbc).2 x (Finset.mem_insert_of_mem (hS hx)),
    fun w _ hw => by rw [hS0 w hw]; rfl⟩

inductive Obs5Leaf (I : EvenParityInv) (P Q : Fin 64) (α f : u64 → Bool) : Prop
  | leaf : OutLeaf I.obs P Q α f → Obs5Leaf I P Q α f
  | forced : forcedDigit I.toInvCircuit f → Obs5Leaf I P Q α f

inductive Obs5Wire (I : EvenParityInv) (P Q : Fin 64) (α X f : u64 → Bool) : Prop
  | leaf : Obs5Leaf I P Q α f → Obs5Wire I P Q α X f
  | extra : (∀ w, f w = X w) → Obs5Wire I P Q α X f

inductive Obs5Extra (I : EvenParityInv) (P Q : Fin 64) (α : u64 → Bool) (isXL : Bool)
    (p q : Fin 64) (X : u64 → Bool) : Prop
  | lhs : (∀ w, X w = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) →
      Obs5Extra I P Q α isXL p q X
  | const (c : Bool) : p = q → isXL = false → (∀ w, X w = c) → Obs5Extra I P Q α isXL p q X
  | obsGate (isX : Bool) (p' q' : Fin 64) : p = q → isXL = false →
      (∀ w, X w = boolBin isX ((I.obs w).getLsbD p'.val) ((I.obs w).getLsbD q'.val)) →
      Obs5Extra I P Q α isXL p q X
  | mix (isXN : Bool) (a b : u64 → Bool) : p = q → isXL = false → Obs5Leaf I P Q α a →
      Obs5Leaf I P Q α b → (∀ w, X w = boolBin isXN (a w) (b w)) → Obs5Extra I P Q α isXL p q X

lemma oneSlack_obs5_outputFirst {I : EvenParityInv} (ctx : Obs5Snap I)
    (G₀ : BinGate I.c.program ctx.rP) (hG₀l : wireClass I.c G₀.lhs = .obs)
    {j₀ : Fin (digitWidth I.rs)}
    (hg₀ : ∀ w, I.tr w (.gate ctx.rP) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀))
    (hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val) : False := by
  have hobs := I.hobs
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c ctx.rQ (by simp [ctx.hQmix])
  have hgQ : ∀ w : u64, w.getLsbD ctx.Q.val =
      boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoQ w).symm.trans (GQ.trace_eq (I.env w))
  have hsmall : ∀ {T : Finset (Fin 64)} {u : u64 → Bool},
      T ⊆ insert ctx.P (outputsOf I.c .guess) → T.card ≤ 2 →
      PinnedAtom I.obs T ctx.Q u → SmallPinnedAtom I.obs ctx.Q u := fun hT hTc hu =>
    ⟨_, hTc, fun x hx => (ctx.hpins (.qp)).2 x (hT hx), hu⟩
  have hkillObs : ∀ {b c : Fin 64} {T : Finset (Fin 64)},
      Obs5Pair ctx b c →
      T ⊆ insert c (outputsOf I.c .guess) → T.card ≤ 8 → ∀ (i j : Fin 64) (G : Bool → Bool → Bool),
      (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD b.val = G ((I.obs w).getLsbD i.val) ((I.obs w).getLsbD j.val)) → False :=
    fun hbc hT hTc i j G heq => pinnedObsFn_ne_highBit hobs (ctx.hpins hbc).1
      (fun h' => ((ctx.hpins hbc).2 _ (hT h')).2 rfl) (fun x hx => ((ctx.hpins hbc).2 x (hT hx)).1)
      hTc i j G heq
  have hkillT : ∀ {T : Finset (Fin 64)}, T ⊆ insert ctx.P (outputsOf I.c .guess) → T.card ≤ 4 →
      ∀ {f g : u64 → Bool}, PinnedAtom I.obs T ctx.Q f → PinnedAtom I.obs T ctx.Q g →
      ∀ isX : Bool, (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD ctx.Q.val = boolBin isX (f w) (g w)) → False :=
    fun hT hTc _ _ hf hg isX heq => pinnedAtom_bin_ne_highBit hobs ctx.hQ5
      (fun h' => ((ctx.hpins (.qp)).2 _ (hT h')).2 rfl)
      (fun x hx => ((ctx.hpins (.qp)).2 x (hT hx)).1) hTc hf hg isX heq
  obtain ⟨isXL, p, q, hLe, hLX⟩ : ∃ (isXL : Bool) (p q : Fin 64),
      (∀ w, I.tr w G₀.lhs = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) ∧
      ((p = q ∧ isXL = false) ∨ ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ G₀.lhs = .gate k) := by
    rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
    · exact ⟨false, p, p, fun w => by rw [hp, I.tr_obs, boolBin_false, Bool.and_self],
        Or.inl ⟨rfl, rfl⟩⟩
    · have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
      obtain ⟨isX, p, q, hpq⟩ := ctx.hobsGate k hkobs
      exact ⟨isX, p, q, fun w => by rw [hk, hpq w],
        Or.inr ⟨k, (fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs),
          (fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs), hk⟩⟩
  have hP0 : ∀ w : u64, w.getLsbD ctx.P.val = boolBin G₀.isXor
      (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) (I.digit w j₀) :=
    fun w => by rw [← I.tr_gate_of_output ctx.hoP w, hg₀ w, hLe w]
  obtain ⟨hX0, hD0⟩ := outputFirst_pin hobs ctx.hP5 isXL G₀.isXor (missingDigit I.toInvCircuit)
    (hδ₀.imp_right fun ⟨m, hm5, hmP, _, hm⟩ => ⟨m, hm5, hmP, hm⟩) hP0
  by_cases hF0 : forcedDigit I.toInvCircuit (fun w => I.digit w j₀)
  · obtain ⟨S, hS, hSc, hS0⟩ := hF0
    exact hkillObs (.pq) (hS.trans (Finset.subset_insert _ _)) (by omega) p q
      (boolBin isXL) fun w hw => by
        rw [hP0 w, hX0, boolBin_true, show I.digit w j₀ = false from hS0 w hw, Bool.xor_false]
  obtain ⟨α, hαD, hαF, hPeq⟩ : ∃ α : u64 → Bool, missingDigit I.toInvCircuit α ∧
      ¬forcedDigit I.toInvCircuit α ∧ ∀ w : u64, w.getLsbD ctx.P.val =
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) ^^ α w) :=
    ⟨_, hD0, hF0, fun w => by rw [hP0 w, hX0, boolBin_true]⟩
  have hmiss : ∀ d, missingDigit I.toInvCircuit d →
      (∀ w, d w = α w) ∨ forcedDigit I.toInvCircuit d := fun d hd =>
    (missingDigit_pair I.toInvCircuit ctx.hle hd hαD).imp_right fun h' => h'.resolve_right hαF
  have hcls : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
      Obs5Leaf I ctx.P ctx.Q α (fun w => I.tr w u) ∨
        ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ ∧ u = .gate k := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact .inl (.leaf (.base hu))
    · rcases hmiss _ hu with hu | hu
      · exact .inl (.leaf (.digit hu))
      · exact .inl (.forced hu)
    · exact .inl (.leaf (.seedP (I.tr_gate_of_output ctx.hoP)))
    · exact absurd (hult ctx.rQ rfl) (lt_irrefl _)
    · exact .inr ⟨k, hkP, hkQ, hult k rfl, rfl⟩
  obtain ⟨X, hX, hin⟩ : ∃ X : u64 → Bool, Obs5Extra I ctx.P ctx.Q α isXL p q X ∧
      ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
        Obs5Wire I ctx.P ctx.Q α X (fun w => I.tr w u) := by
    by_cases hex : ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ
    swap
    · refine ⟨_, .lhs fun _ => rfl, fun u hult => ?_⟩
      rcases hcls u hult with hu | ⟨k, hkP, hkQ, hklt, _⟩
      · exact .leaf hu
      · exact absurd ⟨k, hkP, hkQ, hklt⟩ hex
    obtain ⟨kX, hkXP, hkXQ, hkXlt⟩ := hex
    refine ⟨fun w => I.tr w (.gate kX), ?_, fun u hult => ?_⟩
    · rcases hLX with ⟨rfl, rfl⟩ | ⟨k, hkP, hkQ, hk⟩
      swap
      · exact .lhs fun w => by rw [← hLe w, hk, ctx.hextra k kX hkP hkQ hkXP hkXQ]
      cases hc : wireClass I.c (.gate kX) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact .const (I.tr 0#64 (.gate kX)) rfl rfl fun w =>
            trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64)
        · exact absurd (Finset.card_eq_zero.mp ctx.hGg0 ▸ mem_gatesOf.mpr hc) (Finset.notMem_empty kX)
        · obtain ⟨isX, p', q', hpq⟩ := ctx.hobsGate kX hc
          exact .obsGate isX p' q' rfl rfl hpq
        · obtain ⟨GN⟩ := binGate_of_nonconst I.c kX (by rw [hc]; intro h'; cases h')
          have hinN : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < kX) →
              Obs5Leaf I ctx.P ctx.Q α (fun w => I.tr w u) := by
            intro u hult
            rcases hcls u fun k hk => lt_trans (hult k hk) hkXlt with hu | ⟨k, hkP, hkQ, -, rfl⟩
            · exact hu
            · exact absurd (ctx.hextra k kX hkP hkQ hkXP hkXQ ▸ hult k rfl) (lt_irrefl _)
          exact .mix GN.isXor _ _ rfl rfl (hinN _ GN.lhs_lt) (hinN _ GN.rhs_lt)
            fun w => GN.trace_eq (I.env w)
    · rcases hcls u hult with hu | ⟨k, hkP, hkQ, _, rfl⟩
      · exact .leaf hu
      · exact .extra fun w => by rw [ctx.hextra k kX hkP hkQ hkXP hkXQ]
  have hunit : p = q → isXL = false → ∀ {a : u64 → Bool}, Obs5Leaf I ctx.P ctx.Q α a →
      ∃ T ⊆ outputsOf I.c .guess, T.card ≤ 1 ∧ PinnedAtom I.obs T ctx.Q a := by
    rintro rfl rfl a ((ha | ha | ha) | ⟨S, hS, hSc, hS0⟩)
    · exact ⟨∅, Finset.empty_subset _, by simp, ha.pinned (Or.inr rfl) ∅⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, .seedXorObs ctx.hP5 ctx.hPQ p fun w => ?_⟩
      rw [ha w, hPeq w, boolBin_false, Bool.and_self]
      exact bool_xor_solve _ _
    · exact ⟨∅, Finset.empty_subset _, by simp, .seedBit ctx.hP5 ctx.hPQ ha⟩
    · exact ⟨S, hS, hSc, .zero hS0⟩
  have hPsmall : SmallPinnedAtom I.obs ctx.Q (fun w => w.getLsbD ctx.P.val) :=
    (PinnedAtom.seedBit ctx.hP5 ctx.hPQ fun _ => rfl).small
  have hforcedQ : ∀ {d g : u64 → Bool}, forcedDigit I.toInvCircuit d →
      Obs5Wire I ctx.P ctx.Q α X g → ∀ isX : Bool,
      (∀ w, w.getLsbD ctx.Q.val = boolBin isX (d w) (g w)) → False := by
    intro d g hd hg isX heq
    have hdS := (ctx.hforced (.qp) hd).small
    obtain ⟨S, hS, hSc, hS0⟩ := hd
    have hS' : S ⊆ insert ctx.P (outputsOf I.c .guess) := hS.trans (Finset.subset_insert _ _)
    have hQg := forcedGate_eq hS0 isX heq
    rcases hg with ((hg | hg | hg) | hg) | hg
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (hg.pinned (Or.inr rfl) ∅).small isX heq
    · refine hkillObs (.qp) (Finset.insert_subset_insert ctx.P hS)
        ((Finset.card_insert_le _ _).trans (by omega)) p q (fun x y => !boolBin isXL x y)
        fun w hw => ?_
      have h' := hPeq w
      rw [hw ctx.P (Finset.mem_insert_self ctx.P S)] at h'
      rw [hQg w fun x hx => hw x (Finset.mem_insert_of_mem hx), hg w]
      exact (by decide : ∀ a l : Bool, true = (l ^^ a) → a = !l) _ _ h'
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (pred_of_pointwise hPsmall hg) isX heq
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (ctx.hforced (.qp) hg).small isX heq
    rcases hX with hXL | ⟨c, rfl, rfl, hc⟩ | ⟨isX', p', q', rfl, rfl, hXo⟩ |
      ⟨isXN, a, b, rfl, rfl, ha, hb, hXe⟩
    · exact hkillObs (.qp) hS' (by omega) p q (boolBin isXL) fun w hw => by
        rw [hQg w hw, hg w, hXL w]
    · exact hkillObs (.qp) hS' (by omega) p p (fun _ _ => c) fun w hw => by
        rw [hQg w hw, hg w, hc w]
    · exact hkillObs (.qp) hS' (by omega) p' q' (boolBin isX') fun w hw => by
        rw [hQg w hw, hg w, hXo w]
    · obtain ⟨Ta, hTa, hTac, hua⟩ := hunit rfl rfl ha
      obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb
      have hsubT : ∀ {x}, x ∈ S ∨ x ∈ Ta ∨ x ∈ Tb → x ∈ S ∪ Ta ∪ Tb := fun hx => by
        simp [Finset.mem_union] at hx ⊢; tauto
      refine hkillT
        ((Finset.union_subset (Finset.union_subset hS hTa) hTb).trans (Finset.subset_insert _ _))
        (by have := Finset.card_union_le (S ∪ Ta) Tb; have := Finset.card_union_le S Ta; omega)
        (hua.mono fun x hx => hsubT (Or.inr (Or.inl hx)))
        (hub.mono fun x hx => hsubT (Or.inr (Or.inr hx))) isXN fun w hw => ?_
      rw [hQg w fun x hx => hw x (hsubT (Or.inl hx)), hg w, hXe w]
  have hnf : ∀ {u : u64 → Bool}, Obs5Wire I ctx.P ctx.Q α X u → ¬forcedDigit I.toInvCircuit u →
      OutWire I.obs ctx.P ctx.Q α X u := by
    rintro u ((hu | hu) | hu) hnu
    exacts [.leaf hu, absurd hu hnu, .extra hu]
  have hf := hin _ GQ.lhs_lt
  have hg := hin _ GQ.rhs_lt
  by_cases hfF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.rhs) hfF hg GQ.isXor hgQ
  by_cases hgF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.lhs) hgF hf GQ.isXor fun w => by rw [hgQ w, boolBin_comm]
  refine outputFirst_narrow_impossible hobs ctx.hP5 ctx.hQ5 ctx.hPQ isXL GQ.isXor hPeq ?_
    (hnf hf hfF) (hnf hg hgF) hgQ
  rcases hX with hXL | ⟨c, rfl, rfl, hc⟩ | ⟨isX', p', q', rfl, rfl, hXo⟩ |
    ⟨isXN, a, b, rfl, rfl, ha, hb, hXe⟩
  · exact .lhs hXL
  · exact .shape rfl rfl (.const c hc)
  · exact .shape rfl rfl (pred_of_pointwise (.obs1 (Obs1.of_boolBin isX' p' q')) hXo)
  have hXkill : ∀ {a' b' : u64 → Bool} (isX' : Bool), forcedDigit I.toInvCircuit a' →
      Obs5Leaf I ctx.P ctx.Q α b' → (∀ w, X w = boolBin isX' (b' w) (a' w)) → False := by
    rintro a' b' isX' ⟨Sa, hSa, hSac, hSa0⟩ hb' hXe'
    obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb'
    have hXs : SmallPinnedAtom I.obs ctx.Q X := hsmall
      ((Finset.union_subset hSa hTb).trans (Finset.subset_insert _ _))
      ((Finset.card_union_le _ _).trans (by omega))
      (.bin_zero (fun w hw => hSa0 w fun x hx => hw x (Finset.subset_union_left hx))
        (hub.mono Finset.subset_union_right) isX' hXe')
    have hαs : SmallPinnedAtom I.obs ctx.Q α := by
      obtain ⟨T', hT', hT'c, hT⟩ := hunit rfl rfl (.leaf (.digit fun _ => rfl))
      exact hsmall (hT'.trans (Finset.subset_insert _ _)) (by omega) hT
    have hu : ∀ {u : u64 → Bool}, OutWire I.obs ctx.P ctx.Q α X u →
        SmallPinnedAtom I.obs ctx.Q u := fun hu =>
      hu.elim (fun _ hx => (hx.pinned (Or.inr rfl) ∅).small) hαs hPsmall hXs
    exact pinnedGate_ne_highBit hobs ctx.hQ5 (hu (hnf hf hfF)) (hu (hnf hg hgF)) GQ.isXor hgQ
  have hnfL : ∀ {u : u64 → Bool}, Obs5Leaf I ctx.P ctx.Q α u → ¬forcedDigit I.toInvCircuit u →
      OutLeaf I.obs ctx.P ctx.Q α u := by
    rintro u (hu | hu) hnu
    exacts [hu, absurd hu hnu]
  by_cases haF : forcedDigit I.toInvCircuit a
  · exact (hXkill isXN haF hb fun w => by rw [hXe w, boolBin_comm]).elim
  by_cases hbF : forcedDigit I.toInvCircuit b
  · exact (hXkill isXN hbF ha hXe).elim
  exact .mix isXN a b rfl rfl (hnfL ha haF) (hnfL hb hbF) hXe

inductive Obs5MixLeaf (I : EvenParityInv) (P Q : Fin 64) (α N f : u64 → Bool) : Prop
  | input : MixInput I.obs P Q α N f → Obs5MixLeaf I P Q α N f
  | forced : forcedDigit I.toInvCircuit f → Obs5MixLeaf I P Q α N f

inductive Obs5MixWire (I : EvenParityInv) (P Q : Fin 64) (α N : u64 → Bool) (s : Fin 64)
    (f : u64 → Bool) : Prop
  | leaf : Obs5MixLeaf I P Q α N f → Obs5MixWire I P Q α N s f
  | seed : (∀ w, f w = w.getLsbD s.val) → Obs5MixWire I P Q α N s f

lemma Obs5MixLeaf.input_of_not_forced {I : EvenParityInv} {P Q : Fin 64} {α N f : u64 → Bool}
    (hf : Obs5MixLeaf I P Q α N f) (hF : ¬forcedDigit I.toInvCircuit f) :
    MixInput I.obs P Q α N f := by
  rcases hf with hf | hf
  exacts [hf, absurd hf hF]

lemma Obs5MixWire.wire_of_not_forced {I : EvenParityInv} {P Q s : Fin 64} {α N f : u64 → Bool}
    (hf : Obs5MixWire I P Q α N s f) (hF : ¬forcedDigit I.toInvCircuit f) :
    MixWire I.obs P Q α N s f := by
  rcases hf with (hf | hf) | hf
  exacts [.input hf, absurd hf hF, .seed hf]

lemma oneSlack_obs5_mixFirst {I : EvenParityInv} (ctx : Obs5Snap I)
    {r₀ : Fin I.c.size} (hr₀lt : r₀ < ctx.rP)
    (G₀ : BinGate I.c.program r₀) (hG₀l : wireClass I.c G₀.lhs = .obs)
    {j₀ : Fin (digitWidth I.rs)}
    (hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀))
    (hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val) : False := by
  have hobs := I.hobs
  obtain ⟨GP⟩ := binGate_of_nonconst I.c ctx.rP (by simp [ctx.hPmix])
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c ctx.rQ (by simp [ctx.hQmix])
  have hgP : ∀ w : u64, w.getLsbD ctx.P.val =
      boolBin GP.isXor (I.tr w GP.lhs) (I.tr w GP.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoP w).symm.trans (GP.trace_eq (I.env w))
  have hgQ : ∀ w : u64, w.getLsbD ctx.Q.val =
      boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoQ w).symm.trans (GQ.trace_eq (I.env w))
  have hr₀Q : r₀ ≠ ctx.rQ := (lt_trans hr₀lt ctx.hrPQ).ne
  have hone : ∀ k, k ≠ ctx.rP → k ≠ ctx.rQ → k = r₀ :=
    fun k hkP hkQ => ctx.hextra k r₀ hkP hkQ hr₀lt.ne hr₀Q
  obtain ⟨i, hi⟩ : ∃ i : Fin 64, G₀.lhs = .input (Fin.castAdd _ i) := by
    rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
    · exact ⟨p, hp⟩
    · exfalso
      have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
      have hk0 : k = r₀ := hone k (fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs)
        (fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs)
      exact lt_irrefl _ (hk0 ▸ G₀.lhs_lt k hk)
  have hN : ∀ w, I.tr w (.gate r₀) =
      boolBin G₀.isXor ((I.obs w).getLsbD i.val) (I.digit w j₀) := fun w => by
    rw [hg₀ w, hi, I.tr_obs]
  have hkillT : ∀ {b c : Fin 64} {T : Finset (Fin 64)},
      Obs5Pair ctx b c →
      T ⊆ insert c (outputsOf I.c .guess) → T.card ≤ 4 → ∀ {f g : u64 → Bool},
      PinnedAtom I.obs T b f → PinnedAtom I.obs T b g → ∀ isX : Bool,
      (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD b.val = boolBin isX (f w) (g w)) → False :=
    fun hbc hT hTc _ _ hf hg isX heq => pinnedAtom_bin_ne_highBit hobs (ctx.hpins hbc).1
      (fun h' => ((ctx.hpins hbc).2 _ (hT h')).2 rfl)
      (fun x hx => ((ctx.hpins hbc).2 x (hT hx)).1) hTc hf hg isX heq
  obtain ⟨α, hmiss⟩ : ∃ α : u64 → Bool, ∀ d, missingDigit I.toInvCircuit d →
      (∀ w, d w = α w) ∨ forcedDigit I.toInvCircuit d := by
    by_cases hε : ∃ ε, missingDigit I.toInvCircuit ε ∧ ¬forcedDigit I.toInvCircuit ε
    · obtain ⟨ε, hεD, hεF⟩ := hε
      exact ⟨ε, fun d hd =>
        (missingDigit_pair I.toInvCircuit ctx.hle hd hεD).imp_right fun h' => h'.resolve_right hεF⟩
    · push Not at hε; exact ⟨fun _ => false, fun d hd => Or.inr (hε d hd)⟩
  have hinP' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rP) →
      Obs5MixLeaf I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) (fun w => I.tr w u) := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact .input (.base hu)
    · rcases hmiss _ hu with hu | hu
      exacts [.input (.digit hu), .forced hu]
    · exact absurd (hult ctx.rP rfl) (lt_irrefl _)
    · exact absurd (lt_trans (hult ctx.rQ rfl) ctx.hrPQ) (lt_irrefl _)
    · exact .input (.gate fun w => by rw [hone k hkP hkQ])
  have hinQ' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
      Obs5MixWire I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) ctx.P (fun w => I.tr w u) := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact .leaf (.input (.base hu))
    · rcases hmiss _ hu with hu | hu
      exacts [.leaf (.input (.digit hu)), .leaf (.forced hu)]
    · exact .seed (I.tr_gate_of_output ctx.hoP)
    · exact absurd (hult ctx.rQ rfl) (lt_irrefl _)
    · exact .leaf (.input (.gate fun w => by rw [hone k hkP hkQ]))
  have hclass : ∀ {b c : Fin 64} {T : Finset (Fin 64)} {x : u64 → Bool},
      Obs5Pair ctx b c → PinnedAtom I.obs T b α → PinnedAtom I.obs T b (fun w => I.tr w (.gate r₀)) →
      Obs5MixWire I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) c x → PinnedAtom I.obs T b x := by
    rintro b c T x hbc hα hN' (((hx | hx | hx) | hx) | hx)
    · exact (hx.pinned hbc.left ∅).mono (Finset.empty_subset _)
    · exact pred_of_pointwise hα hx
    · exact pred_of_pointwise hN' hx
    · exact (ctx.hforced hbc hx).mono (Finset.empty_subset _)
    · have hc := (ctx.hpins hbc).2 c (Finset.mem_insert_self _ _)
      exact .seedBit hc.1 hc.2 hx
  by_cases hNα : ∀ w, I.digit w j₀ = α w
  swap
  · have hNU : ∀ {b c : Fin 64}, Obs5Pair ctx b c →
        PinnedAtom I.obs ∅ b (fun w => I.tr w (.gate r₀)) := by
      intro b c hbc
      rcases hδ₀ with hd | ⟨m₀, hm5, hmP, hmQ, hm⟩
      · rcases hmiss _ hd with hd | ⟨S, hS, hSc, hS0⟩
        · exact absurd hd hNα
        · refine ⟨S, false, G₀.isXor, i, by omega,
            fun x hx => (ctx.hpins hbc).2 x (Finset.mem_insert_of_mem (hS hx)), fun w _ hw => ?_⟩
          show I.tr w (.gate r₀) = _
          rw [hN w, show I.digit w j₀ = false from hS0 w hw]
          cases G₀.isXor <;> cases (I.obs w).getLsbD i.val <;> rfl
      · refine .obs_bin_seed hm5 ?_ i G₀.isXor fun w => by rw [hN w, hm w]
        cases hbc <;> assumption
    have hinPU : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rP) →
        (∀ {b c : Fin 64}, Obs5Pair ctx b c →
          PinnedAtom I.obs ∅ b (fun w => I.tr w u)) ∨ ∀ w, I.tr w u = α w := by
      intro u hult
      rcases hinP' u hult with (hu | hu | hu) | hu
      · exact Or.inl fun hbc => hu.pinned hbc.left ∅
      · exact Or.inr hu
      · exact Or.inl fun hbc => pred_of_pointwise (hNU hbc) hu
      · exact Or.inl fun hbc => ctx.hforced hbc hu
    have hαQ : PinnedAtom I.obs (insert ctx.P ∅) ctx.Q α := by
      rcases hinPU _ GP.lhs_lt with hu | hu <;> rcases hinPU _ GP.rhs_lt with hv | hv
      · exact (pinnedGate_ne_highBit hobs ctx.hP5 (hu (.pq)).small
          (hv (.pq)).small GP.isXor hgP).elim
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hu (.qp)) GP.isXor
          fun w _ => by rw [hgP w, hv w, boolBin_comm]
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hv (.qp)) GP.isXor
          fun w _ => by rw [hgP w, hu w]
      · cases hX : GP.isXor
        · exact .seedBit ctx.hP5 ctx.hPQ fun w => by
            have h' := hgP w
            rw [hX, hu w, hv w, boolBin_false, Bool.and_self] at h'
            exact h'.symm
        · exact (not_const_highBit ctx.P false fun w => by
            rw [hgP w, hX, hu w, hv w, boolBin_true, Bool.xor_self]).elim
    have hQin := fun u (hult : ∀ k, u = .gate k → k < ctx.rQ) => hclass (.qp) hαQ
      ((hNU (.qp)).mono (Finset.empty_subset _)) (hinQ' u hult)
    exact hkillT (.qp) (Finset.insert_subset_insert ctx.P (Finset.empty_subset _))
      (by simp) (hQin _ GQ.lhs_lt) (hQin _ GQ.rhs_lt) GQ.isXor fun w _ => hgQ w
  have hNα' : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor ((I.obs w).getLsbD i.val) (α w) :=
    fun w => by rw [hN w, hNα w]
  have hsolve : ∀ {b c : Fin 64} {S : Finset (Fin 64)} {v : u64 → Bool},
      Obs5Pair ctx b c → S ⊆ outputsOf I.c .guess → S.card ≤ 1 →
      ((∀ w, v w = α w) ∨ ∀ w, v w = I.tr w (.gate r₀)) →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → w.getLsbD c.val = v w) →
      PinnedAtom I.obs (insert c S) b α ∧
        PinnedAtom I.obs (insert c S) b (fun w => I.tr w (.gate r₀)) := by
    intro b c S v hbc hS hSc hv hcv
    have hpin : ∀ {w : u64}, (∀ x ∈ insert c S, w.getLsbD x.val = true) →
        (∀ x ∈ S, w.getLsbD x.val = true) ∧ w.getLsbD c.val = true := fun hw =>
      ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw c (Finset.mem_insert_self c S)⟩
    rcases hv with hv | hv
    · have hα1 : ∀ w : u64, (∀ x ∈ insert c S, w.getLsbD x.val = true) → α w = true :=
        fun w hw => by rw [← hv w, ← hcv w (hpin hw).1, (hpin hw).2]
      exact ⟨.of_fn i (fun _ => true) hα1,
        .of_fn i (fun x => boolBin G₀.isXor x true) fun w hw => by rw [hNα' w, hα1 w hw]⟩
    cases hX : G₀.isXor
    · exfalso
      obtain ⟨w, hw, hi0⟩ := hobs.highBits_one_obs_false (insert c S) i
        ((Finset.card_insert_le _ _).trans (by omega))
        fun x hx => ((ctx.hpins hbc).2 x (Finset.insert_subset_insert c hS hx)).1
      have h' := hcv w (hpin hw).1
      rw [(hpin hw).2, hv w, hNα' w, hX, hi0, boolBin_false, Bool.false_and] at h'
      exact Bool.noConfusion h'
    · have hα : ∀ w : u64, (∀ x ∈ insert c S, w.getLsbD x.val = true) →
          α w = !(I.obs w).getLsbD i.val := fun w hw => by
        have h' := hcv w (hpin hw).1
        rw [(hpin hw).2, hv w, hNα' w, hX, boolBin_true] at h'
        exact (by decide : ∀ x a : Bool, true = (x ^^ a) → a = !x) _ _ h'
      exact ⟨.of_fn i (fun x => !x) hα, .of_fn i (fun _ => true) fun w hw => by
        rw [hNα' w, hX, hα w hw, boolBin_true]
        simp⟩
  have hforcedIn : ∀ {b c : Fin 64} {d e : u64 → Bool},
      Obs5Pair ctx b c → forcedDigit I.toInvCircuit d → Obs5MixWire I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) b e →
      ∀ isX : Bool, (∀ w, w.getLsbD c.val = boolBin isX (d w) (e w)) → ∀ {f g : u64 → Bool},
      Obs5MixWire I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) c f → Obs5MixWire I ctx.P ctx.Q α (fun w => I.tr w (.gate r₀)) c g → ∀ isX' : Bool,
      (∀ w, w.getLsbD b.val = boolBin isX' (f w) (g w)) → False := by
    intro b c d e hbc hd he isX heq f g hf hg isX' heq'
    have hcb := hbc.swap
    have hdc := (ctx.hforced hcb hd).small
    obtain ⟨S, hS, hSc, hS0⟩ := hd
    have hce := forcedGate_eq hS0 isX heq
    have hkill : ∀ {v : u64 → Bool}, ((∀ w, v w = α w) ∨ ∀ w, v w = I.tr w (.gate r₀)) →
        (∀ w, e w = v w) → False := fun hv hev => by
      obtain ⟨hα, hN'⟩ := hsolve hbc hS hSc hv fun w hw => (hce w hw).trans (hev w)
      exact hkillT hbc (Finset.insert_subset_insert c hS)
        ((Finset.card_insert_le _ _).trans (by omega)) (hclass hbc hα hN' hf)
        (hclass hbc hα hN' hg) isX' fun w _ => heq' w
    rcases he with ((he | he | he) | he) | he
    · exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc (he.pinned hcb.left ∅).small isX heq
    · exact hkill (v := α) (Or.inl fun _ => rfl) he
    · exact hkill (v := fun w => I.tr w (.gate r₀)) (Or.inr fun _ => rfl) he
    · exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc (ctx.hforced hcb he).small isX heq
    · have hb := (ctx.hpins hcb).2 b (Finset.mem_insert_self _ _)
      exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc
        (PinnedAtom.seedBit hb.1 hb.2 he).small isX heq
  have hP1 := hinP' _ GP.lhs_lt
  have hP2 := hinP' _ GP.rhs_lt
  have hQ1 := hinQ' _ GQ.lhs_lt
  have hQ2 := hinQ' _ GQ.rhs_lt
  by_cases h1 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.lhs)
  · exact hforcedIn (.qp) h1 (.leaf hP2) GP.isXor hgP hQ1 hQ2 GQ.isXor hgQ
  by_cases h2 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.rhs)
  · exact hforcedIn (.qp) h2 (.leaf hP1) GP.isXor
      (fun w => by rw [hgP w, boolBin_comm]) hQ1 hQ2 GQ.isXor hgQ
  by_cases h3 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedIn (.pq) h3 hQ2 GQ.isXor hgQ (.leaf hP1) (.leaf hP2) GP.isXor hgP
  by_cases h4 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedIn (.pq) h4 hQ1 GQ.isXor (fun w => by rw [hgQ w, boolBin_comm])
      (.leaf hP1) (.leaf hP2) GP.isXor hgP
  exact mixFirst_narrow_impossible hobs ctx.hP5 ctx.hQ5 ctx.hPQ G₀.isXor GP.isXor GQ.isXor hNα'
    (hP1.input_of_not_forced h1) (hP2.input_of_not_forced h2) hgP
    (hQ1.wire_of_not_forced h3) (hQ2.wire_of_not_forced h4) hgQ

lemma oneSlack_obs5_ordered_impossible {I : EvenParityInv} (ctx : Obs5Snap I) : False := by
  obtain ⟨r₀, hmin⟩ : ∃ r₀, IsLeast (↑(gatesOf I.c .mix) : Set (Fin I.c.size)) r₀ :=
    ⟨_, (gatesOf I.c .mix).isLeast_min' ⟨ctx.rP, mem_gatesOf.mpr ctx.hPmix⟩⟩
  have hr₀P : r₀ ≤ ctx.rP := hmin.2 (mem_gatesOf.mpr ctx.hPmix)
  obtain ⟨G₀, hG₀l, hG₀r⟩ := earliestMixGate_inputs I.c hmin
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, G₀.rhs = .input (Fin.natAdd 64 j₀) := by
    rcases wire_cases G₀.rhs with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [hp, wireClass_castAdd] at hG₀r; simp at hG₀r
    · exact ⟨j, hj⟩
    · exact absurd (Finset.card_eq_zero.mp ctx.hGg0 ▸ mem_gatesOf.mpr (hk ▸ hG₀r))
        (Finset.notMem_empty k)
  have hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀) :=
    fun w => (G₀.trace_eq (I.env w)).trans (by rw [hj₀]; exact congrArg _ (I.tr_guess w j₀))
  have hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val := by
    by_cases hj : j₀ ∈ guessInIndices I.c
    · exact Or.inr (ctx.hJw j₀ hj)
    · exact Or.inl ⟨j₀, hj, fun _ => rfl⟩
  by_cases hr₀ : r₀ = ctx.rP
  · subst hr₀
    exact oneSlack_obs5_outputFirst ctx G₀ hG₀l hg₀ hδ₀
  · exact oneSlack_obs5_mixFirst ctx (lt_of_le_of_ne hr₀P hr₀) G₀ hG₀l hg₀ hδ₀

lemma oneSlack_obs5_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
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
  · exact oneSlack_obs5_ordered_impossible
      ⟨h, hM57, hSo5, hGg0, P, Q, rP, rQ, hPQ, hoP, hoQ, mem_gatesOf.mp hrP, mem_gatesOf.mp hrQ, hlt⟩
  · exact oneSlack_obs5_ordered_impossible
      ⟨h, hM57, hSo5, hGg0, Q, P, rQ, rP, hPQ.symm, hoQ, hoP, mem_gatesOf.mp hrQ, mem_gatesOf.mp hrP, hlt⟩

lemma oneSlack_impossible_even (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit) :
    False := by
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := I.toInvCircuit.card_outputs_classes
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

theorem evenParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : EvenParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  intro hdec
  obtain ⟨I₀, rfl, hsize, hle⟩ := InvCircuit.exists_of_decoder hdec
  let I : EvenParityInv := ⟨I₀, hobs, hsize, hle⟩
  rcases classify_circuit_even I with h | h | h
  · exact covered_impossible_even I h
  · exact oneSlack_impossible_even I h
  · exact twoSlack_impossible I h

public theorem example_1_1 : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  evenParity_3_2pow58_impossible (decorationObs 1 1) decorationSeed11_empirical_props

/-!
## White-box ARX model of `decorationSeed`

The 3-gate lower bound is currently discharged from tabulated observation
witnesses. The lemmas below open the reference pipeline so those witnesses can
be replaced by algebraic facts about `mix64`, xoroshiro, and the coordinate mix.
-/

/-- For a shift in `[22, 32)`, two doubling stages invert `x ^^^ (x >>> s)`. -/
def unxorshiftRight (s : ℕ) (y : u64) : u64 :=
  let y := y ^^^ (y >>> s)
  y ^^^ (y >>> (2 * s))

lemma unxorshiftRight_xorshiftRight {s : ℕ} (hs : 22 ≤ s) (hs' : s < 32) (x : u64) :
    unxorshiftRight s (xorshiftRight s x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  set y := xorshiftRight s x
  set z := y ^^^ (y >>> s)
  change (z ^^^ (z >>> (2 * s))).getLsbD i = x.getLsbD i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hy (j : ℕ) : y.getLsbD j = (x.getLsbD j ^^ x.getLsbD (s + j)) :=
    xorshiftRight_getLsbD s x j
  have hz (j : ℕ) : z.getLsbD j = (y.getLsbD j ^^ y.getLsbD (s + j)) := by
    simp [z, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hxor : ∀ a b c : Bool, (a ^^ b ^^ (b ^^ c)) = (a ^^ c) := by decide
  have hcancel : ∀ a b : Bool, (a ^^ b ^^ b) = a := by decide
  by_cases hhigh : 64 ≤ s + i
  · have hz_i : z.getLsbD i = x.getLsbD i := by
      simp [hz, hy, BitVec.getLsbD_of_ge x (s + i) hhigh,
        BitVec.getLsbD_of_ge x (s + (s + i)) (by omega)]
    have hz2 : z.getLsbD (2 * s + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hz_i, hz2]
  · by_cases hmid : 64 ≤ 2 * s + i
    · have hz_i : z.getLsbD i = x.getLsbD i := by
        simp [hz, hy, BitVec.getLsbD_of_ge x (s + (s + i)) (by omega), hcancel]
      have hz2 : z.getLsbD (2 * s + i) = false := BitVec.getLsbD_of_ge _ _ hmid
      simp [hz_i, hz2]
    · have hz_i : z.getLsbD i = (x.getLsbD i ^^ x.getLsbD (2 * s + i)) := by
        simp [hz, hy, hxor, show s + (s + i) = 2 * s + i by omega]
      have hz2 : z.getLsbD (2 * s + i) = x.getLsbD (2 * s + i) := by
        simp [hz, hy, BitVec.getLsbD_of_ge x (s + (2 * s + i)) (by omega),
          BitVec.getLsbD_of_ge x (s + (s + (2 * s + i))) (by omega)]
      simp [hz_i, hz2, hcancel]

lemma xorshiftRight_unxorshiftRight {s : ℕ} (hs : 22 ≤ s) (hs' : s < 32) (y : u64) :
    xorshiftRight s (unxorshiftRight s y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  set z := unxorshiftRight s y
  change (z ^^^ (z >>> s)).getLsbD i = y.getLsbD i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hz (j : ℕ) :
      z.getLsbD j =
        ((y.getLsbD j ^^ y.getLsbD (s + j)) ^^
          (y.getLsbD (2 * s + j) ^^ y.getLsbD (s + (2 * s + j)))) := by
    simp [z, unxorshiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hcancel : ∀ a b : Bool, (a ^^ b ^^ b) = a := by decide
  by_cases hhigh : 64 ≤ s + i
  · have hz_i : z.getLsbD i = y.getLsbD i := by
      simp [hz, BitVec.getLsbD_of_ge y (s + i) hhigh,
        BitVec.getLsbD_of_ge y (2 * s + i) (by omega),
        BitVec.getLsbD_of_ge y (s + (2 * s + i)) (by omega)]
    have hz_s : z.getLsbD (s + i) = false := BitVec.getLsbD_of_ge _ _ hhigh
    simp [hz_i, hz_s]
  · by_cases hmid : 64 ≤ 2 * s + i
    · have hz_i : z.getLsbD i = (y.getLsbD i ^^ y.getLsbD (s + i)) := by
        simp [hz, BitVec.getLsbD_of_ge y (2 * s + i) hmid,
          BitVec.getLsbD_of_ge y (s + (2 * s + i)) (by omega)]
      have hz_s : z.getLsbD (s + i) = y.getLsbD (s + i) := by
        simp [hz, BitVec.getLsbD_of_ge y (s + (s + i)) (by omega),
          BitVec.getLsbD_of_ge y (2 * s + (s + i)) (by omega),
          BitVec.getLsbD_of_ge y (s + (2 * s + (s + i))) (by omega)]
      simp [hz_i, hz_s, hcancel]
    · have hz_i : z.getLsbD i =
          (y.getLsbD i ^^ y.getLsbD (s + i) ^^ y.getLsbD (2 * s + i)) := by
        simp [hz, BitVec.getLsbD_of_ge y (s + (2 * s + i)) (by omega)]
      have hz_s : z.getLsbD (s + i) =
          (y.getLsbD (s + i) ^^ y.getLsbD (2 * s + i)) := by
        simp [hz, BitVec.getLsbD_of_ge y (2 * s + (s + i)) (by omega),
          BitVec.getLsbD_of_ge y (s + (2 * s + (s + i))) (by omega),
          show s + (s + i) = 2 * s + i by omega]
      simp [hz_i, hz_s]

def kMix1Inv : u64 := 0x96de1b173f119089#64
def kMix2Inv : u64 := 0x319642b2d24d8ec3#64

lemma kMix1_mul_inv : kMix1 * kMix1Inv = 1#64 := by decide
lemma kMix2_mul_inv : kMix2 * kMix2Inv = 1#64 := by decide
lemma kMix1Inv_mul : kMix1Inv * kMix1 = 1#64 := by
  rw [BitVec.mul_comm, kMix1_mul_inv]
lemma kMix2Inv_mul : kMix2Inv * kMix2 = 1#64 := by
  rw [BitVec.mul_comm, kMix2_mul_inv]

lemma mul_kMix1_leftInverse (x : u64) : x * kMix1 * kMix1Inv = x := by
  rw [BitVec.mul_assoc, kMix1_mul_inv, BitVec.mul_one]
lemma mul_kMix1_rightInverse (x : u64) : x * kMix1Inv * kMix1 = x := by
  rw [BitVec.mul_assoc, kMix1Inv_mul, BitVec.mul_one]
lemma mul_kMix2_leftInverse (x : u64) : x * kMix2 * kMix2Inv = x := by
  rw [BitVec.mul_assoc, kMix2_mul_inv, BitVec.mul_one]
lemma mul_kMix2_rightInverse (x : u64) : x * kMix2Inv * kMix2 = x := by
  rw [BitVec.mul_assoc, kMix2Inv_mul, BitVec.mul_one]

def unmix64 (x : u64) : u64 :=
  let x := unxorshiftRight 31 x
  let x := x * kMix2Inv
  let x := unxorshiftRight 27 x
  let x := x * kMix1Inv
  unxorshiftRight 30 x

lemma unmix64_mix64 (x : u64) : unmix64 (mix64 x) = x := by
  rw [mix64_eq_stages]
  simp only [unmix64]
  rw [unxorshiftRight_xorshiftRight (s := 31) (by decide) (by decide)]
  rw [mul_kMix2_leftInverse]
  rw [unxorshiftRight_xorshiftRight (s := 27) (by decide) (by decide)]
  rw [mul_kMix1_leftInverse]
  exact unxorshiftRight_xorshiftRight (s := 30) (by decide) (by decide) _

lemma mix64_unmix64 (y : u64) : mix64 (unmix64 y) = y := by
  rw [mix64_eq_stages]
  simp only [unmix64]
  rw [xorshiftRight_unxorshiftRight (s := 30) (by decide) (by decide)]
  rw [mul_kMix1_rightInverse]
  rw [xorshiftRight_unxorshiftRight (s := 27) (by decide) (by decide)]
  rw [mul_kMix2_rightInverse]
  exact xorshiftRight_unxorshiftRight (s := 31) (by decide) (by decide) _

/-- SplitMix64 `mix64` is inverted by undoing the two odd multiplies and the three xorshifts. -/
public theorem mix64_bijective : Function.Bijective mix64 :=
  ⟨fun x y h => by
      simpa [unmix64_mix64] using congrArg unmix64 h,
    fun y => ⟨unmix64 y, mix64_unmix64 y⟩⟩

lemma xSetSeed_injective : Function.Injective xSetSeed := by
  intro s t h
  have hlo : mix64 (s ^^^ kSilver) = mix64 (t ^^^ kSilver) := congrArg Prod.fst h
  exact (BitVec.xor_left_inj kSilver).mp (mix64_bijective.1 hlo)

/--
`xSetSeed` lands in a 64-dimensional slice of `u64 × u64`: the high word is the
SplitMix image of the recovered low input plus `kGolden`.
-/
lemma xSetSeed_image (lo hi : u64) :
    (∃ s, xSetSeed s = (lo, hi)) ↔
      ∃ t, mix64 t = lo ∧ hi = mix64 (t + kGolden) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s ^^^ kSilver, congrArg Prod.fst hs, (congrArg Prod.snd hs).symm⟩
  · rintro ⟨t, hlo, hhi⟩
    refine ⟨t ^^^ kSilver, ?_⟩
    simp [xSetSeed, BitVec.xor_assoc, hlo, hhi]

lemma xSetSeed_hi_eq_of_lo {s : u64} :
    (xSetSeed s).2 = mix64 (unmix64 (xSetSeed s).1 + kGolden) := by
  simp [xSetSeed, unmix64_mix64]

/-- The image of `xSetSeed` inside `u64 × u64`. The high word is determined by the low word,
so this subtype is the natural codomain on which seeding is bijective. -/
def XSetSeedImage := { p : u64 × u64 // ∃ s, xSetSeed s = p }

def xSetSeedToImage (s : u64) : XSetSeedImage :=
  ⟨xSetSeed s, ⟨s, rfl⟩⟩

lemma xSetSeedToImage_injective : Function.Injective xSetSeedToImage := by
  intro s t h
  exact xSetSeed_injective (congrArg Subtype.val h)

lemma xSetSeedToImage_surjective : Function.Surjective xSetSeedToImage := by
  intro p
  obtain ⟨s, hs⟩ := p.property
  exact ⟨s, Subtype.ext hs⟩

/-- `xSetSeed` is a bijection from world seeds onto its SplitMix image. The high word
is fixed by the low word, so the codomain is that image subtype. -/
theorem xSetSeed_bijective : Function.Bijective xSetSeedToImage :=
  ⟨xSetSeedToImage_injective, xSetSeedToImage_surjective⟩

/-! Pipeline identities connecting `next64`, `nextLongJ`, and `decorationSeed`. -/


def next64Out (s : u64 × u64) : u64 :=
  rotl (s.1 + s.2) 17 + s.1

def next64State (s : u64 × u64) : u64 × u64 :=
  let h := s.2 ^^^ s.1
  (rotl s.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

lemma next64_run_eq (s : u64 × u64) : next64.run s = (next64Out s, next64State s) := by
  cases s
  simp [next64, next64Out, next64State, StateT.run]
  rfl

lemma next64Out_eq_reg (lo hi : u64) : next64Out (lo, hi) = reg lo hi .o1 := by
  simp [next64Out, reg]

lemma next64State_eq_reg (lo hi : u64) :
    next64State (lo, hi) = (reg lo hi .L, reg lo hi .H) := by
  simp [next64State, reg, BitVec.xor_comm hi lo]

def nextLongJOf (o1 o2 : u64) : u64 :=
  let hi32 := (o1 >>> 32).truncate 32
  let lo32 := (o2 >>> 32).truncate 32
  (hi32.signExtend 64 <<< 32) + lo32.signExtend 64

lemma nextLongJ_run_eq (s : u64 × u64) :
    nextLongJ.run s =
      (nextLongJOf (From2NextLongs s).1 (From2NextLongs s).2,
        next64State (next64State s)) := by
  cases s
  simp [nextLongJ, next64, nextLongJOf, From2NextLongs, next64State, StateT.run]
  rfl

def seedMultipliersOf (s : u64 × u64) : u64 × u64 :=
  let o12 := From2NextLongs s
  let s1 := next64State (next64State s)
  let o34 := From2NextLongs s1
  (nextLongJOf o12.1 o12.2 ||| 1, nextLongJOf o34.1 o34.2 ||| 1)

lemma twoNextLongJ_eq_bind :
    (do
      let a := (← nextLongJ) ||| 1
      let b := (← nextLongJ) ||| 1
      return (a, b)
    ) = (nextLongJ >>= fun o1 => nextLongJ >>= fun o2 => pure (o1 ||| 1, o2 ||| 1)) :=
  rfl

lemma twoNextLongJ_run' (s : u64 × u64) :
    (do
      let a := (← nextLongJ) ||| 1
      let b := (← nextLongJ) ||| 1
      return (a, b)
    ).run' s = seedMultipliersOf s := by
  rw [twoNextLongJ_eq_bind]
  simp only [StateT.run']
  change ((nextLongJ >>= fun o1 =>
      nextLongJ >>= fun o2 => pure (o1 ||| 1, o2 ||| 1)).run s).1 = _
  rw [StateT.run_bind, nextLongJ_run_eq]
  simp only [bind, pure]
  erw [StateT.run_bind, nextLongJ_run_eq]
  simp [seedMultipliersOf, StateT.pure, StateT.run, bind, pure]

def seedMultipliers (w : u64) : u64 × u64 :=
  seedMultipliersOf (xSetSeed w)

lemma seedMultipliers_eq_reference (w : u64) :
    seedMultipliers w =
      (do
        let a := (← nextLongJ) ||| 1
        let b := (← nextLongJ) ||| 1
        return (a, b)
      ).run' (xSetSeed w) :=
  (twoNextLongJ_run' (xSetSeed w)).symm

lemma seedMultipliers_eq_shift (w : u64) :
    seedMultipliers w = seedMultipliersShift w := by
  rw [seedMultipliers_eq_reference, xSetSeed_eq_shift, twoNextLongJ_run'_shift]
  simp [seedMultipliersShift]

lemma decorationSeed_eq_multipliers (w chunkX chunkZ : u64) :
    decorationSeed w chunkX chunkZ =
      (16 * chunkX * (seedMultipliers w).1 + 16 * chunkZ * (seedMultipliers w).2) ^^^ w := by
  unfold decorationSeed
  rw [← seedMultipliers_eq_reference]

/-! One xoroshiro step as an ARX system. -/

inductive XoroStepReg
  | lo | hi | t | L | H | c0 | s1 | c1 | o1

def XoroStepReg.idx : XoroStepReg → Nat
  | .lo => 0 | .hi => 1 | .t => 2 | .L => 3 | .H => 4
  | .c0 => 5 | .s1 => 6 | .c1 => 7 | .o1 => 8

def XoroStepReg.ofIdx : Nat → XoroStepReg
  | 0 => .lo | 1 => .hi | 2 => .t | 3 => .L | 4 => .H
  | 5 => .c0 | 6 => .s1 | 7 => .c1 | _ => .o1

lemma XoroStepReg.ofIdx_idx (r : XoroStepReg) : XoroStepReg.ofIdx r.idx = r := by
  cases r <;> rfl

lemma XoroStepReg.idx_lt (r : XoroStepReg) : r.idx < 9 := by
  cases r <;> decide

def XoroStepReg.wire (r : XoroStepReg) (i : Fin 64) : Fin 576 :=
  ⟨r.idx * 64 + i.val, by have := r.idx_lt; have := i.isLt; omega⟩

def xoroStepReg (lo hi : u64) : XoroStepReg → u64
  | .lo => lo
  | .hi => hi
  | .t => lo ^^^ hi
  | .L => rotl lo 49 ^^^ (lo ^^^ hi) ^^^ ((lo ^^^ hi) <<< 21)
  | .H => rotl (lo ^^^ hi) 28
  | .c0 => carry lo hi
  | .s1 => lo + hi
  | .c1 => carry (rotl (lo + hi) 17) lo
  | .o1 => rotl (lo + hi) 17 + lo

def packXoroStepBasis (lo hi : u64) : BitVec 256 :=
  carry (rotl (lo + hi) 17) lo ++ (carry lo hi ++ (hi ++ lo))

def xoroStepWordRows (r : XoroStepReg) : Nat → BitVec 256 :=
  let lo := basisRow 0
  let hi := basisRow 1
  let c0 := basisRow 2
  let c1 := basisRow 3
  let t := xorRow lo hi
  let L := xorRow (xorRow (rotlRow lo 49) t) (shlRow t 21)
  let H := rotlRow t 28
  let s1 := addRow lo hi c0
  match r with
  | .lo => lo | .hi => hi | .t => t | .L => L | .H => H
  | .c0 => c0 | .s1 => s1 | .c1 => c1
  | .o1 => addRow (rotlRow s1 17) lo c1

def xoroStepIndices (r : XoroStepReg) : List (Fin 576) :=
  (List.finRange 64).map r.wire

def carryChainWires {nRows : Nat}
    (dst x y : Fin 64 → Fin nRows) : List (CarryRel nRows) :=
  .carry2 (dst 0) (x 0) (y 0) ::
    (List.finRange 63).map fun k =>
      let k1 : Fin 64 := ⟨k.val + 1, by omega⟩
      let k0 : Fin 64 := ⟨k.val, by omega⟩
      .carry3 (dst k1) (x k1) (y k1) (dst k0)

def xoroStepSystem : ArxGf2System 576 256 where
  rows := Vector.ofFn fun (idx : Fin 576) =>
    xoroStepWordRows (XoroStepReg.ofIdx (idx.val / 64)) (idx.val % 64)
  carries :=
    carryChainWires (XoroStepReg.wire .c0) (XoroStepReg.wire .lo) (XoroStepReg.wire .hi) ++
    carryChainWires (XoroStepReg.wire .c1)
      (fun i => XoroStepReg.wire .s1 ⟨(i.val + 47) % 64, Nat.mod_lt _ (by decide)⟩)
      (XoroStepReg.wire .lo)
  obs := xoroStepIndices .o1
  targets := xoroStepIndices .L ++ xoroStepIndices .H

/-- Successor carry bits are the majority of the two addend bits and the previous carry. -/
lemma carrySucc_eq_carry3 (x y : BitVec 64) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      majCarry (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x y false) := by
  simp only [BitVec.carry_succ, Bool.atLeastTwo, majCarry]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

lemma getLsbD_carry (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (carry x y).getLsbD i = BitVec.carry (i + 1) x y false := by
  simp only [carry, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
             BitVec.getLsbD_add hi, carrySucc_eq_carry3, majCarry]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

lemma getLsbD_carry_zero (x y : BitVec 64) :
    (carry x y).getLsbD 0 = (x.getLsbD 0 && y.getLsbD 0) := by
  rw [getLsbD_carry x y 0 (by decide), carrySucc_eq_carry3, BitVec.carry_zero]
  simp [majCarry]

lemma getLsbD_carry_succ (x y : BitVec 64) (k : Nat) (hk : k + 1 < 64) :
    (carry x y).getLsbD (k + 1) =
      majCarry (x.getLsbD (k + 1)) (y.getLsbD (k + 1)) ((carry x y).getLsbD k) := by
  rw [getLsbD_carry x y (k + 1) hk, getLsbD_carry x y k (by omega), carrySucc_eq_carry3]

lemma getLsbD_rotl (x : BitVec 64) (k i : Nat) (hi : i < 64) (hk : k < 64 := by decide) :
    (rotl x k).getLsbD i = x.getLsbD ((i + (64 - k)) % 64) := by
  have hrot : rotl x k = x.rotateLeft k := by
    rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hk]; rfl
  rw [hrot, BitVec.getLsbD_rotateLeft_of_le hk]
  by_cases hlt : i < k
  · simp [hlt, show (i + (64 - k)) % 64 = 64 - k + i by omega]
  · simp [hlt, hi, show (i + (64 - k)) % 64 = i - k by omega]

def RepresentsN {n : Nat} (B : BitVec n) (f : Nat → BitVec n) (x : u64) : Prop :=
  ∀ i < 64, gf2InnerProduct (f i) B = x.getLsbD i

lemma RepresentsN.xor {n : Nat} {B : BitVec n} {f g : Nat → BitVec n} {x y : u64}
    (hf : RepresentsN B f x) (hg : RepresentsN B g y) :
    RepresentsN B (xorRow f g) (x ^^^ y) := fun i hi => by
  rw [xorRow, gf2Dot_xor, hf i hi, hg i hi, BitVec.getLsbD_xor]

lemma RepresentsN.rotl {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (hf : RepresentsN B f x) (k : Nat) (hk : k < 64 := by decide) :
    RepresentsN B (rotlRow f k) (rotl x k) := fun i hi => by
  rw [rotlRow, getLsbD_rotl x k i hi hk, hf _ (Nat.mod_lt _ (by decide))]

lemma RepresentsN.shl {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (hf : RepresentsN B f x) (k : Nat) :
    RepresentsN B (shlRow f k) (x <<< k) := fun i hi => by
  simp only [shlRow, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  split
  · rw [hf (i - k) (by omega)]
    simp [show ¬ i < k by omega]
  · rw [gf2Dot_zero]
    simp [show i < k by omega]

lemma RepresentsN.add {n : Nat} {B : BitVec n} {fx fy fc : Nat → BitVec n} {x y : u64}
    (hx : RepresentsN B fx x) (hy : RepresentsN B fy y) (hc : RepresentsN B fc (carry x y)) :
    RepresentsN B (addRow fx fy fc) (x + y) := fun i hi => by
  rw [addRow, gf2Dot_xor, gf2Dot_xor, hx i hi, hy i hi, BitVec.getLsbD_add hi]
  cases i with
  | zero => simp [gf2Dot_zero, BitVec.carry_zero]
  | succ k =>
    simp only [beq_iff_eq, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hc k (by omega), getLsbD_carry x y k (by omega)]
    cases x.getLsbD (k + 1) <;> cases y.getLsbD (k + 1) <;>
      cases BitVec.carry (k + 1) x y false <;> rfl

def xoroStepBasisReg : Fin 4 → XoroStepReg
  | 0 => .lo | 1 => .hi | 2 => .c0 | _ => .c1

lemma represents_xoroStep_basis (lo hi : u64) (b : Fin 4) :
    RepresentsN (packXoroStepBasis lo hi) (basisRow b)
      (xoroStepReg lo hi (xoroStepBasisReg b)) := by
  intro j hj
  rw [basisRow]
  change gf2InnerProduct (BitVec.twoPow 256 (b.val * 64 + j)) _ = _
  rw [gf2Dot_unit _ ⟨b.val * 64 + j, by omega⟩]
  match b with
  | 0 | 1 | 2 | 3 =>
    simp only [packXoroStepBasis, xoroStepBasisReg, xoroStepReg, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)

lemma represents_xoroStepWordRows (lo hi : u64) (r : XoroStepReg) :
    RepresentsN (packXoroStepBasis lo hi) (xoroStepWordRows r) (xoroStepReg lo hi r) := by
  have hlo := represents_xoroStep_basis lo hi 0
  have hhi := represents_xoroStep_basis lo hi 1
  have ht := hlo.xor hhi
  have hL := ((hlo.rotl 49).xor ht).xor (ht.shl 21)
  have hH := ht.rotl 28
  have hs1 := hlo.add hhi (represents_xoroStep_basis lo hi 2)
  cases r with
  | lo => exact hlo
  | hi => exact hhi
  | t => exact ht
  | L => exact hL
  | H => exact hH
  | c0 => exact represents_xoroStep_basis lo hi 2
  | s1 => exact hs1
  | c1 => exact represents_xoroStep_basis lo hi 3
  | o1 => exact (hs1.rotl 17).add hlo (represents_xoroStep_basis lo hi 3)

lemma evalRow_xoroStep (lo hi : u64) (r : XoroStepReg) (i : Fin 64) :
    xoroStepSystem.evalRow (packXoroStepBasis lo hi) (r.wire i) =
      (xoroStepReg lo hi r).getLsbD i.val := by
  have hrep := represents_xoroStepWordRows lo hi r
  have hdiv : (r.wire i).val / 64 = r.idx := by have := i.isLt; simp [XoroStepReg.wire]; omega
  have hmod : (r.wire i).val % 64 = i.val := by have := i.isLt; simp [XoroStepReg.wire]
  have hrow : xoroStepSystem.row (r.wire i) = xoroStepWordRows r i.val := by
    change (Vector.ofFn fun (idx : Fin 576) =>
      xoroStepWordRows (XoroStepReg.ofIdx (idx.val / 64)) (idx.val % 64))[(r.wire i).val]'((r.wire i).isLt) = _
    rw [Vector.getElem_ofFn]
    dsimp only
    rw [hdiv, hmod, XoroStepReg.ofIdx_idx]
  rw [ArxGf2System.evalRow, hrow]
  exact hrep i.val i.isLt

lemma xoroStep_c0 (lo hi : u64) :
    xoroStepReg lo hi .c0 = carry (xoroStepReg lo hi .lo) (xoroStepReg lo hi .hi) :=
  rfl

lemma xoroStep_c1 (lo hi : u64) :
    xoroStepReg lo hi .c1 =
      carry (rotl (xoroStepReg lo hi .s1) 17) (xoroStepReg lo hi .lo) :=
  rfl

lemma carryChainWires_ok {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    (basis : BitVec nCols) (dst x y : Fin 64 → Fin nRows) (xv yv : u64)
    (hx : ∀ i : Fin 64, sys.evalRow basis (x i) = xv.getLsbD i.val)
    (hy : ∀ i : Fin 64, sys.evalRow basis (y i) = yv.getLsbD i.val)
    (hc : ∀ i : Fin 64, sys.evalRow basis (dst i) = (carry xv yv).getLsbD i.val)
    {rel : CarryRel nRows} (hrel : rel ∈ carryChainWires dst x y) :
    rel.holds (sys.evalRow basis) := by
  simp only [carryChainWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hrel
  rcases hrel with rfl | ⟨k, rfl⟩
  · dsimp only [CarryRel.holds]
    rw [hc 0, hx 0, hy 0]
    exact getLsbD_carry_zero xv yv
  · dsimp only [CarryRel.holds]
    rw [hc ⟨k.val + 1, by omega⟩, hc ⟨k.val, by omega⟩,
      hx ⟨k.val + 1, by omega⟩, hy ⟨k.val + 1, by omega⟩]
    exact getLsbD_carry_succ xv yv k.val (by omega)

lemma xoroStep_carries_ok (lo hi : u64) {rel : CarryRel 576}
    (hrel : rel ∈ xoroStepSystem.carries) :
    rel.holds (xoroStepSystem.evalRow (packXoroStepBasis lo hi)) := by
  simp only [xoroStepSystem, List.mem_append] at hrel
  rcases hrel with h | h
  · refine carryChainWires_ok xoroStepSystem _ _ _ _ lo hi ?_ ?_ ?_ h
    · intro i; exact evalRow_xoroStep lo hi .lo i
    · intro i; exact evalRow_xoroStep lo hi .hi i
    · intro i; exact evalRow_xoroStep lo hi .c0 i
  · refine carryChainWires_ok xoroStepSystem _ _ _ _
      (rotl (lo + hi) 17) lo ?_ ?_ ?_ h
    · intro i
      have := evalRow_xoroStep lo hi .s1 ⟨(i.val + 47) % 64, Nat.mod_lt _ (by decide)⟩
      refine this.trans ?_
      exact (getLsbD_rotl (lo + hi) 17 i.val i.isLt).symm
    · intro i; exact evalRow_xoroStep lo hi .lo i
    · intro i; exact evalRow_xoroStep lo hi .c1 i

lemma xoroStepReg_o1_eq_next64Out (lo hi : u64) :
    xoroStepReg lo hi .o1 = next64Out (lo, hi) :=
  rfl

lemma xoroStepReg_LH_eq_next64State (lo hi : u64) :
    (xoroStepReg lo hi .L, xoroStepReg lo hi .H) = next64State (lo, hi) := by
  simp [xoroStepReg, next64State, BitVec.xor_comm lo hi]

/-! Four xoroshiro steps, chaining the one-step rows. -/

def xoroFourState (s : u64 × u64) : Nat → u64 × u64
  | 0 => s
  | n + 1 => next64State (xoroFourState s n)

lemma xoroFourState_succ (s : u64 × u64) (n : Nat) :
    xoroFourState s (n + 1) = next64State (xoroFourState s n) :=
  rfl

def packStepCarries (lo hi : u64) : BitVec 128 :=
  carry (rotl (lo + hi) 17) lo ++ carry lo hi

def packXoroFourBasis (lo hi : u64) : BitVec 640 :=
  let s0 := (lo, hi)
  let s1 := xoroFourState s0 1
  let s2 := xoroFourState s0 2
  let s3 := xoroFourState s0 3
  packStepCarries s3.1 s3.2 ++
    (packStepCarries s2.1 s2.2 ++
      (packStepCarries s1.1 s1.2 ++
        (packStepCarries s0.1 s0.2 ++ (hi ++ lo))))

def xoroFourWordRows : Nat → XoroStepReg → Nat → BitVec 640
  | 0, r, i =>
    let lo := basisRow (n := 640) 0
    let hi := basisRow 1
    let c0 := basisRow 2
    let c1 := basisRow 3
    let t := xorRow lo hi
    let L := xorRow (xorRow (rotlRow lo 49) t) (shlRow t 21)
    let H := rotlRow t 28
    let s1 := addRow lo hi c0
    match r with
    | .lo => lo i | .hi => hi i | .t => t i | .L => L i | .H => H i
    | .c0 => c0 i | .s1 => s1 i | .c1 => c1 i
    | .o1 => addRow (rotlRow s1 17) lo c1 i
  | step + 1, .lo, i => xoroFourWordRows step .L i
  | step + 1, .hi, i => xoroFourWordRows step .H i
  | step + 1, r, i =>
    let lo := xoroFourWordRows step .L
    let hi := xoroFourWordRows step .H
    let c0 := basisRow (n := 640) (2 + 2 * (step + 1))
    let c1 := basisRow (3 + 2 * (step + 1))
    let t := xorRow lo hi
    let L := xorRow (xorRow (rotlRow lo 49) t) (shlRow t 21)
    let H := rotlRow t 28
    let s1 := addRow lo hi c0
    match r with
    | .lo => lo i | .hi => hi i | .t => t i | .L => L i | .H => H i
    | .c0 => c0 i | .s1 => s1 i | .c1 => c1 i
    | .o1 => addRow (rotlRow s1 17) lo c1 i

def xoroFourReg (lo hi : u64) (step : Nat) (r : XoroStepReg) : u64 :=
  let s := xoroFourState (lo, hi) step
  xoroStepReg s.1 s.2 r

def xoroFourWire (step : Nat) (hstep : step < 4) (r : XoroStepReg) (i : Fin 64) : Fin 2304 :=
  ⟨(step * 9 + r.idx) * 64 + i.val, by
    have := r.idx_lt; have := i.isLt; omega⟩

def xoroFourStepOf (idx : Fin 2304) : Nat := idx.val / 576
def xoroFourRegOf (idx : Fin 2304) : XoroStepReg :=
  XoroStepReg.ofIdx ((idx.val / 64) % 9)

lemma xoroFourStepOf_wire (step : Nat) (hstep : step < 4) (r : XoroStepReg) (i : Fin 64) :
    xoroFourStepOf (xoroFourWire step hstep r i) = step := by
  have := r.idx_lt; have := i.isLt
  simp [xoroFourStepOf, xoroFourWire]
  omega

lemma xoroFourRegOf_wire (step : Nat) (hstep : step < 4) (r : XoroStepReg) (i : Fin 64) :
    xoroFourRegOf (xoroFourWire step hstep r i) = r := by
  have hr := r.idx_lt
  have hi := i.isLt
  have hdiv : ((step * 9 + r.idx) * 64 + i.val) / 64 = step * 9 + r.idx := by omega
  have hmod : (step * 9 + r.idx) % 9 = r.idx := by omega
  simp [xoroFourRegOf, xoroFourWire, hdiv, hmod, XoroStepReg.ofIdx_idx]

lemma xoroFourBitOf_wire (step : Nat) (hstep : step < 4) (r : XoroStepReg) (i : Fin 64) :
    (xoroFourWire step hstep r i).val % 64 = i.val := by
  have hr := r.idx_lt
  have hi := i.isLt
  simp [xoroFourWire]

def xoroFourIndices (step : Nat) (hstep : step < 4) (r : XoroStepReg) : List (Fin 2304) :=
  (List.finRange 64).map (xoroFourWire step hstep r)

def xoroFourCarries : List (CarryRel 2304) :=
  (List.finRange 4).flatMap fun step =>
    let hstep := step.isLt
    carryChainWires (xoroFourWire step.val hstep .c0)
        (xoroFourWire step.val hstep .lo) (xoroFourWire step.val hstep .hi) ++
      carryChainWires (xoroFourWire step.val hstep .c1)
        (fun i => xoroFourWire step.val hstep .s1
          ⟨(i.val + 47) % 64, Nat.mod_lt _ (by decide)⟩)
        (xoroFourWire step.val hstep .lo)

def xoroFourSystem : ArxGf2System 2304 640 where
  rows := Vector.ofFn fun (idx : Fin 2304) =>
    xoroFourWordRows (xoroFourStepOf idx) (xoroFourRegOf idx) (idx.val % 64)
  carries := xoroFourCarries
  obs :=
    xoroFourIndices 0 (by decide) .o1 ++ xoroFourIndices 1 (by decide) .o1 ++
      xoroFourIndices 2 (by decide) .o1 ++ xoroFourIndices 3 (by decide) .o1
  targets :=
    xoroFourIndices 3 (by decide) .L ++ xoroFourIndices 3 (by decide) .H

def xoroFourBasisWord (lo hi : u64) : Fin 10 → u64
  | 0 => lo
  | 1 => hi
  | 2 => carry lo hi
  | 3 => carry (rotl (lo + hi) 17) lo
  | 4 => let s := xoroFourState (lo, hi) 1; carry s.1 s.2
  | 5 => let s := xoroFourState (lo, hi) 1; carry (rotl (s.1 + s.2) 17) s.1
  | 6 => let s := xoroFourState (lo, hi) 2; carry s.1 s.2
  | 7 => let s := xoroFourState (lo, hi) 2; carry (rotl (s.1 + s.2) 17) s.1
  | 8 => let s := xoroFourState (lo, hi) 3; carry s.1 s.2
  | _ => let s := xoroFourState (lo, hi) 3; carry (rotl (s.1 + s.2) 17) s.1

lemma packXoroFour_getLsbD (lo hi : u64) (b : Fin 10) (j : Nat) (hj : j < 64) :
    (packXoroFourBasis lo hi).getLsbD (b.val * 64 + j) =
      (xoroFourBasisWord lo hi b).getLsbD j := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp only [packXoroFourBasis, packStepCarries, xoroFourBasisWord, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)

lemma represents_xoroFour_basis (lo hi : u64) (b : Fin 10) :
    RepresentsN (packXoroFourBasis lo hi) (basisRow b) (xoroFourBasisWord lo hi b) := by
  intro j hj
  rw [basisRow]
  change gf2InnerProduct (BitVec.twoPow 640 (b.val * 64 + j)) _ = _
  rw [gf2Dot_unit _ ⟨b.val * 64 + j, by omega⟩]
  exact packXoroFour_getLsbD lo hi b j hj

lemma xoroFourReg_lo_succ (lo hi : u64) (step : Nat) :
    xoroFourReg lo hi (step + 1) .lo = xoroFourReg lo hi step .L := by
  simp [xoroFourReg, xoroFourState, xoroStepReg, next64State, BitVec.xor_comm]

lemma xoroFourReg_hi_succ (lo hi : u64) (step : Nat) :
    xoroFourReg lo hi (step + 1) .hi = xoroFourReg lo hi step .H := by
  simp [xoroFourReg, xoroFourState, xoroStepReg, next64State, BitVec.xor_comm]

lemma xoroFour_c0_basis (lo hi : u64) (step : Nat) (hstep : step < 4) :
    xoroFourBasisWord lo hi ⟨2 + 2 * step, by omega⟩ =
      carry (xoroFourState (lo, hi) step).1 (xoroFourState (lo, hi) step).2 := by
  match step, hstep with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [xoroFourBasisWord, xoroFourState]

lemma xoroFour_c1_basis (lo hi : u64) (step : Nat) (hstep : step < 4) :
    xoroFourBasisWord lo hi ⟨3 + 2 * step, by omega⟩ =
      let s := xoroFourState (lo, hi) step
      carry (rotl (s.1 + s.2) 17) s.1 := by
  match step, hstep with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [xoroFourBasisWord, xoroFourState]

lemma represents_xoroFourWordRows (lo hi : u64) (step : Nat) (hstep : step < 4)
    (r : XoroStepReg) :
    RepresentsN (packXoroFourBasis lo hi) (xoroFourWordRows step r)
      (xoroFourReg lo hi step r) := by
  induction step generalizing r with
  | zero =>
    have hlo := represents_xoroFour_basis lo hi 0
    have hhi := represents_xoroFour_basis lo hi 1
    have hc0 := represents_xoroFour_basis lo hi 2
    have hc1 := represents_xoroFour_basis lo hi 3
    simp only [xoroFourBasisWord] at hlo hhi hc0 hc1
    have ht := hlo.xor hhi
    have hL := ((hlo.rotl 49).xor ht).xor (ht.shl 21)
    have hH := ht.rotl 28
    have hs1 := hlo.add hhi hc0
    cases r with
    | lo => exact hlo
    | hi => exact hhi
    | t => exact ht
    | L => exact hL
    | H => exact hH
    | c0 => exact hc0
    | s1 => exact hs1
    | c1 => exact hc1
    | o1 => exact (hs1.rotl 17).add hlo hc1
  | succ step ih =>
    have hstep' : step < 4 := Nat.lt_of_succ_lt hstep
    have hlo : RepresentsN (packXoroFourBasis lo hi) (xoroFourWordRows (step + 1) .lo)
        (xoroFourReg lo hi (step + 1) .lo) := by
      change RepresentsN (packXoroFourBasis lo hi) (xoroFourWordRows step .L)
        (xoroFourReg lo hi (step + 1) .lo)
      rw [xoroFourReg_lo_succ]
      exact ih hstep' .L
    have hhi : RepresentsN (packXoroFourBasis lo hi) (xoroFourWordRows (step + 1) .hi)
        (xoroFourReg lo hi (step + 1) .hi) := by
      change RepresentsN (packXoroFourBasis lo hi) (xoroFourWordRows step .H)
        (xoroFourReg lo hi (step + 1) .hi)
      rw [xoroFourReg_hi_succ]
      exact ih hstep' .H
    have hc0 : RepresentsN (packXoroFourBasis lo hi)
        (basisRow (n := 640) (2 + 2 * (step + 1)))
        (carry (xoroFourState (lo, hi) (step + 1)).1
          (xoroFourState (lo, hi) (step + 1)).2) := by
      have := represents_xoroFour_basis lo hi ⟨2 + 2 * (step + 1), by omega⟩
      rwa [xoroFour_c0_basis lo hi (step + 1) hstep] at this
    have hc1 : RepresentsN (packXoroFourBasis lo hi)
        (basisRow (n := 640) (3 + 2 * (step + 1)))
        (let s := xoroFourState (lo, hi) (step + 1)
         carry (rotl (s.1 + s.2) 17) s.1) := by
      have := represents_xoroFour_basis lo hi ⟨3 + 2 * (step + 1), by omega⟩
      rwa [xoroFour_c1_basis lo hi (step + 1) hstep] at this
    have ht := hlo.xor hhi
    have hL := ((hlo.rotl 49).xor ht).xor (ht.shl 21)
    have hH := ht.rotl 28
    have hs1 := hlo.add hhi hc0
    cases r with
    | lo => exact hlo
    | hi => exact hhi
    | t => exact ht
    | L => exact hL
    | H => exact hH
    | c0 => exact hc0
    | s1 => exact hs1
    | c1 => exact hc1
    | o1 => exact (hs1.rotl 17).add hlo hc1

lemma evalRow_xoroFour (lo hi : u64) (step : Nat) (hstep : step < 4)
    (r : XoroStepReg) (i : Fin 64) :
    xoroFourSystem.evalRow (packXoroFourBasis lo hi) (xoroFourWire step hstep r i) =
      (xoroFourReg lo hi step r).getLsbD i.val := by
  have hrep := represents_xoroFourWordRows lo hi step hstep r
  have hrow : xoroFourSystem.row (xoroFourWire step hstep r i) =
      xoroFourWordRows step r i.val := by
    change (Vector.ofFn fun (idx : Fin 2304) =>
      xoroFourWordRows (xoroFourStepOf idx) (xoroFourRegOf idx) (idx.val % 64))[
        (xoroFourWire step hstep r i).val]'((xoroFourWire step hstep r i).isLt) = _
    rw [Vector.getElem_ofFn]
    dsimp only
    rw [xoroFourStepOf_wire, xoroFourRegOf_wire, xoroFourBitOf_wire]
  rw [ArxGf2System.evalRow, hrow]
  exact hrep i.val i.isLt

lemma xoroFourReg_o1 (lo hi : u64) (step : Nat) :
    xoroFourReg lo hi step .o1 = next64Out (xoroFourState (lo, hi) step) :=
  rfl

lemma xoroFour_carries_ok (lo hi : u64) {rel : CarryRel 2304}
    (hrel : rel ∈ xoroFourSystem.carries) :
    rel.holds (xoroFourSystem.evalRow (packXoroFourBasis lo hi)) := by
  simp only [xoroFourSystem, xoroFourCarries, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_append] at hrel
  obtain ⟨step, hrel⟩ := hrel
  let s := xoroFourState (lo, hi) step.val
  rcases hrel with h | h
  · refine carryChainWires_ok xoroFourSystem _ _ _ _ s.1 s.2 ?_ ?_ ?_ h
    · intro i; exact evalRow_xoroFour lo hi step.val step.isLt .lo i
    · intro i; exact evalRow_xoroFour lo hi step.val step.isLt .hi i
    · intro i; exact evalRow_xoroFour lo hi step.val step.isLt .c0 i
  · refine carryChainWires_ok xoroFourSystem _ _ _ _
      (rotl (s.1 + s.2) 17) s.1 ?_ ?_ ?_ h
    · intro i
      have := evalRow_xoroFour lo hi step.val step.isLt .s1
        ⟨(i.val + 47) % 64, Nat.mod_lt _ (by decide)⟩
      refine this.trans ?_
      exact (getLsbD_rotl (s.1 + s.2) 17 i.val i.isLt).symm
    · intro i; exact evalRow_xoroFour lo hi step.val step.isLt .lo i
    · intro i; exact evalRow_xoroFour lo hi step.val step.isLt .c1 i

/-! `nextLongJ` from two xoroshiro outputs. -/

lemma signExtend32_shift32_getLsbD (o : u64) (i : Nat) (hi : i < 64) :
    ((((o >>> 32).truncate 32).signExtend 64) <<< 32).getLsbD i =
      if i < 32 then false else o.getLsbD i := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · have hi32 : i - 32 < 32 := by omega
    simp only [decide_eq_false h, Bool.not_false, Bool.true_and, ite_eq_right h,
      BitVec.getLsbD_signExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, show i - 32 < 64 by omega, hi32, decide_true,
      show 32 + (i - 32) = i by omega, ↓reduceIte]

lemma signExtend32_getLsbD (o : u64) (i : Nat) (hi : i < 64) :
    (((o >>> 32).truncate 32).signExtend 64).getLsbD i =
      o.getLsbD (32 + min i 31) := by
  simp only [BitVec.getLsbD_signExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h, show min i 31 = i by omega]
  · simp [h, BitVec.msb_eq_getLsbD_last, show min i 31 = 31 by omega]

def nextLongJCarry (o1 o2 : u64) : u64 :=
  carry ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32)
    (((o2 >>> 32).truncate 32).signExtend 64)

lemma nextLongJOf_eq_add (o1 o2 : u64) :
    nextLongJOf o1 o2 =
      ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32) +
        (((o2 >>> 32).truncate 32).signExtend 64) :=
  rfl

def packNextLongJBasis (o1 o2 : u64) : BitVec 192 :=
  nextLongJCarry o1 o2 ++ (o2 ++ o1)

def nextLongJARow (i : Nat) : BitVec 192 :=
  if i < 32 then 0 else basisRow (n := 192) 0 i

def nextLongJBRow (i : Nat) : BitVec 192 :=
  basisRow (n := 192) 1 (32 + min i 31)

def nextLongJWordRows : Nat → Nat → BitVec 192
  | 0, i => nextLongJARow i
  | 1, i => nextLongJBRow i
  | 2, i => basisRow 2 i
  | _, i => addRow nextLongJARow nextLongJBRow (basisRow 2) i

def nextLongJWire (reg : Fin 4) (i : Fin 64) : Fin 256 :=
  ⟨reg.val * 64 + i.val, by have := reg.isLt; have := i.isLt; omega⟩

def nextLongJSystem : ArxGf2System 256 192 where
  rows := Vector.ofFn fun (idx : Fin 256) =>
    nextLongJWordRows (idx.val / 64) (idx.val % 64)
  carries :=
    carryChainWires (nextLongJWire 2) (nextLongJWire 0) (nextLongJWire 1)
  obs := (List.finRange 64).map (nextLongJWire 3)
  targets := (List.finRange 64).map (nextLongJWire 3)

lemma packNextLongJ_getLsbD (o1 o2 : u64) (b : Fin 3) (j : Nat) (hj : j < 64) :
    (packNextLongJBasis o1 o2).getLsbD (b.val * 64 + j) =
      (match b with | 0 => o1 | 1 => o2 | _ => nextLongJCarry o1 o2).getLsbD j := by
  match b with
  | 0 | 1 | 2 =>
    simp only [packNextLongJBasis, BitVec.getLsbD_append]
    repeat (split <;> try omega)
    exact congrArg _ (by omega)

lemma represents_nextLongJ_basis (o1 o2 : u64) (b : Fin 3) :
    RepresentsN (packNextLongJBasis o1 o2) (basisRow b)
      (match b with | 0 => o1 | 1 => o2 | _ => nextLongJCarry o1 o2) := by
  intro j hj
  rw [basisRow]
  change gf2InnerProduct (BitVec.twoPow 192 (b.val * 64 + j)) _ = _
  rw [gf2Dot_unit _ ⟨b.val * 64 + j, by omega⟩]
  exact packNextLongJ_getLsbD o1 o2 b j hj

lemma represents_nextLongJA (o1 o2 : u64) :
    RepresentsN (packNextLongJBasis o1 o2) nextLongJARow
      ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32) := by
  intro i hi
  by_cases h : i < 32
  · simp [nextLongJARow, h, gf2Dot_zero, signExtend32_shift32_getLsbD o1 i hi]
  · have hbasis := represents_nextLongJ_basis o1 o2 0 i hi
    simp only [nextLongJARow, h, ↓reduceIte] at hbasis ⊢
    refine hbasis.trans ?_
    rw [signExtend32_shift32_getLsbD o1 i hi, ite_eq_right h]

lemma represents_nextLongJB (o1 o2 : u64) :
    RepresentsN (packNextLongJBasis o1 o2) nextLongJBRow
      (((o2 >>> 32).truncate 32).signExtend 64) := by
  intro i hi
  have hmin : 32 + min i 31 < 64 := by omega
  have hbasis := represents_nextLongJ_basis o1 o2 1 (32 + min i 31) hmin
  simp only [nextLongJBRow] at hbasis ⊢
  exact hbasis.trans (signExtend32_getLsbD o2 i hi).symm

lemma represents_nextLongJWordRows (o1 o2 : u64) (reg : Fin 4) :
    RepresentsN (packNextLongJBasis o1 o2) (nextLongJWordRows reg.val)
      (match reg with
        | 0 => ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32)
        | 1 => (((o2 >>> 32).truncate 32).signExtend 64)
        | 2 => nextLongJCarry o1 o2
        | _ => nextLongJOf o1 o2) := by
  have hA := represents_nextLongJA o1 o2
  have hB := represents_nextLongJB o1 o2
  have hC := represents_nextLongJ_basis o1 o2 2
  match reg with
  | 0 => exact hA
  | 1 => exact hB
  | 2 => exact hC
  | 3 =>
    change RepresentsN (packNextLongJBasis o1 o2)
      (addRow nextLongJARow nextLongJBRow (basisRow 2)) (nextLongJOf o1 o2)
    rw [nextLongJOf_eq_add]
    exact hA.add hB hC

lemma evalRow_nextLongJ (o1 o2 : u64) (reg : Fin 4) (i : Fin 64) :
    nextLongJSystem.evalRow (packNextLongJBasis o1 o2) (nextLongJWire reg i) =
      (match reg with
        | 0 => ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32)
        | 1 => (((o2 >>> 32).truncate 32).signExtend 64)
        | 2 => nextLongJCarry o1 o2
        | _ => nextLongJOf o1 o2).getLsbD i.val := by
  have hrep := represents_nextLongJWordRows o1 o2 reg
  have hdiv : (nextLongJWire reg i).val / 64 = reg.val := by
    have := i.isLt; simp [nextLongJWire]; omega
  have hmod : (nextLongJWire reg i).val % 64 = i.val := by
    have := i.isLt; simp [nextLongJWire]
  have hrow : nextLongJSystem.row (nextLongJWire reg i) =
      nextLongJWordRows reg.val i.val := by
    change (Vector.ofFn fun (idx : Fin 256) =>
      nextLongJWordRows (idx.val / 64) (idx.val % 64))[(nextLongJWire reg i).val]'
        ((nextLongJWire reg i).isLt) = _
    rw [Vector.getElem_ofFn]
    dsimp only
    rw [hdiv, hmod]
  rw [ArxGf2System.evalRow, hrow]
  exact hrep i.val i.isLt

lemma nextLongJ_carries_ok (o1 o2 : u64) {rel : CarryRel 256}
    (hrel : rel ∈ nextLongJSystem.carries) :
    rel.holds (nextLongJSystem.evalRow (packNextLongJBasis o1 o2)) := by
  refine carryChainWires_ok nextLongJSystem _ _ _ _
    ((((o1 >>> 32).truncate 32).signExtend 64) <<< 32)
    (((o2 >>> 32).truncate 32).signExtend 64) ?_ ?_ ?_ hrel
  · intro i; exact evalRow_nextLongJ o1 o2 0 i
  · intro i; exact evalRow_nextLongJ o1 o2 1 i
  · intro i; exact evalRow_nextLongJ o1 o2 2 i

/-! Coordinate mix: `|1`, multiply by `16 * chunk`, add, XOR the world seed. -/

lemma or_one_getLsbD (x : u64) (i : Nat) :
    (x ||| 1).getLsbD i = (x.getLsbD i || decide (i = 0)) := by
  simp [BitVec.getLsbD_or]

lemma u64_mul_16 (x : u64) : (16 : u64) * x = x <<< 4 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft]
  omega

lemma sixteen_dvd_mul16 (x : u64) : 16 ∣ ((16 : u64) * x).toNat := by
  rw [BitVec.toNat_mul]
  have h16 : (16 : u64).toNat = 16 := rfl
  rw [h16]
  have hmod : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  exact (Nat.dvd_mod_iff hmod).2 (Nat.dvd_mul_right 16 x.toNat)

lemma testBit_false_of_dvd_pow {n k i : Nat} (h : 2 ^ k ∣ n) (hi : i < k) :
    n.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdvd : 2 ^ (i + 1) ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h
  have hmod : n % 2 ^ (i + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hdiv : n / 2 ^ i % 2 = 0 := by
    rw [pow_succ] at hmod
    rw [← Nat.mod_mul_right_div_self, hmod]
    simp
  simp [hdiv]

lemma low4_mul16 (c a : u64) (i : Nat) (hi : i < 4) :
    ((16 : u64) * c * a).getLsbD i = false := by
  have hmul : (16 : u64) * c * a = 16 * (c * a) := BitVec.mul_assoc _ _ _
  rw [hmul, ← BitVec.testBit_toNat]
  exact testBit_false_of_dvd_pow (sixteen_dvd_mul16 (c * a)) hi

def coordMix (chunkX chunkZ a b w : u64) : u64 :=
  (16 * chunkX * a + 16 * chunkZ * b) ^^^ w

lemma coordMix_eq_shiftAdd (chunkX chunkZ a b w : u64) :
    coordMix chunkX chunkZ a b w =
      (mulByShiftAdd (16 * chunkX) a 64 + mulByShiftAdd (16 * chunkZ) b 64) ^^^ w := by
  simp [coordMix, mulByShiftAdd_eq]

lemma decorationSeed_eq_coordMix (w chunkX chunkZ : u64) :
    decorationSeed w chunkX chunkZ =
      coordMix chunkX chunkZ (seedMultipliers w).1 (seedMultipliers w).2 w := by
  simp [coordMix, decorationSeed_eq_multipliers]

lemma coordMix_low4 (chunkX chunkZ a b w : u64) (i : Nat) (hi : i < 4) :
    (coordMix chunkX chunkZ a b w).getLsbD i = w.getLsbD i := by
  have hx := sixteen_dvd_mul16 (chunkX * a)
  have hz := sixteen_dvd_mul16 (chunkZ * b)
  have hx' : (16 * chunkX * a).toNat = ((16 : u64) * (chunkX * a)).toNat := by
    rw [BitVec.mul_assoc]
  have hz' : (16 * chunkZ * b).toNat = ((16 : u64) * (chunkZ * b)).toNat := by
    rw [BitVec.mul_assoc]
  have hsum : 16 ∣ (16 * chunkX * a + 16 * chunkZ * b).toNat := by
    rw [BitVec.toNat_add, hx', hz']
    have h16 : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
    exact (Nat.dvd_mod_iff h16).2 (Nat.dvd_add hx hz)
  simp only [coordMix, BitVec.getLsbD_xor]
  have h0 : (16 * chunkX * a + 16 * chunkZ * b).getLsbD i = false := by
    rw [← BitVec.testBit_toNat]
    exact testBit_false_of_dvd_pow hsum hi
  rw [h0, Bool.false_xor]

/-!
## Generic word-level ARX program compiler

Instead of manually indexing 140+ basis words and carry chains for `decorationSeed`,
we represent an ARX computation as a straight-line list of 64-bit word operations
(`ArxOp`) where `.add` is the sole nonlinear operation allocating a 64-bit carry
basis word. Basis word `0` is `1#64` (providing bit `0` as a constant-1 column),
basis word `1` is the world seed `w`, and basis words `2 + c` are the carries.
-/

def packWords {m : Nat} (words : Fin m → u64) : BitVec (m * 64) :=
  BitVec.ofFnLE fun idx =>
    (words ⟨idx.val / 64, by have := idx.isLt; omega⟩).getLsbD (idx.val % 64)

lemma packWords_getLsbD {m : Nat} (words : Fin m → u64) (b : Fin m) (j : Nat) (hj : j < 64) :
    (packWords words).getLsbD (b.val * 64 + j) = (words b).getLsbD j := by
  have hlt : b.val * 64 + j < m * 64 := by have := b.isLt; omega
  rw [packWords, BitVec.getLsbD_ofFnLE]
  simp only [hlt, ↓reduceDIte]
  have hdiv : (b.val * 64 + j) / 64 = b.val := by omega
  have hmod : (b.val * 64 + j) % 64 = j := by omega
  simp [hdiv, hmod]

lemma represents_basisWord {m : Nat} (words : Fin m → u64) (b : Fin m) :
    RepresentsN (packWords words) (basisRow (n := m * 64) b.val) (words b) := by
  intro j hj
  rw [basisRow]
  change gf2InnerProduct (BitVec.twoPow (m * 64) (b.val * 64 + j)) _ = _
  rw [gf2Dot_unit _ ⟨b.val * 64 + j, by have := b.isLt; omega⟩]
  exact packWords_getLsbD words b j hj

def constRow {n : Nat} (c : u64) (i : Nat) : BitVec n :=
  if c.getLsbD i then basisRow 0 0 else 0#n

def shrRow {n : Nat} (f : Nat → BitVec n) (k i : Nat) : BitVec n :=
  if i + k < 64 then f (i + k) else 0#n

def or1Row {n : Nat} (f : Nat → BitVec n) (i : Nat) : BitVec n :=
  if i == 0 then basisRow 0 0 else f i

def signExt32Shl32Row {n : Nat} (f : Nat → BitVec n) (i : Nat) : BitVec n :=
  if i < 32 then 0#n else f i

def signExt32Row {n : Nat} (f : Nat → BitVec n) (i : Nat) : BitVec n :=
  f (32 + min i 31)

lemma RepresentsN.const {n : Nat} {B : BitVec n}
    (h1 : gf2InnerProduct (basisRow (n := n) 0 0) B = true) (c : u64) :
    RepresentsN B (constRow c) c := fun i _ => by
  unfold constRow
  cases c.getLsbD i <;> simp [h1, gf2Dot_zero]

lemma RepresentsN.shr {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (hf : RepresentsN B f x) (k : Nat) :
    RepresentsN B (shrRow f k) (x >>> k) := fun i hi => by
  simp only [shrRow, BitVec.getLsbD_ushiftRight]
  split
  · next h =>
    rw [hf (i + k) h, Nat.add_comm]
  · next h =>
    rw [gf2Dot_zero, BitVec.getLsbD_of_ge x (k + i) (by omega)]

lemma RepresentsN.or1 {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (h1 : gf2InnerProduct (basisRow (n := n) 0 0) B = true)
    (hf : RepresentsN B f x) :
    RepresentsN B (or1Row f) (x ||| 1) := fun i hi => by
  rw [or1Row, or_one_getLsbD]
  cases i with
  | zero => simp [h1]
  | succ k => simp [hf (k + 1) hi]

lemma RepresentsN.signExt32Shl32 {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (hf : RepresentsN B f x) :
    RepresentsN B (signExt32Shl32Row f)
      ((((x >>> 32).truncate 32).signExtend 64) <<< 32) := fun i hi => by
  rw [signExt32Shl32Row, signExtend32_shift32_getLsbD x i hi]
  by_cases h : i < 32
  · simp [h, gf2Dot_zero]
  · simp [h, hf i hi]

lemma RepresentsN.signExt32 {n : Nat} {B : BitVec n} {f : Nat → BitVec n} {x : u64}
    (hf : RepresentsN B f x) :
    RepresentsN B (signExt32Row f)
      (((x >>> 32).truncate 32).signExtend 64) := fun i hi => by
  rw [signExt32Row, signExtend32_getLsbD x i hi]
  exact hf (32 + min i 31) (by omega)

inductive ArxOp where
  | const (c : u64)
  | seed
  | xor (a b : Nat)
  | rotl (a k : Nat) (hk : k < 64)
  | shl (a k : Nat)
  | shr (a k : Nat)
  | or1 (a : Nat)
  | signExt32Shl32 (a : Nat)
  | signExt32 (a : Nat)
  | add (a b : Nat)

def ArxOp.isAdd : ArxOp → Bool
  | .add _ _ => true
  | _ => false

def countAdds : List ArxOp → Nat
  | [] => 0
  | .add _ _ :: rest => countAdds rest + 1
  | _ :: rest => countAdds rest

lemma countAdds_append (p₁ p₂ : List ArxOp) :
    countAdds (p₁ ++ p₂) = countAdds p₁ + countAdds p₂ := by
  induction p₁ with
  | nil => simp [countAdds]
  | cons op rest ih =>
    cases op <;> simp [countAdds, ih]
    omega

lemma countAdds_snoc (prog : List ArxOp) (op : ArxOp) :
    countAdds (prog ++ [op]) = countAdds prog + if op.isAdd then 1 else 0 := by
  rw [countAdds_append]
  cases op <;> simp [countAdds, ArxOp.isAdd]

def evalArxOp (vals : List u64) (w : u64) : ArxOp → u64
  | .const c => c
  | .seed => w
  | .xor a b => vals.getD a 0 ^^^ vals.getD b 0
  | .rotl a k _ => rotl (vals.getD a 0) k
  | .shl a k => vals.getD a 0 <<< k
  | .shr a k => vals.getD a 0 >>> k
  | .or1 a => vals.getD a 0 ||| 1
  | .signExt32Shl32 a => (((vals.getD a 0 >>> 32).truncate 32).signExtend 64) <<< 32
  | .signExt32 a => ((vals.getD a 0 >>> 32).truncate 32).signExtend 64
  | .add a b => vals.getD a 0 + vals.getD b 0

def evalArxStep (w : u64) (st : List u64 × List u64) (op : ArxOp) : List u64 × List u64 :=
  let v := evalArxOp st.1 w op
  let cs := match op with
    | .add a b => st.2 ++ [carry (st.1.getD a 0) (st.1.getD b 0)]
    | _ => st.2
  (st.1 ++ [v], cs)

def evalArxProg (prog : List ArxOp) (w : u64) : List u64 × List u64 :=
  prog.foldl (evalArxStep w) ([], [])

lemma evalArxProg_snoc (prog : List ArxOp) (op : ArxOp) (w : u64) :
    evalArxProg (prog ++ [op]) w = evalArxStep w (evalArxProg prog w) op := by
  simp [evalArxProg, List.foldl_append]

lemma evalArxProg_length (prog : List ArxOp) (w : u64) :
    (evalArxProg prog w).1.length = prog.length ∧
      (evalArxProg prog w).2.length = countAdds prog := by
  induction prog using List.reverseRecOn with
  | nil => simp [evalArxProg, countAdds]
  | append_singleton prog op ih =>
    rw [evalArxProg_snoc, countAdds_snoc]
    cases op <;> simp [evalArxStep, ArxOp.isAdd, ih.1, ih.2]

lemma evalArxProg_append_vals (p₁ p₂ : List ArxOp) (w : u64) :
    ∃ suf, (evalArxProg (p₁ ++ p₂) w).1 = (evalArxProg p₁ w).1 ++ suf := by
  induction p₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton p₂ op ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← List.append_assoc, evalArxProg_snoc]
    refine ⟨suf ++ [evalArxOp (evalArxProg (p₁ ++ p₂) w).1 w op], ?_⟩
    simp [evalArxStep, hsuf, List.append_assoc]

lemma evalArxProg_append_carries (p₁ p₂ : List ArxOp) (w : u64) :
    ∃ suf, (evalArxProg (p₁ ++ p₂) w).2 = (evalArxProg p₁ w).2 ++ suf := by
  induction p₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton p₂ op ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← List.append_assoc, evalArxProg_snoc]
    cases op with
    | add a b =>
      refine ⟨suf ++ [carry ((evalArxProg (p₁ ++ p₂) w).1.getD a 0)
        ((evalArxProg (p₁ ++ p₂) w).1.getD b 0)], ?_⟩
      simp [evalArxStep, hsuf, List.append_assoc]
    | _ => exact ⟨suf, by simp [evalArxStep, hsuf]⟩

lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : Nat} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma list_getD_snoc_last {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

lemma evalArxProg_getD_snoc (prog : List ArxOp) (op : ArxOp) (w : u64) :
    (evalArxProg (prog ++ [op]) w).1.getD prog.length 0 =
      evalArxOp (evalArxProg prog w).1 w op := by
  rw [evalArxProg_snoc]
  simp only [evalArxStep]
  rw [← (evalArxProg_length prog w).1, list_getD_snoc_last]

lemma evalArxProg_getD_append (p₁ p₂ : List ArxOp) (w : u64) {r : Nat} (hr : r < p₁.length) :
    (evalArxProg (p₁ ++ p₂) w).1.getD r 0 = (evalArxProg p₁ w).1.getD r 0 := by
  obtain ⟨suf, hsuf⟩ := evalArxProg_append_vals p₁ p₂ w
  rw [hsuf, list_getD_append_left _ _ _ ((evalArxProg_length p₁ w).1.symm ▸ hr)]

lemma evalArxProg_carry_append (p₁ p₂ : List ArxOp) (w : u64) {c : Nat} (hc : c < countAdds p₁) :
    (evalArxProg (p₁ ++ p₂) w).2.getD c 0 = (evalArxProg p₁ w).2.getD c 0 := by
  obtain ⟨suf, hsuf⟩ := evalArxProg_append_carries p₁ p₂ w
  rw [hsuf, list_getD_append_left _ _ _ ((evalArxProg_length p₁ w).2.symm ▸ hc)]

def compileArxOp {nCols : Nat} (rows : List (Nat → BitVec nCols)) (carryIdx : Nat) :
    ArxOp → (Nat → BitVec nCols)
  | .const c => constRow c
  | .seed => basisRow 1
  | .xor a b => xorRow (rows.getD a (fun _ => 0)) (rows.getD b (fun _ => 0))
  | .rotl a k _ => rotlRow (rows.getD a (fun _ => 0)) k
  | .shl a k => shlRow (rows.getD a (fun _ => 0)) k
  | .shr a k => shrRow (rows.getD a (fun _ => 0)) k
  | .or1 a => or1Row (rows.getD a (fun _ => 0))
  | .signExt32Shl32 a => signExt32Shl32Row (rows.getD a (fun _ => 0))
  | .signExt32 a => signExt32Row (rows.getD a (fun _ => 0))
  | .add a b =>
      addRow (rows.getD a (fun _ => 0)) (rows.getD b (fun _ => 0)) (basisRow (2 + carryIdx))

def compileArxStep {nCols : Nat}
    (st : List (Nat → BitVec nCols) × Nat) (op : ArxOp) :
    List (Nat → BitVec nCols) × Nat :=
  let r := compileArxOp st.1 st.2 op
  (st.1 ++ [r], if op.isAdd then st.2 + 1 else st.2)

def compileArxAux (nCols : Nat) (prog : List ArxOp) : List (Nat → BitVec nCols) × Nat :=
  prog.foldl compileArxStep ([], 0)

def compileArxRows (nCols : Nat) (prog : List ArxOp) : List (Nat → BitVec nCols) :=
  (compileArxAux nCols prog).1

lemma compileArxAux_snoc (nCols : Nat) (prog : List ArxOp) (op : ArxOp) :
    compileArxAux nCols (prog ++ [op]) = compileArxStep (compileArxAux nCols prog) op := by
  simp [compileArxAux, List.foldl_append]

lemma compileArxAux_length (nCols : Nat) (prog : List ArxOp) :
    (compileArxAux nCols prog).1.length = prog.length ∧
      (compileArxAux nCols prog).2 = countAdds prog := by
  induction prog using List.reverseRecOn with
  | nil => simp [compileArxAux, countAdds]
  | append_singleton prog op ih =>
    rw [compileArxAux_snoc, countAdds_snoc]
    cases op <;> simp [compileArxStep, ArxOp.isAdd, ih.1, ih.2]

lemma compileArxRows_append (nCols : Nat) (p₁ p₂ : List ArxOp) :
    ∃ suf, compileArxRows nCols (p₁ ++ p₂) = compileArxRows nCols p₁ ++ suf := by
  induction p₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton p₂ op ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← List.append_assoc, compileArxRows, compileArxAux_snoc]
    refine ⟨suf ++ [compileArxOp (compileArxAux nCols (p₁ ++ p₂)).1
      (compileArxAux nCols (p₁ ++ p₂)).2 op], ?_⟩
    simp only [compileArxStep, compileArxRows] at hsuf ⊢
    rw [hsuf, List.append_assoc]

lemma compileArxRows_getD_append (nCols : Nat) (p₁ p₂ : List ArxOp) {r : Nat} (hr : r < p₁.length) :
    (compileArxRows nCols (p₁ ++ p₂)).getD r (fun _ => 0) =
      (compileArxRows nCols p₁).getD r (fun _ => 0) := by
  obtain ⟨suf, hsuf⟩ := compileArxRows_append nCols p₁ p₂
  rw [hsuf, list_getD_append_left _ _ _ ((compileArxAux_length nCols p₁).1.symm ▸ hr)]

lemma represents_zero_default {n : Nat} (B : BitVec n) :
    RepresentsN B (fun _ => 0) 0 := fun i _ => by
  simp [gf2Dot_zero]

lemma compileArxRows_snoc_last (nCols : Nat) (prog : List ArxOp) (op : ArxOp) :
    (compileArxRows nCols (prog ++ [op])).getD prog.length (fun _ => 0) =
      compileArxOp (compileArxRows nCols prog) (countAdds prog) op := by
  rw [compileArxRows, compileArxAux_snoc]
  simp only [compileArxStep]
  rw [← (compileArxAux_length nCols prog).1, list_getD_snoc_last,
      (compileArxAux_length nCols prog).2]
  rfl

def packProgBasis (prog : List ArxOp) (w : u64) : BitVec ((2 + countAdds prog) * 64) :=
  packWords fun b : Fin (2 + countAdds prog) =>
    if b.val = 0 then 1#64
    else if b.val = 1 then w
    else (evalArxProg prog w).2.getD (b.val - 2) 0

lemma packProgBasis_one (prog : List ArxOp) (w : u64) :
    gf2InnerProduct (basisRow (n := (2 + countAdds prog) * 64) 0 0) (packProgBasis prog w) = true := by
  have h := represents_basisWord (m := 2 + countAdds prog)
    (fun b : Fin (2 + countAdds prog) =>
      if b.val = 0 then 1#64 else if b.val = 1 then w else (evalArxProg prog w).2.getD (b.val - 2) 0)
    ⟨0, by omega⟩ 0 (by decide)
  simpa [packProgBasis] using h

lemma packProgBasis_seed (prog : List ArxOp) (w : u64) :
    RepresentsN (packProgBasis prog w) (basisRow (n := (2 + countAdds prog) * 64) 1) w := by
  have h := represents_basisWord (m := 2 + countAdds prog)
    (fun b : Fin (2 + countAdds prog) =>
      if b.val = 0 then 1#64 else if b.val = 1 then w else (evalArxProg prog w).2.getD (b.val - 2) 0)
    ⟨1, by omega⟩
  simpa [packProgBasis] using h

lemma packProgBasis_carry (prog : List ArxOp) (w : u64) (c : Nat) (hc : c < countAdds prog) :
    RepresentsN (packProgBasis prog w)
      (basisRow (n := (2 + countAdds prog) * 64) (2 + c))
      ((evalArxProg prog w).2.getD c 0) := by
  have h := represents_basisWord (m := 2 + countAdds prog)
    (fun b : Fin (2 + countAdds prog) =>
      if b.val = 0 then 1#64 else if b.val = 1 then w else (evalArxProg prog w).2.getD (b.val - 2) 0)
    ⟨2 + c, by omega⟩
  have h0 : 2 + c ≠ 0 := by omega
  have h1 : 2 + c ≠ 1 := by omega
  simpa [packProgBasis, h0, h1] using h

lemma represents_compileArxRows_prefix (full prog : List ArxOp) (w : u64)
    (hpre : ∃ suf, full = prog ++ suf) :
    ∀ r : Nat,
      RepresentsN (packProgBasis full w)
        ((compileArxRows ((2 + countAdds full) * 64) prog).getD r (fun _ => 0))
        ((evalArxProg prog w).1.getD r 0) := by
  induction prog using List.reverseRecOn with
  | nil =>
    intro r i hi
    simp [compileArxRows, compileArxAux, evalArxProg, gf2Dot_zero]
  | append_singleton prog op ih =>
    obtain ⟨suf, hfull⟩ := hpre
    have hih := ih ⟨op :: suf, by simpa [List.append_assoc] using hfull⟩
    intro r
    have hlenV := (evalArxProg_length prog w).1
    have hlenR := (compileArxAux_length ((2 + countAdds full) * 64) prog).1
    have hcntR := (compileArxAux_length ((2 + countAdds full) * 64) prog).2
    rw [compileArxRows, compileArxAux_snoc, evalArxProg_snoc]
    simp only [compileArxStep, evalArxStep]
    by_cases hr : r < prog.length
    · rw [list_getD_append_left _ _ _ (hlenR.symm ▸ hr),
          list_getD_append_left _ _ _ (hlenV.symm ▸ hr)]
      exact hih r
    · by_cases hreq : r = prog.length
      · subst hreq
        rw [← hlenR, list_getD_snoc_last, hlenR, ← hlenV, list_getD_snoc_last]
        have h1 := packProgBasis_one full w
        have hseed := packProgBasis_seed full w
        cases op with
        | const c => exact RepresentsN.const h1 c
        | seed => exact hseed
        | xor a b => exact (hih a).xor (hih b)
        | rotl a k hk => exact (hih a).rotl k hk
        | shl a k => exact (hih a).shl k
        | shr a k => exact (hih a).shr k
        | or1 a => exact (hih a).or1 h1
        | signExt32Shl32 a => exact (hih a).signExt32Shl32
        | signExt32 a => exact (hih a).signExt32
        | add a b =>
          rw [hcntR]
          have hc_lt : countAdds prog < countAdds full := by
            rw [hfull, countAdds_append, countAdds_snoc]
            simp [ArxOp.isAdd]
            omega
          have hcarry := packProgBasis_carry full w (countAdds prog) hc_lt
          have hceq : (evalArxProg full w).2.getD (countAdds prog) 0 =
              carry ((evalArxProg prog w).1.getD a 0) ((evalArxProg prog w).1.getD b 0) := by
            have hcarry_eq : (evalArxProg full w).2.getD (countAdds prog) 0 =
                (evalArxProg (prog ++ [.add a b]) w).2.getD (countAdds prog) 0 := by
              rw [hfull]
              have hcAdd : countAdds prog < countAdds (prog ++ [ArxOp.add a b]) := by
                rw [countAdds_snoc]; simp [ArxOp.isAdd]
              exact evalArxProg_carry_append (prog ++ [.add a b]) suf w hcAdd
            rw [hcarry_eq, evalArxProg_snoc]
            simp only [evalArxStep]
            rw [← (evalArxProg_length prog w).2, list_getD_snoc_last]
          rw [hceq] at hcarry
          exact (hih a).add (hih b) hcarry
      · have hgtR : ((compileArxAux ((2 + countAdds full) * 64) prog).1 ++
            [compileArxOp (compileArxAux ((2 + countAdds full) * 64) prog).1
              (compileArxAux ((2 + countAdds full) * 64) prog).2 op]).length ≤ r := by
          simp; omega
        have hgtV : ((evalArxProg prog w).1 ++
            [evalArxOp (evalArxProg prog w).1 w op]).length ≤ r := by
          simp; omega
        have hR :
            ((compileArxAux ((2 + countAdds full) * 64) prog).1 ++
              [compileArxOp (compileArxAux ((2 + countAdds full) * 64) prog).1
                (compileArxAux ((2 + countAdds full) * 64) prog).2 op]).getD r
              (fun _ => 0) = fun _ => 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgtR]; rfl
        have hV :
            ((evalArxProg prog w).1 ++ [evalArxOp (evalArxProg prog w).1 w op]).getD r 0 =
              0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgtV]; rfl
        rw [hR, hV]
        exact represents_zero_default _

lemma represents_compileArxRows (prog : List ArxOp) (w : u64) (r : Nat) :
    RepresentsN (packProgBasis prog w)
      ((compileArxRows ((2 + countAdds prog) * 64) prog).getD r (fun _ => 0))
      ((evalArxProg prog w).1.getD r 0) :=
  represents_compileArxRows_prefix prog prog w ⟨[], by simp⟩ r

def progWordRows (prog : List ArxOp) (reg : Fin (prog.length + countAdds prog)) :
    Nat → BitVec ((2 + countAdds prog) * 64) :=
  if reg.val < prog.length then
    (compileArxRows ((2 + countAdds prog) * 64) prog).getD reg.val (fun _ => 0)
  else
    basisRow (2 + (reg.val - prog.length))

def progWire (prog : List ArxOp) (reg : Fin (prog.length + countAdds prog)) (i : Fin 64) :
    Fin ((prog.length + countAdds prog) * 64) :=
  ⟨reg.val * 64 + i.val, by have := reg.isLt; have := i.isLt; omega⟩

def progRegWire (prog : List ArxOp) (r : Nat) (hr : r < prog.length) (i : Fin 64) :
    Fin ((prog.length + countAdds prog) * 64) :=
  progWire prog ⟨r, by omega⟩ i

def progCarryWire (prog : List ArxOp) (c : Nat) (hc : c < countAdds prog) (i : Fin 64) :
    Fin ((prog.length + countAdds prog) * 64) :=
  progWire prog ⟨prog.length + c, by omega⟩ i

def progCarriesAux (prog : List ArxOp) :
    List ArxOp → Nat → List (CarryRel ((prog.length + countAdds prog) * 64))
  | [], _ => []
  | .add a b :: rest, c =>
      let here :=
        if h : a < prog.length ∧ b < prog.length ∧ c < countAdds prog then
          carryChainWires (progCarryWire prog c h.2.2)
            (progRegWire prog a h.1) (progRegWire prog b h.2.1)
        else []
      here ++ progCarriesAux prog rest (c + 1)
  | _ :: rest, c => progCarriesAux prog rest c

def compileArxProg (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog)) :
    ArxGf2System ((prog.length + countAdds prog) * 64) ((2 + countAdds prog) * 64) where
  rows := Vector.ofFn fun idx =>
    progWordRows prog ⟨idx.val / 64, by have := idx.isLt; omega⟩ (idx.val % 64)
  carries := progCarriesAux prog prog 0
  obs := (List.finRange 64).map (progWire prog obsReg)
  targets := (List.finRange 64).map (progWire prog seedReg)

lemma row_compileArxProg_word (prog : List ArxOp)
    (obsReg seedReg reg : Fin (prog.length + countAdds prog)) (i : Fin 64) :
    (compileArxProg prog obsReg seedReg).row (progWire prog reg i) =
      progWordRows prog reg i.val := by
  have hdiv : (progWire prog reg i).val / 64 = reg.val := by
    have := i.isLt; simp [progWire]; omega
  have hmod : (progWire prog reg i).val % 64 = i.val := by
    have := i.isLt; simp [progWire]
  change (Vector.ofFn fun idx =>
    progWordRows prog ⟨idx.val / 64, by have := idx.isLt; omega⟩ (idx.val % 64))[
      (progWire prog reg i).val]'((progWire prog reg i).isLt) = _
  rw [Vector.getElem_ofFn]
  dsimp only
  have hfin : (⟨(progWire prog reg i).val / 64,
      by have := (progWire prog reg i).isLt; omega⟩ : Fin (prog.length + countAdds prog)) = reg :=
    Fin.ext hdiv
  rw [hfin, hmod]

lemma evalRow_compileArxProg_word (prog : List ArxOp)
    (obsReg seedReg reg : Fin (prog.length + countAdds prog)) (w : u64) (i : Fin 64) :
    (compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w) (progWire prog reg i) =
      if reg.val < prog.length then
        ((evalArxProg prog w).1.getD reg.val 0).getLsbD i.val
      else
        ((evalArxProg prog w).2.getD (reg.val - prog.length) 0).getLsbD i.val := by
  rw [ArxGf2System.evalRow, row_compileArxProg_word, progWordRows]
  split
  · exact represents_compileArxRows prog w reg.val i.val i.isLt
  · next hge =>
    exact packProgBasis_carry prog w (reg.val - prog.length) (by have := reg.isLt; omega) i.val i.isLt

lemma evalRow_compileArxProg_reg (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog))
    (r : Nat) (hr : r < prog.length) (w : u64) (i : Fin 64) :
    (compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)
        (progRegWire prog r hr i) =
      ((evalArxProg prog w).1.getD r 0).getLsbD i.val := by
  simpa [progRegWire, hr] using
    evalRow_compileArxProg_word prog obsReg seedReg ⟨r, by omega⟩ w i

lemma evalRow_compileArxProg_carry (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog))
    (c : Nat) (hc : c < countAdds prog) (w : u64) (i : Fin 64) :
    (compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)
        (progCarryWire prog c hc i) =
      ((evalArxProg prog w).2.getD c 0).getLsbD i.val := by
  have hnot : ¬ prog.length + c < prog.length := by omega
  simpa [progCarryWire, hnot] using
    evalRow_compileArxProg_word prog obsReg seedReg ⟨prog.length + c, by omega⟩ w i

def ArxOpsValidFrom : List ArxOp → Nat → Prop
  | [], _ => True
  | .add a b :: rest, pos => a < pos ∧ b < pos ∧ ArxOpsValidFrom rest (pos + 1)
  | _ :: rest, pos => ArxOpsValidFrom rest (pos + 1)

lemma arxOpsValidFrom_append (p₁ p₂ : List ArxOp) (pos : Nat) :
    ArxOpsValidFrom (p₁ ++ p₂) pos ↔
      ArxOpsValidFrom p₁ pos ∧ ArxOpsValidFrom p₂ (pos + p₁.length) := by
  induction p₁ generalizing pos with
  | nil => simp [ArxOpsValidFrom]
  | cons op rest ih =>
    cases op <;> simp [ArxOpsValidFrom, ih, Nat.add_comm, Nat.add_left_comm, and_assoc]

lemma arxOpsValidFrom_snoc (prog : List ArxOp) (op : ArxOp)
    (hprog : ArxOpsValidFrom prog 0)
    (hop : match op with | .add a b => a < prog.length ∧ b < prog.length | _ => True) :
    ArxOpsValidFrom (prog ++ [op]) 0 := by
  rw [arxOpsValidFrom_append]
  refine ⟨hprog, ?_⟩
  cases op with
  | add a b => simpa [ArxOpsValidFrom] using hop
  | const _ | seed | xor _ _ | rotl _ _ _ | shl _ _ | shr _ _ | or1 _
    | signExt32Shl32 _ | signExt32 _ => simp [ArxOpsValidFrom]

lemma progCarriesAux_ok_nonadd_step (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog)) (w : u64)
    (pre rest : List ArxOp) (op : ArxOp) (hop : op.isAdd = false)
    (hsplit : prog = pre ++ op :: rest)
    (hvalid : ArxOpsValidFrom rest (pre.length + 1))
    {rel : CarryRel ((prog.length + countAdds prog) * 64)}
    (hrel : rel ∈ progCarriesAux prog (op :: rest) (countAdds pre))
    (ih : ∀ pre, prog = pre ++ rest → ArxOpsValidFrom rest pre.length →
      rel ∈ progCarriesAux prog rest (countAdds pre) →
        rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w))) :
    rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)) := by
  have hsplit' : prog = (pre ++ [op]) ++ rest := by
    simpa [List.append_assoc] using hsplit
  have hlen : (pre ++ [op]).length = pre.length + 1 := by simp
  have hcnt' : countAdds (pre ++ [op]) = countAdds pre := by
    rw [countAdds_snoc, hop]; simp
  have hrel' : rel ∈ progCarriesAux prog rest (countAdds pre) := by
    cases op <;> simp [ArxOp.isAdd] at hop
    all_goals simpa [progCarriesAux] using hrel
  exact ih (pre ++ [op]) hsplit' (by simpa [hlen] using hvalid) (by
    simpa [hcnt'] using hrel')

lemma progCarriesAux_ok_nonadd (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog)) (w : u64)
    (pre rest : List ArxOp) (op : ArxOp) (hop : op.isAdd = false)
    (hsplit : prog = pre ++ op :: rest)
    (hvalid : ArxOpsValidFrom (op :: rest) pre.length)
    {rel : CarryRel ((prog.length + countAdds prog) * 64)}
    (hrel : rel ∈ progCarriesAux prog (op :: rest) (countAdds pre))
    (ih : ∀ pre, prog = pre ++ rest → ArxOpsValidFrom rest pre.length →
      rel ∈ progCarriesAux prog rest (countAdds pre) →
        rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w))) :
    rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)) := by
  cases op with
  | add a b => simp [ArxOp.isAdd] at hop
  | const c =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.const c) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | seed =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest .seed rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | xor a b =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.xor a b) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | rotl a k hk =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.rotl a k hk) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | shl a k =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.shl a k) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | shr a k =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.shr a k) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | or1 a =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.or1 a) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | signExt32Shl32 a =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.signExt32Shl32 a) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih
  | signExt32 a =>
    exact progCarriesAux_ok_nonadd_step prog obsReg seedReg w pre rest (.signExt32 a) rfl hsplit
      (by simpa [ArxOpsValidFrom] using hvalid) hrel ih

lemma progCarriesAux_ok (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog)) (w : u64)
    (pre rest : List ArxOp) (hsplit : prog = pre ++ rest)
    (hvalid : ArxOpsValidFrom rest pre.length)
    {rel : CarryRel ((prog.length + countAdds prog) * 64)}
    (hrel : rel ∈ progCarriesAux prog rest (countAdds pre)) :
    rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)) := by
  induction rest generalizing pre with
  | nil => simp [progCarriesAux] at hrel
  | cons op rest ih =>
    match op with
    | .add a b =>
      obtain ⟨ha, hb, hvalid'⟩ := hvalid
      simp only [progCarriesAux, List.mem_append] at hrel
      rcases hrel with hhere | htail
      · split at hhere
        · next hcond =>
          refine carryChainWires_ok (compileArxProg prog obsReg seedReg) (packProgBasis prog w)
            _ _ _ ((evalArxProg prog w).1.getD a 0) ((evalArxProg prog w).1.getD b 0) ?_ ?_ ?_ hhere
          · intro i; exact evalRow_compileArxProg_reg prog obsReg seedReg a hcond.1 w i
          · intro i; exact evalRow_compileArxProg_reg prog obsReg seedReg b hcond.2.1 w i
          · intro i
            rw [evalRow_compileArxProg_carry prog obsReg seedReg (countAdds pre) hcond.2.2 w i]
            have hcval : (evalArxProg prog w).2.getD (countAdds pre) 0 =
                carry ((evalArxProg prog w).1.getD a 0) ((evalArxProg prog w).1.getD b 0) := by
              have hprog' : prog = (pre ++ [.add a b]) ++ rest := by
                simpa [List.append_assoc] using hsplit
              have hcarry_eq : (evalArxProg prog w).2.getD (countAdds pre) 0 =
                  (evalArxProg (pre ++ [.add a b]) w).2.getD (countAdds pre) 0 := by
                rw [hprog']
                have hcAdd : countAdds pre < countAdds (pre ++ [ArxOp.add a b]) := by
                  rw [countAdds_snoc]; simp [ArxOp.isAdd]
                exact evalArxProg_carry_append (pre ++ [.add a b]) rest w hcAdd
              rw [hcarry_eq, evalArxProg_snoc]
              simp only [evalArxStep]
              rw [← (evalArxProg_length pre w).2, list_getD_snoc_last]
              rw [hsplit, evalArxProg_getD_append pre (.add a b :: rest) w ha,
                  evalArxProg_getD_append pre (.add a b :: rest) w hb]
            rw [hcval]
        · simp at hhere
      · have hsplit' : prog = (pre ++ [.add a b]) ++ rest := by
          simpa [List.append_assoc] using hsplit
        have hcnt' : countAdds (pre ++ [.add a b]) = countAdds pre + 1 := by
          rw [countAdds_snoc]; simp [ArxOp.isAdd]
        rw [← hcnt'] at htail
        exact ih (pre ++ [.add a b]) hsplit' (by simpa using hvalid') htail
    | .const c =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.const c) rfl
        hsplit hvalid hrel ih
    | .seed =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest .seed rfl
        hsplit hvalid hrel ih
    | .xor a b =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.xor a b) rfl
        hsplit hvalid hrel ih
    | .rotl a k hk =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.rotl a k hk) rfl
        hsplit hvalid hrel ih
    | .shl a k =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.shl a k) rfl
        hsplit hvalid hrel ih
    | .shr a k =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.shr a k) rfl
        hsplit hvalid hrel ih
    | .or1 a =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.or1 a) rfl
        hsplit hvalid hrel ih
    | .signExt32Shl32 a =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.signExt32Shl32 a) rfl
        hsplit hvalid hrel ih
    | .signExt32 a =>
      exact progCarriesAux_ok_nonadd prog obsReg seedReg w pre rest (.signExt32 a) rfl
        hsplit hvalid hrel ih

lemma compileArxProg_carries_ok (prog : List ArxOp)
    (obsReg seedReg : Fin (prog.length + countAdds prog)) (w : u64)
    (hvalid : ArxOpsValidFrom prog 0)
    {rel : CarryRel ((prog.length + countAdds prog) * 64)}
    (hrel : rel ∈ (compileArxProg prog obsReg seedReg).carries) :
    rel.holds ((compileArxProg prog obsReg seedReg).evalRow (packProgBasis prog w)) :=
  progCarriesAux_ok prog obsReg seedReg w [] prog rfl hvalid hrel

/-!
## Compiling `decorationSeed` into `decorationSystem chunkX chunkZ`
-/

def emitOp (prog : List ArxOp) (op : ArxOp) : List ArxOp × Nat :=
  (prog ++ [op], prog.length)

lemma emitOp_val (prog : List ArxOp) (op : ArxOp) (w : u64) :
    (evalArxProg (emitOp prog op).1 w).1.getD (emitOp prog op).2 0 =
      evalArxOp (evalArxProg prog w).1 w op :=
  evalArxProg_getD_snoc prog op w

def emitMulConstLoop (c : u64) (x : Nat) :
    Nat → List ArxOp → Option Nat → List ArxOp × Option Nat
  | 0, prog, acc => (prog, acc)
  | k + 1, prog, acc =>
    let (prog₁, acc₁) := emitMulConstLoop c x k prog acc
    if c.getLsbD k then
      let (prog₂, sh) :=
        if k = 0 then (prog₁, x) else emitOp prog₁ (.shl x k)
      match acc₁ with
      | none => (prog₂, some sh)
      | some a =>
        let (prog₃, sum) := emitOp prog₂ (.add a sh)
        (prog₃, some sum)
    else
      (prog₁, acc₁)

def emitMulConst (c : u64) (x : Nat) (prog : List ArxOp) : List ArxOp × Nat :=
  let (prog₁, acc) := emitMulConstLoop c x 64 prog none
  match acc with
  | some r => (prog₁, r)
  | none => emitOp prog₁ (.const 0)

lemma emitMulConstLoop_spec (c : u64) (x : Nat) (k : Nat) (prog : List ArxOp)
    (hx : x < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitMulConstLoop c x k prog none
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    (match res.2 with
      | none => (∀ w, mulByShiftAdd c ((evalArxProg prog w).1.getD x 0) k = 0) ∧
                (1 ≤ k → c.getLsbD 0 = false)
      | some r => r < res.1.length ∧
                  (∀ w, (evalArxProg res.1 w).1.getD r 0 =
                    mulByShiftAdd c ((evalArxProg prog w).1.getD x 0) k) ∧
                  (1 ≤ k → ∀ nCols,
                    (compileArxRows nCols res.1).getD r (fun _ => 0) 0 =
                      if c.getLsbD 0 then (compileArxRows nCols prog).getD x (fun _ => 0) 0
                      else 0#nCols)) := by
  induction k with
  | zero =>
    exact ⟨⟨[], by simp [emitMulConstLoop]⟩, hvalid, fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    rcases ih with ⟨⟨suf, hsuf⟩, hval₁, hspec₁⟩
    set res₁ := emitMulConstLoop c x k prog none
    have hx₁ : x < res₁.1.length := by rw [hsuf, List.length_append]; omega
    have hvalx₁ : ∀ w, (evalArxProg res₁.1 w).1.getD x 0 = (evalArxProg prog w).1.getD x 0 :=
      fun w => by rw [hsuf]; exact evalArxProg_getD_append prog suf w hx
    dsimp only [emitMulConstLoop]
    cases hc : c.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨suf, hsuf⟩, hval₁, ?_⟩
      cases hacc : res₁.2 with
      | none =>
        rw [hacc] at hspec₁
        refine ⟨fun w => ?_, fun _ => ?_⟩
        · rw [mulByShiftAdd, shlIf, hc]
          simpa using hspec₁.1 w
        · cases k with
          | zero => exact hc
          | succ _ => exact hspec₁.2 (by omega)
      | some a =>
        rw [hacc] at hspec₁
        refine ⟨hspec₁.1, fun w => ?_, fun _ nCols => ?_⟩
        · rw [mulByShiftAdd, shlIf, hc]
          simpa using hspec₁.2.1 w
        · cases k with
          | zero => simp [res₁, emitMulConstLoop] at hacc
          | succ _ => exact hspec₁.2.2 (by omega) nCols
    · simp only [↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, emitMulConstLoop]
        refine ⟨⟨[], by simp⟩, hvalid, hx, fun w => ?_, fun _ nCols => by simp [hc]⟩
        simp [mulByShiftAdd, shlIf, hc]
      · simp only [hk0, ↓reduceIte]
        set prog₂ := (emitOp res₁.1 (.shl x k)).1
        set sh := (emitOp res₁.1 (.shl x k)).2
        have hval₂ : ArxOpsValidFrom prog₂ 0 :=
          arxOpsValidFrom_snoc res₁.1 (.shl x k) hval₁ trivial
        have hsh_lt : sh < prog₂.length := by simp [prog₂, sh, emitOp]
        have hsh_val : ∀ w, (evalArxProg prog₂ w).1.getD sh 0 =
            (evalArxProg prog w).1.getD x 0 <<< k := fun w => by
          rw [emitOp_val, evalArxOp, hvalx₁ w]
        have hsh_row0 : ∀ nCols, (compileArxRows nCols prog₂).getD sh (fun _ => 0) 0 = 0#nCols :=
          fun nCols => by
            rw [show prog₂ = res₁.1 ++ [.shl x k] from rfl,
                show sh = res₁.1.length from rfl, compileArxRows_snoc_last]
            simp [compileArxOp, shlRow, hk0]
        cases hacc : res₁.2 with
        | none =>
          rw [hacc] at hspec₁
          have hc0 : c.getLsbD 0 = false := hspec₁.2 (by omega)
          refine ⟨⟨suf ++ [.shl x k], by simp [prog₂, emitOp, hsuf, List.append_assoc]⟩,
            hval₂, hsh_lt, fun w => ?_, fun _ nCols => ?_⟩
          · rw [hsh_val w, mulByShiftAdd, shlIf, hc, hspec₁.1 w]
            simp
          · rw [hsh_row0 nCols, hc0]
            simp
        | some a =>
          rw [hacc] at hspec₁
          have ha₂ : a < prog₂.length := by simp [prog₂, emitOp]; omega
          have hval₃ : ArxOpsValidFrom (emitOp prog₂ (.add a sh)).1 0 :=
            arxOpsValidFrom_snoc prog₂ (.add a sh) hval₂ ⟨ha₂, hsh_lt⟩
          refine ⟨⟨suf ++ [.shl x k, .add a sh],
              by simp [prog₂, emitOp, hsuf, List.append_assoc]⟩,
            hval₃, by simp [emitOp], fun w => ?_, fun _ nCols => ?_⟩
          · rw [emitOp_val, evalArxOp, mulByShiftAdd, shlIf, hc]
            simp only [↓reduceIte]
            have ha_keep : (evalArxProg prog₂ w).1.getD a 0 =
                (evalArxProg res₁.1 w).1.getD a 0 := by
              rw [show prog₂ = res₁.1 ++ [.shl x k] from rfl]
              exact evalArxProg_getD_append res₁.1 [.shl x k] w hspec₁.1
            rw [ha_keep, hspec₁.2.1 w, hsh_val w]
          · rw [show (emitOp prog₂ (.add a sh)).1 = prog₂ ++ [.add a sh] from rfl,
                show (emitOp prog₂ (.add a sh)).2 = prog₂.length from rfl,
                compileArxRows_snoc_last]
            simp only [compileArxOp, addRow, beq_self_eq_true, ↓reduceIte, hsh_row0 nCols,
              BitVec.xor_zero]
            rw [show prog₂ = res₁.1 ++ [.shl x k] from rfl,
                compileArxRows_getD_append nCols res₁.1 [.shl x k] hspec₁.1]
            exact hspec₁.2.2 (by omega) nCols

lemma emitMulConst_spec (c : u64) (x : Nat) (prog : List ArxOp)
    (hx : x < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitMulConst c x prog
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    res.2 < res.1.length ∧
    (∀ w, (evalArxProg res.1 w).1.getD res.2 0 = c * (evalArxProg prog w).1.getD x 0) ∧
    (∀ nCols, (compileArxRows nCols res.1).getD res.2 (fun _ => 0) 0 =
      if c.getLsbD 0 then (compileArxRows nCols prog).getD x (fun _ => 0) 0 else 0#nCols) := by
  have hloop := emitMulConstLoop_spec c x 64 prog hx hvalid
  rcases hloop with ⟨⟨suf, hsuf⟩, hval₁, hspec₁⟩
  dsimp only [emitMulConst]
  cases hacc : (emitMulConstLoop c x 64 prog none).2 with
  | some r =>
    rw [hacc] at hspec₁
    refine ⟨⟨suf, hsuf⟩, hval₁, hspec₁.1, fun w => ?_, hspec₁.2.2 (by decide)⟩
    rw [hspec₁.2.1 w, mulByShiftAdd_eq]
  | none =>
    rw [hacc] at hspec₁
    have hc0 : c.getLsbD 0 = false := hspec₁.2 (by decide)
    refine ⟨⟨suf ++ [.const 0], by simp [emitOp, hsuf, List.append_assoc]⟩,
      arxOpsValidFrom_snoc _ (.const 0) hval₁ trivial, by simp [emitOp], fun w => ?_, fun nCols => ?_⟩
    · rw [emitOp_val, ← mulByShiftAdd_eq, hspec₁.1 w]; rfl
    · rw [show (emitOp (emitMulConstLoop c x 64 prog none).1 (.const 0)).1 =
            (emitMulConstLoop c x 64 prog none).1 ++ [.const 0] from rfl,
          show (emitOp (emitMulConstLoop c x 64 prog none).1 (.const 0)).2 =
            (emitMulConstLoop c x 64 prog none).1.length from rfl,
          compileArxRows_snoc_last]
      simp [compileArxOp, constRow]
      intro h
      have hc0' : c[0] = false := hc0
      rw [hc0'] at h
      cases h

attribute [irreducible] emitMulConst

def emitMix64 (x : Nat) (prog : List ArxOp) : List ArxOp × Nat :=
  let (p1, s30) := emitOp prog (.shr x 30)
  let (p2, x1) := emitOp p1 (.xor x s30)
  let (p3, m1) := emitMulConst kMix1 x1 p2
  let (p4, s27) := emitOp p3 (.shr m1 27)
  let (p5, x2) := emitOp p4 (.xor m1 s27)
  let (p6, m2) := emitMulConst kMix2 x2 p5
  let (p7, s31) := emitOp p6 (.shr m2 31)
  emitOp p7 (.xor m2 s31)


lemma emitMix64_spec (x : Nat) (prog : List ArxOp)
    (hx : x < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitMix64 x prog
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    res.2 < res.1.length ∧
    (∀ w, (evalArxProg res.1 w).1.getD res.2 0 = mix64 ((evalArxProg prog w).1.getD x 0)) := by
  dsimp only [emitMix64]
  set p1 := (emitOp prog (.shr x 30)).1
  set s30 := (emitOp prog (.shr x 30)).2
  have hv1 : ArxOpsValidFrom p1 0 := arxOpsValidFrom_snoc prog (.shr x 30) hvalid trivial
  set p2 := (emitOp p1 (.xor x s30)).1
  set x1 := (emitOp p1 (.xor x s30)).2
  have hv2 : ArxOpsValidFrom p2 0 := arxOpsValidFrom_snoc p1 (.xor x s30) hv1 trivial
  have hx1_lt : x1 < p2.length := by simp [p2, x1, emitOp]
  obtain ⟨⟨suf3, hsuf3⟩, hv3, hm1_lt, hm1_val, -⟩ := emitMulConst_spec kMix1 x1 p2 hx1_lt hv2
  set p3 := (emitMulConst kMix1 x1 p2).1
  set m1 := (emitMulConst kMix1 x1 p2).2
  set p4 := (emitOp p3 (.shr m1 27)).1
  set s27 := (emitOp p3 (.shr m1 27)).2
  have hv4 : ArxOpsValidFrom p4 0 := arxOpsValidFrom_snoc p3 (.shr m1 27) hv3 trivial
  set p5 := (emitOp p4 (.xor m1 s27)).1
  set x2 := (emitOp p4 (.xor m1 s27)).2
  have hv5 : ArxOpsValidFrom p5 0 := arxOpsValidFrom_snoc p4 (.xor m1 s27) hv4 trivial
  have hx2_lt : x2 < p5.length := by simp [p5, x2, emitOp]
  obtain ⟨⟨suf6, hsuf6⟩, hv6, hm2_lt, hm2_val, -⟩ := emitMulConst_spec kMix2 x2 p5 hx2_lt hv5
  set p6 := (emitMulConst kMix2 x2 p5).1
  set m2 := (emitMulConst kMix2 x2 p5).2
  set p7 := (emitOp p6 (.shr m2 31)).1
  set s31 := (emitOp p6 (.shr m2 31)).2
  have hv7 : ArxOpsValidFrom p7 0 := arxOpsValidFrom_snoc p6 (.shr m2 31) hv6 trivial
  have hv8 : ArxOpsValidFrom (emitOp p7 (.xor m2 s31)).1 0 :=
    arxOpsValidFrom_snoc p7 (.xor m2 s31) hv7 trivial
  refine ⟨⟨[.shr x 30, .xor x s30] ++ suf3 ++ [.shr m1 27, .xor m1 s27] ++ suf6 ++
      [.shr m2 31, .xor m2 s31], ?_⟩, hv8, by simp [emitOp], fun w => ?_⟩
  · simp [p7, p6, hsuf6, p5, p4, p3, hsuf3, p2, p1, emitOp, List.append_assoc]
  · have hv_x1 : (evalArxProg p2 w).1.getD x1 0 =
        (evalArxProg prog w).1.getD x 0 ^^^ ((evalArxProg prog w).1.getD x 0 >>> 30) := by
      have hx1 := emitOp_val p1 (.xor x s30) w
      have hs30 := emitOp_val prog (.shr x 30) w
      have hxkeep : (evalArxProg p1 w).1.getD x 0 = (evalArxProg prog w).1.getD x 0 := by
        rw [show p1 = prog ++ [.shr x 30] from rfl]
        exact evalArxProg_getD_append prog [.shr x 30] w hx
      rw [show (evalArxProg p2 w).1.getD x1 0 =
            evalArxOp (evalArxProg p1 w).1 w (.xor x s30) from hx1, evalArxOp, hxkeep,
          show (evalArxProg p1 w).1.getD s30 0 =
            evalArxOp (evalArxProg prog w).1 w (.shr x 30) from hs30, evalArxOp]
    have hv_m1 : (evalArxProg p3 w).1.getD m1 0 =
        ((evalArxProg prog w).1.getD x 0 ^^^ ((evalArxProg prog w).1.getD x 0 >>> 30)) * kMix1 := by
      rw [hm1_val w, hv_x1, BitVec.mul_comm]
    have hv_x2 : (evalArxProg p5 w).1.getD x2 0 =
        (evalArxProg p3 w).1.getD m1 0 ^^^ ((evalArxProg p3 w).1.getD m1 0 >>> 27) := by
      have hx2 := emitOp_val p4 (.xor m1 s27) w
      have hs27 := emitOp_val p3 (.shr m1 27) w
      have hmkeep : (evalArxProg p4 w).1.getD m1 0 = (evalArxProg p3 w).1.getD m1 0 := by
        rw [show p4 = p3 ++ [.shr m1 27] from rfl]
        exact evalArxProg_getD_append p3 [.shr m1 27] w hm1_lt
      rw [show (evalArxProg p5 w).1.getD x2 0 =
            evalArxOp (evalArxProg p4 w).1 w (.xor m1 s27) from hx2, evalArxOp, hmkeep,
          show (evalArxProg p4 w).1.getD s27 0 =
            evalArxOp (evalArxProg p3 w).1 w (.shr m1 27) from hs27, evalArxOp]
    have hv_m2 : (evalArxProg p6 w).1.getD m2 0 =
        ((evalArxProg p3 w).1.getD m1 0 ^^^ ((evalArxProg p3 w).1.getD m1 0 >>> 27)) * kMix2 := by
      rw [hm2_val w, hv_x2, BitVec.mul_comm]
    have hobs := emitOp_val p7 (.xor m2 s31) w
    have hs31 := emitOp_val p6 (.shr m2 31) w
    have hmkeep : (evalArxProg p7 w).1.getD m2 0 = (evalArxProg p6 w).1.getD m2 0 := by
      rw [show p7 = p6 ++ [.shr m2 31] from rfl]
      exact evalArxProg_getD_append p6 [.shr m2 31] w hm2_lt
    rw [show (evalArxProg (emitOp p7 (.xor m2 s31)).1 w).1.getD
          (emitOp p7 (.xor m2 s31)).2 0 =
            evalArxOp (evalArxProg p7 w).1 w (.xor m2 s31) from hobs, evalArxOp, hmkeep,
        show (evalArxProg p7 w).1.getD s31 0 =
          evalArxOp (evalArxProg p6 w).1 w (.shr m2 31) from hs31, evalArxOp]
    simp only [hv_m2, hv_m1, mix64]

attribute [irreducible] emitMix64

def emitXSetSeed (wReg : Nat) (prog : List ArxOp) : List ArxOp × Nat × Nat :=
  let (p1, cSil) := emitOp prog (.const kSilver)
  let (p2, s) := emitOp p1 (.xor wReg cSil)
  let (p3, lo) := emitMix64 s p2
  let (p4, cGold) := emitOp p3 (.const kGolden)
  let (p5, sG) := emitOp p4 (.add s cGold)
  let (p6, hi) := emitMix64 sG p5
  (p6, lo, hi)

lemma emitXSetSeed_spec (wReg : Nat) (prog : List ArxOp)
    (hw : wReg < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitXSetSeed wReg prog
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    res.2.1 < res.1.length ∧
    res.2.2 < res.1.length ∧
    (∀ w, ((evalArxProg res.1 w).1.getD res.2.1 0, (evalArxProg res.1 w).1.getD res.2.2 0) =
      xSetSeed ((evalArxProg prog w).1.getD wReg 0)) := by
  dsimp only [emitXSetSeed]
  set p1 := (emitOp prog (.const kSilver)).1
  set cSil := (emitOp prog (.const kSilver)).2
  have hv1 : ArxOpsValidFrom p1 0 := arxOpsValidFrom_snoc prog (.const kSilver) hvalid trivial
  set p2 := (emitOp p1 (.xor wReg cSil)).1
  set s := (emitOp p1 (.xor wReg cSil)).2
  have hv2 : ArxOpsValidFrom p2 0 := arxOpsValidFrom_snoc p1 (.xor wReg cSil) hv1 trivial
  have hs_lt : s < p2.length := by simp [p2, s, emitOp]
  obtain ⟨⟨suf3, hsuf3⟩, hv3, hlo_lt, hlo_val⟩ := emitMix64_spec s p2 hs_lt hv2
  set p3 := (emitMix64 s p2).1
  set lo := (emitMix64 s p2).2
  set p4 := (emitOp p3 (.const kGolden)).1
  set cGold := (emitOp p3 (.const kGolden)).2
  have hv4 : ArxOpsValidFrom p4 0 := arxOpsValidFrom_snoc p3 (.const kGolden) hv3 trivial
  have hs_p4 : s < p4.length := by simp [p4, p3, hsuf3, emitOp]; omega
  have hcG_p4 : cGold < p4.length := by simp [p4, cGold, emitOp]
  set p5 := (emitOp p4 (.add s cGold)).1
  set sG := (emitOp p4 (.add s cGold)).2
  have hv5 : ArxOpsValidFrom p5 0 := arxOpsValidFrom_snoc p4 (.add s cGold) hv4 ⟨hs_p4, hcG_p4⟩
  have hsG_lt : sG < p5.length := by simp [p5, sG, emitOp]
  obtain ⟨⟨suf6, hsuf6⟩, hv6, hhi_lt, hhi_val⟩ := emitMix64_spec sG p5 hsG_lt hv5
  set p6 := (emitMix64 sG p5).1
  set hi := (emitMix64 sG p5).2
  have hp6_p3 : p6 = p3 ++ ([.const kGolden, .add s cGold] ++ suf6) := by
    simp [p6, hsuf6, p5, p4, emitOp, List.append_assoc]
  have hlo_p6 : lo < p6.length := by rw [hp6_p3, List.length_append]; omega
  refine ⟨⟨[.const kSilver, .xor wReg cSil] ++ suf3 ++ [.const kGolden, .add s cGold] ++ suf6, ?_⟩,
    hv6, hlo_p6, hhi_lt, fun w => ?_⟩
  · simp [hp6_p3, p3, hsuf3, p2, p1, emitOp, List.append_assoc]
  · have hv_s : (evalArxProg p2 w).1.getD s 0 =
        (evalArxProg prog w).1.getD wReg 0 ^^^ kSilver := by
      have hs := emitOp_val p1 (.xor wReg cSil) w
      have hc := emitOp_val prog (.const kSilver) w
      have hwkeep : (evalArxProg p1 w).1.getD wReg 0 = (evalArxProg prog w).1.getD wReg 0 := by
        rw [show p1 = prog ++ [.const kSilver] from rfl]
        exact evalArxProg_getD_append prog [.const kSilver] w hw
      rw [show (evalArxProg p2 w).1.getD s 0 =
            evalArxOp (evalArxProg p1 w).1 w (.xor wReg cSil) from hs, evalArxOp, hwkeep,
          show (evalArxProg p1 w).1.getD cSil 0 =
            evalArxOp (evalArxProg prog w).1 w (.const kSilver) from hc, evalArxOp]
    have hv_lo : (evalArxProg p6 w).1.getD lo 0 =
        mix64 ((evalArxProg prog w).1.getD wReg 0 ^^^ kSilver) := by
      rw [hp6_p3, evalArxProg_getD_append p3 _ w hlo_lt, hlo_val w, hv_s]
    have hv_sG : (evalArxProg p5 w).1.getD sG 0 =
        ((evalArxProg prog w).1.getD wReg 0 ^^^ kSilver) + kGolden := by
      have hsG := emitOp_val p4 (.add s cGold) w
      have hcG := emitOp_val p3 (.const kGolden) w
      have hskeep : (evalArxProg p4 w).1.getD s 0 = (evalArxProg p2 w).1.getD s 0 := by
        have hp4_p2 : p4 = p2 ++ (suf3 ++ [.const kGolden]) := by
          simp [p4, p3, hsuf3, emitOp, List.append_assoc]
        rw [hp4_p2]
        exact evalArxProg_getD_append p2 _ w hs_lt
      rw [show (evalArxProg p5 w).1.getD sG 0 =
            evalArxOp (evalArxProg p4 w).1 w (.add s cGold) from hsG, evalArxOp, hskeep, hv_s,
          show (evalArxProg p4 w).1.getD cGold 0 =
            evalArxOp (evalArxProg p3 w).1 w (.const kGolden) from hcG, evalArxOp]
    have hv_hi : (evalArxProg p6 w).1.getD hi 0 =
        mix64 (((evalArxProg prog w).1.getD wReg 0 ^^^ kSilver) + kGolden) := by
      rw [hhi_val w, hv_sG]
    apply Prod.ext
    · simpa [xSetSeed] using hv_lo
    · simpa [xSetSeed] using hv_hi

attribute [irreducible] emitXSetSeed

def emitNext64 (lo hi : Nat) (prog : List ArxOp) : List ArxOp × Nat × Nat × Nat :=
  let (p1, s1) := emitOp prog (.add lo hi)
  let (p2, r17) := emitOp p1 (.rotl s1 17 (by decide))
  let (p3, out) := emitOp p2 (.add r17 lo)
  let (p4, h) := emitOp p3 (.xor hi lo)
  let (p5, r49) := emitOp p4 (.rotl lo 49 (by decide))
  let (p6, t1) := emitOp p5 (.xor r49 h)
  let (p7, sh21) := emitOp p6 (.shl h 21)
  let (p8, newLo) := emitOp p7 (.xor t1 sh21)
  let (p9, newHi) := emitOp p8 (.rotl h 28 (by decide))
  (p9, out, newLo, newHi)

lemma emitNext64_spec (lo hi : Nat) (prog : List ArxOp)
    (hlo : lo < prog.length) (hhi : hi < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitNext64 lo hi prog
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    res.2.1 < res.1.length ∧
    res.2.2.1 < res.1.length ∧
    res.2.2.2 < res.1.length ∧
    (∀ w,
      let st := ((evalArxProg prog w).1.getD lo 0, (evalArxProg prog w).1.getD hi 0)
      (evalArxProg res.1 w).1.getD res.2.1 0 = next64Out st ∧
      ((evalArxProg res.1 w).1.getD res.2.2.1 0, (evalArxProg res.1 w).1.getD res.2.2.2 0) =
        next64State st) := by
  dsimp only [emitNext64]
  set p1 := (emitOp prog (.add lo hi)).1
  set s1 := (emitOp prog (.add lo hi)).2
  set p2 := (emitOp p1 (.rotl s1 17 (by decide))).1
  set r17 := (emitOp p1 (.rotl s1 17 (by decide))).2
  set p3 := (emitOp p2 (.add r17 lo)).1
  set out := (emitOp p2 (.add r17 lo)).2
  set p4 := (emitOp p3 (.xor hi lo)).1
  set h := (emitOp p3 (.xor hi lo)).2
  set p5 := (emitOp p4 (.rotl lo 49 (by decide))).1
  set r49 := (emitOp p4 (.rotl lo 49 (by decide))).2
  set p6 := (emitOp p5 (.xor r49 h)).1
  set t1 := (emitOp p5 (.xor r49 h)).2
  set p7 := (emitOp p6 (.shl h 21)).1
  set sh21 := (emitOp p6 (.shl h 21)).2
  set p8 := (emitOp p7 (.xor t1 sh21)).1
  set newLo := (emitOp p7 (.xor t1 sh21)).2
  set p9 := (emitOp p8 (.rotl h 28 (by decide))).1
  set newHi := (emitOp p8 (.rotl h 28 (by decide))).2
  have hv1 : ArxOpsValidFrom p1 0 := arxOpsValidFrom_snoc prog _ hvalid ⟨hlo, hhi⟩
  have hv2 : ArxOpsValidFrom p2 0 := arxOpsValidFrom_snoc p1 _ hv1 trivial
  have hv3 : ArxOpsValidFrom p3 0 :=
    arxOpsValidFrom_snoc p2 _ hv2 ⟨by simp [p2, r17, emitOp], by simp [p2, p1, emitOp]; omega⟩
  have hv4 : ArxOpsValidFrom p4 0 := arxOpsValidFrom_snoc p3 _ hv3 trivial
  have hv5 : ArxOpsValidFrom p5 0 := arxOpsValidFrom_snoc p4 _ hv4 trivial
  have hv6 : ArxOpsValidFrom p6 0 := arxOpsValidFrom_snoc p5 _ hv5 trivial
  have hv7 : ArxOpsValidFrom p7 0 := arxOpsValidFrom_snoc p6 _ hv6 trivial
  have hv8 : ArxOpsValidFrom p8 0 := arxOpsValidFrom_snoc p7 _ hv7 trivial
  have hv9 : ArxOpsValidFrom p9 0 := arxOpsValidFrom_snoc p8 _ hv8 trivial
  refine ⟨⟨[.add lo hi, .rotl s1 17 (by decide), .add r17 lo, .xor hi lo,
      .rotl lo 49 (by decide), .xor r49 h, .shl h 21, .xor t1 sh21, .rotl h 28 (by decide)],
      by simp [p9, p8, p7, p6, p5, p4, p3, p2, p1, emitOp, List.append_assoc]⟩,
    hv9, by simp [p9, p8, p7, p6, p5, p4, p3, out, emitOp],
    by simp [p9, p8, newLo, emitOp], by simp [p9, newHi, emitOp], fun w => ?_⟩
  have h_s1 : (evalArxProg p1 w).1.getD s1 0 =
      (evalArxProg prog w).1.getD lo 0 + (evalArxProg prog w).1.getD hi 0 := by
    rw [emitOp_val]; rfl
  have h_r17 : (evalArxProg p2 w).1.getD r17 0 =
      rotl ((evalArxProg prog w).1.getD lo 0 + (evalArxProg prog w).1.getD hi 0) 17 := by
    rw [emitOp_val]; simp only [evalArxOp, h_s1]
  have h_out : (evalArxProg p3 w).1.getD out 0 =
      rotl ((evalArxProg prog w).1.getD lo 0 + (evalArxProg prog w).1.getD hi 0) 17 +
        (evalArxProg prog w).1.getD lo 0 := by
    rw [emitOp_val]; simp only [evalArxOp, h_r17]
    have hp2 : p2 = prog ++ [.add lo hi, .rotl s1 17 (by decide)] := by
      simp [p2, p1, emitOp, List.append_assoc]
    rw [hp2, evalArxProg_getD_append prog _ w hlo]
  have h_h : (evalArxProg p4 w).1.getD h 0 =
      (evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0 := by
    rw [emitOp_val]; simp only [evalArxOp]
    have hp3 : p3 = prog ++ [.add lo hi, .rotl s1 17 (by decide), .add r17 lo] := by
      simp [p3, p2, p1, emitOp, List.append_assoc]
    rw [hp3, evalArxProg_getD_append prog _ w hhi, evalArxProg_getD_append prog _ w hlo]
  have h_r49 : (evalArxProg p5 w).1.getD r49 0 =
      rotl ((evalArxProg prog w).1.getD lo 0) 49 := by
    rw [emitOp_val]; simp only [evalArxOp]
    have hp4 : p4 = prog ++ [.add lo hi, .rotl s1 17 (by decide), .add r17 lo, .xor hi lo] := by
      simp [p4, p3, p2, p1, emitOp, List.append_assoc]
    rw [hp4, evalArxProg_getD_append prog _ w hlo]
  have h_t1 : (evalArxProg p6 w).1.getD t1 0 =
      rotl ((evalArxProg prog w).1.getD lo 0) 49 ^^^
        ((evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0) := by
    rw [emitOp_val]; simp only [evalArxOp, h_r49]
    rw [show p5 = p4 ++ [.rotl lo 49 (by decide)] from rfl,
        evalArxProg_getD_append p4 _ w (by simp [p4, h, emitOp]), h_h]
  have h_sh21 : (evalArxProg p7 w).1.getD sh21 0 =
      ((evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0) <<< 21 := by
    rw [emitOp_val]; simp only [evalArxOp]
    have hp6 : p6 = p4 ++ [.rotl lo 49 (by decide), .xor r49 h] := by
      simp [p6, p5, emitOp, List.append_assoc]
    rw [hp6, evalArxProg_getD_append p4 _ w (by simp [p4, h, emitOp]), h_h]
  have h_newLo : (evalArxProg p8 w).1.getD newLo 0 =
      rotl ((evalArxProg prog w).1.getD lo 0) 49 ^^^
        ((evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0) ^^^
        (((evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0) <<< 21) := by
    rw [emitOp_val]; simp only [evalArxOp, h_sh21]
    rw [show p7 = p6 ++ [.shl h 21] from rfl,
        evalArxProg_getD_append p6 _ w (by simp [p6, t1, emitOp]), h_t1]
  have h_newHi : (evalArxProg p9 w).1.getD newHi 0 =
      rotl ((evalArxProg prog w).1.getD hi 0 ^^^ (evalArxProg prog w).1.getD lo 0) 28 := by
    rw [emitOp_val]; simp only [evalArxOp]
    have hp8 : p8 = p4 ++ [.rotl lo 49 (by decide), .xor r49 h, .shl h 21, .xor t1 sh21] := by
      simp [p8, p7, p6, p5, emitOp, List.append_assoc]
    rw [hp8, evalArxProg_getD_append p4 _ w (by simp [p4, h, emitOp]), h_h]
  constructor
  · have hp9 : p9 = p3 ++ [.xor hi lo, .rotl lo 49 (by decide), .xor r49 h,
        .shl h 21, .xor t1 sh21, .rotl h 28 (by decide)] := by
      simp [p9, p8, p7, p6, p5, p4, emitOp, List.append_assoc]
    rw [hp9, evalArxProg_getD_append p3 _ w (by simp [p3, out, emitOp]), h_out]
    rfl
  · rw [show p9 = p8 ++ [.rotl h 28 (by decide)] from rfl,
        evalArxProg_getD_append p8 _ w (by simp [p8, newLo, emitOp]), h_newLo]
    rw [show (evalArxProg (p8 ++ [.rotl h 28 (by decide)]) w).1.getD newHi 0 =
          (evalArxProg p9 w).1.getD newHi 0 from rfl, h_newHi]
    rfl

attribute [irreducible] emitNext64

def emitNextLongJ (o1 o2 : Nat) (prog : List ArxOp) : List ArxOp × Nat :=
  let (p1, hi32) := emitOp prog (.signExt32Shl32 o1)
  let (p2, lo32) := emitOp p1 (.signExt32 o2)
  emitOp p2 (.add hi32 lo32)

lemma emitNextLongJ_spec (o1 o2 : Nat) (prog : List ArxOp)
    (_ho1 : o1 < prog.length) (ho2 : o2 < prog.length) (hvalid : ArxOpsValidFrom prog 0) :
    let res := emitNextLongJ o1 o2 prog
    (∃ suf, res.1 = prog ++ suf) ∧
    ArxOpsValidFrom res.1 0 ∧
    res.2 < res.1.length ∧
    (∀ w, (evalArxProg res.1 w).1.getD res.2 0 =
      nextLongJOf ((evalArxProg prog w).1.getD o1 0) ((evalArxProg prog w).1.getD o2 0)) := by
  dsimp only [emitNextLongJ]
  set p1 := (emitOp prog (.signExt32Shl32 o1)).1
  set hi32 := (emitOp prog (.signExt32Shl32 o1)).2
  set p2 := (emitOp p1 (.signExt32 o2)).1
  set lo32 := (emitOp p1 (.signExt32 o2)).2
  have hv1 : ArxOpsValidFrom p1 0 := arxOpsValidFrom_snoc prog _ hvalid trivial
  have hv2 : ArxOpsValidFrom p2 0 := arxOpsValidFrom_snoc p1 _ hv1 trivial
  have hv3 : ArxOpsValidFrom (emitOp p2 (.add hi32 lo32)).1 0 :=
    arxOpsValidFrom_snoc p2 _ hv2 ⟨by simp [p2, p1, hi32, emitOp], by simp [p2, lo32, emitOp]⟩
  refine ⟨⟨[.signExt32Shl32 o1, .signExt32 o2, .add hi32 lo32],
      by simp [p2, p1, emitOp, List.append_assoc]⟩,
    hv3, by simp [emitOp], fun w => ?_⟩
  have hadd := emitOp_val p2 (.add hi32 lo32) w
  have hhiOp := emitOp_val prog (.signExt32Shl32 o1) w
  have hloOp := emitOp_val p1 (.signExt32 o2) w
  have hhiKeep : (evalArxProg p2 w).1.getD hi32 0 = (evalArxProg p1 w).1.getD hi32 0 := by
    rw [show p2 = p1 ++ [.signExt32 o2] from rfl]
    exact evalArxProg_getD_append p1 [.signExt32 o2] w (by simp [p1, hi32, emitOp])
  have hloKeep : (evalArxProg p1 w).1.getD o2 0 = (evalArxProg prog w).1.getD o2 0 := by
    rw [show p1 = prog ++ [.signExt32Shl32 o1] from rfl]
    exact evalArxProg_getD_append prog [.signExt32Shl32 o1] w ho2
  rw [show (evalArxProg (emitOp p2 (.add hi32 lo32)).1 w).1.getD
        (emitOp p2 (.add hi32 lo32)).2 0 =
          evalArxOp (evalArxProg p2 w).1 w (.add hi32 lo32) from hadd, evalArxOp, hhiKeep,
      show (evalArxProg p1 w).1.getD hi32 0 =
        evalArxOp (evalArxProg prog w).1 w (.signExt32Shl32 o1) from hhiOp, evalArxOp,
      show (evalArxProg p2 w).1.getD lo32 0 =
        evalArxOp (evalArxProg p1 w).1 w (.signExt32 o2) from hloOp, evalArxOp, hloKeep]
  rfl

attribute [irreducible] emitNextLongJ

lemma coordMix_eq_shl4 (chunkX chunkZ a b w : u64) :
    coordMix chunkX chunkZ a b w = ((chunkX * a + chunkZ * b) <<< 4) ^^^ w := by
  unfold coordMix
  congr 1
  rw [← u64_mul_16, BitVec.mul_add, BitVec.mul_assoc, BitVec.mul_assoc]

def decoP0 : List ArxOp := (emitOp [] .seed).1
def decoWReg : Nat := (emitOp [] .seed).2
def decoP1 : List ArxOp := (emitXSetSeed decoWReg decoP0).1
def decoLo0 : Nat := (emitXSetSeed decoWReg decoP0).2.1
def decoHi0 : Nat := (emitXSetSeed decoWReg decoP0).2.2
def decoP2 : List ArxOp := (emitNext64 decoLo0 decoHi0 decoP1).1
def decoO1 : Nat := (emitNext64 decoLo0 decoHi0 decoP1).2.1
def decoLo1 : Nat := (emitNext64 decoLo0 decoHi0 decoP1).2.2.1
def decoHi1 : Nat := (emitNext64 decoLo0 decoHi0 decoP1).2.2.2
def decoP3 : List ArxOp := (emitNext64 decoLo1 decoHi1 decoP2).1
def decoO2 : Nat := (emitNext64 decoLo1 decoHi1 decoP2).2.1
def decoLo2 : Nat := (emitNext64 decoLo1 decoHi1 decoP2).2.2.1
def decoHi2 : Nat := (emitNext64 decoLo1 decoHi1 decoP2).2.2.2
def decoP4 : List ArxOp := (emitNext64 decoLo2 decoHi2 decoP3).1
def decoO3 : Nat := (emitNext64 decoLo2 decoHi2 decoP3).2.1
def decoLo3 : Nat := (emitNext64 decoLo2 decoHi2 decoP3).2.2.1
def decoHi3 : Nat := (emitNext64 decoLo2 decoHi2 decoP3).2.2.2
def decoP5 : List ArxOp := (emitNext64 decoLo3 decoHi3 decoP4).1
def decoO4 : Nat := (emitNext64 decoLo3 decoHi3 decoP4).2.1
def decoP6 : List ArxOp := (emitNextLongJ decoO1 decoO2 decoP5).1
def decoNjA : Nat := (emitNextLongJ decoO1 decoO2 decoP5).2
def decoP7 : List ArxOp := (emitOp decoP6 (.or1 decoNjA)).1
def decoA : Nat := (emitOp decoP6 (.or1 decoNjA)).2
def decoP8 : List ArxOp := (emitNextLongJ decoO3 decoO4 decoP7).1
def decoNjB : Nat := (emitNextLongJ decoO3 decoO4 decoP7).2
def decoP9 : List ArxOp := (emitOp decoP8 (.or1 decoNjB)).1
def decoB : Nat := (emitOp decoP8 (.or1 decoNjB)).2
def decoP10 (chunkX : u64) : List ArxOp := (emitMulConst chunkX decoA decoP9).1
def decoXa (chunkX : u64) : Nat := (emitMulConst chunkX decoA decoP9).2
def decoP11 (chunkX chunkZ : u64) : List ArxOp :=
  (emitMulConst chunkZ decoB (decoP10 chunkX)).1
def decoZb (chunkX chunkZ : u64) : Nat := (emitMulConst chunkZ decoB (decoP10 chunkX)).2
def decoP12 (chunkX chunkZ : u64) : List ArxOp :=
  (emitOp (decoP11 chunkX chunkZ) (.add (decoXa chunkX) (decoZb chunkX chunkZ))).1
def decoSum (chunkX chunkZ : u64) : Nat :=
  (emitOp (decoP11 chunkX chunkZ) (.add (decoXa chunkX) (decoZb chunkX chunkZ))).2
def decoP13 (chunkX chunkZ : u64) : List ArxOp :=
  (emitOp (decoP12 chunkX chunkZ) (.shl (decoSum chunkX chunkZ) 4)).1
def decoSh4 (chunkX chunkZ : u64) : Nat :=
  (emitOp (decoP12 chunkX chunkZ) (.shl (decoSum chunkX chunkZ) 4)).2
def decoP14 (chunkX chunkZ : u64) : List ArxOp :=
  (emitOp (decoP13 chunkX chunkZ) (.xor (decoSh4 chunkX chunkZ) decoWReg)).1
def decoObs (chunkX chunkZ : u64) : Nat :=
  (emitOp (decoP13 chunkX chunkZ) (.xor (decoSh4 chunkX chunkZ) decoWReg)).2

attribute [irreducible] decoP0 decoWReg decoP1 decoLo0 decoHi0
attribute [irreducible] decoP2 decoO1 decoLo1 decoHi1
attribute [irreducible] decoP3 decoO2 decoLo2 decoHi2
attribute [irreducible] decoP4 decoO3 decoLo3 decoHi3
attribute [irreducible] decoP5 decoO4 decoP6 decoNjA decoP7 decoA
attribute [irreducible] decoP8 decoNjB decoP9 decoB
attribute [irreducible] decoP10 decoXa decoP11 decoZb
attribute [irreducible] decoP12 decoSum decoP13 decoSh4 decoP14 decoObs

lemma decoP0_eq : decoP0 = (emitOp [] .seed).1 := by unfold decoP0; rfl
lemma decoWReg_eq : decoWReg = (emitOp [] .seed).2 := by unfold decoWReg; rfl
lemma decoP1_eq : decoP1 = (emitXSetSeed decoWReg decoP0).1 := by unfold decoP1; rfl
lemma decoLo0_eq : decoLo0 = (emitXSetSeed decoWReg decoP0).2.1 := by unfold decoLo0; rfl
lemma decoHi0_eq : decoHi0 = (emitXSetSeed decoWReg decoP0).2.2 := by unfold decoHi0; rfl
lemma decoP2_eq : decoP2 = (emitNext64 decoLo0 decoHi0 decoP1).1 := by unfold decoP2; rfl
lemma decoO1_eq : decoO1 = (emitNext64 decoLo0 decoHi0 decoP1).2.1 := by unfold decoO1; rfl
lemma decoLo1_eq : decoLo1 = (emitNext64 decoLo0 decoHi0 decoP1).2.2.1 := by unfold decoLo1; rfl
lemma decoHi1_eq : decoHi1 = (emitNext64 decoLo0 decoHi0 decoP1).2.2.2 := by unfold decoHi1; rfl
lemma decoP3_eq : decoP3 = (emitNext64 decoLo1 decoHi1 decoP2).1 := by unfold decoP3; rfl
lemma decoO2_eq : decoO2 = (emitNext64 decoLo1 decoHi1 decoP2).2.1 := by unfold decoO2; rfl
lemma decoLo2_eq : decoLo2 = (emitNext64 decoLo1 decoHi1 decoP2).2.2.1 := by unfold decoLo2; rfl
lemma decoHi2_eq : decoHi2 = (emitNext64 decoLo1 decoHi1 decoP2).2.2.2 := by unfold decoHi2; rfl
lemma decoP4_eq : decoP4 = (emitNext64 decoLo2 decoHi2 decoP3).1 := by unfold decoP4; rfl
lemma decoO3_eq : decoO3 = (emitNext64 decoLo2 decoHi2 decoP3).2.1 := by unfold decoO3; rfl
lemma decoLo3_eq : decoLo3 = (emitNext64 decoLo2 decoHi2 decoP3).2.2.1 := by unfold decoLo3; rfl
lemma decoHi3_eq : decoHi3 = (emitNext64 decoLo2 decoHi2 decoP3).2.2.2 := by unfold decoHi3; rfl
lemma decoP5_eq : decoP5 = (emitNext64 decoLo3 decoHi3 decoP4).1 := by unfold decoP5; rfl
lemma decoO4_eq : decoO4 = (emitNext64 decoLo3 decoHi3 decoP4).2.1 := by unfold decoO4; rfl
lemma decoP6_eq : decoP6 = (emitNextLongJ decoO1 decoO2 decoP5).1 := by unfold decoP6; rfl
lemma decoNjA_eq : decoNjA = (emitNextLongJ decoO1 decoO2 decoP5).2 := by unfold decoNjA; rfl
lemma decoP7_eq : decoP7 = (emitOp decoP6 (.or1 decoNjA)).1 := by unfold decoP7; rfl
lemma decoA_eq : decoA = (emitOp decoP6 (.or1 decoNjA)).2 := by unfold decoA; rfl
lemma decoP8_eq : decoP8 = (emitNextLongJ decoO3 decoO4 decoP7).1 := by unfold decoP8; rfl
lemma decoNjB_eq : decoNjB = (emitNextLongJ decoO3 decoO4 decoP7).2 := by unfold decoNjB; rfl
lemma decoP9_eq : decoP9 = (emitOp decoP8 (.or1 decoNjB)).1 := by unfold decoP9; rfl
lemma decoB_eq : decoB = (emitOp decoP8 (.or1 decoNjB)).2 := by unfold decoB; rfl
lemma decoP10_eq (chunkX : u64) : decoP10 chunkX = (emitMulConst chunkX decoA decoP9).1 := by
  unfold decoP10; rfl
lemma decoXa_eq (chunkX : u64) : decoXa chunkX = (emitMulConst chunkX decoA decoP9).2 := by
  unfold decoXa; rfl
lemma decoP11_eq (chunkX chunkZ : u64) :
    decoP11 chunkX chunkZ = (emitMulConst chunkZ decoB (decoP10 chunkX)).1 := by
  unfold decoP11; rfl
lemma decoZb_eq (chunkX chunkZ : u64) :
    decoZb chunkX chunkZ = (emitMulConst chunkZ decoB (decoP10 chunkX)).2 := by
  unfold decoZb; rfl
lemma decoP12_eq (chunkX chunkZ : u64) :
    decoP12 chunkX chunkZ =
      (emitOp (decoP11 chunkX chunkZ) (.add (decoXa chunkX) (decoZb chunkX chunkZ))).1 := by
  unfold decoP12; rfl
lemma decoSum_eq (chunkX chunkZ : u64) :
    decoSum chunkX chunkZ =
      (emitOp (decoP11 chunkX chunkZ) (.add (decoXa chunkX) (decoZb chunkX chunkZ))).2 := by
  unfold decoSum; rfl
lemma decoP13_eq (chunkX chunkZ : u64) :
    decoP13 chunkX chunkZ = (emitOp (decoP12 chunkX chunkZ) (.shl (decoSum chunkX chunkZ) 4)).1 := by
  unfold decoP13; rfl
lemma decoSh4_eq (chunkX chunkZ : u64) :
    decoSh4 chunkX chunkZ = (emitOp (decoP12 chunkX chunkZ) (.shl (decoSum chunkX chunkZ) 4)).2 := by
  unfold decoSh4; rfl
lemma decoP14_eq (chunkX chunkZ : u64) :
    decoP14 chunkX chunkZ =
      (emitOp (decoP13 chunkX chunkZ) (.xor (decoSh4 chunkX chunkZ) decoWReg)).1 := by
  unfold decoP14; rfl
lemma decoObs_eq (chunkX chunkZ : u64) :
    decoObs chunkX chunkZ =
      (emitOp (decoP13 chunkX chunkZ) (.xor (decoSh4 chunkX chunkZ) decoWReg)).2 := by
  unfold decoObs; rfl

def buildDecorationProg (chunkX chunkZ : u64) : List ArxOp × Nat × Nat :=
  (decoP14 chunkX chunkZ, decoObs chunkX chunkZ, decoWReg)

def decorationProg (chunkX chunkZ : u64) : List ArxOp :=
  (buildDecorationProg chunkX chunkZ).1

lemma buildDecorationProg_spec (chunkX chunkZ : u64) :
    ArxOpsValidFrom (buildDecorationProg chunkX chunkZ).1 0 ∧
    (buildDecorationProg chunkX chunkZ).2.1 < (buildDecorationProg chunkX chunkZ).1.length ∧
    (buildDecorationProg chunkX chunkZ).2.2 = 0 ∧
    0 < (buildDecorationProg chunkX chunkZ).1.length ∧
    (∀ w, (evalArxProg (buildDecorationProg chunkX chunkZ).1 w).1.getD
      (buildDecorationProg chunkX chunkZ).2.2 0 = w) ∧
    (∀ w, (evalArxProg (buildDecorationProg chunkX chunkZ).1 w).1.getD
      (buildDecorationProg chunkX chunkZ).2.1 0 = decorationSeed w chunkX chunkZ) ∧
    (∀ nCols (i : Nat), i < 4 →
      (compileArxRows nCols (buildDecorationProg chunkX chunkZ).1).getD
        (buildDecorationProg chunkX chunkZ).2.1 (fun _ => 0) i =
        (compileArxRows nCols (buildDecorationProg chunkX chunkZ).1).getD
          (buildDecorationProg chunkX chunkZ).2.2 (fun _ => 0) i) ∧
    (∀ nCols,
      (compileArxRows nCols (buildDecorationProg chunkX chunkZ).1).getD
        (buildDecorationProg chunkX chunkZ).2.1 (fun _ => 0) 4 =
        (if chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0 then basisRow 0 0 else 0#nCols) ^^^
          (compileArxRows nCols (buildDecorationProg chunkX chunkZ).1).getD
            (buildDecorationProg chunkX chunkZ).2.2 (fun _ => 0) 4) := by
  dsimp only [buildDecorationProg]
  set p0 := decoP0
  set wReg := decoWReg
  have hw0 : wReg = 0 := by
    unfold wReg decoWReg
    rfl
  have hv0 : ArxOpsValidFrom p0 0 := by
    unfold p0 decoP0 emitOp
    trivial
  have hw_p0 : wReg < p0.length := by
    unfold p0 wReg decoP0 decoWReg
    decide
  obtain ⟨⟨s1, hs1⟩, hv1, hlo0_lt, hhi0_lt, hset⟩ := emitXSetSeed_spec wReg p0 hw_p0 hv0
  set p1 := (emitXSetSeed wReg p0).1
  set lo0 := (emitXSetSeed wReg p0).2.1
  set hi0 := (emitXSetSeed wReg p0).2.2
  obtain ⟨⟨s2, hs2⟩, hv2, ho1_lt, hlo1_lt, hhi1_lt, hst1⟩ := emitNext64_spec lo0 hi0 p1 hlo0_lt hhi0_lt hv1
  set p2 := (emitNext64 lo0 hi0 p1).1
  set o1 := (emitNext64 lo0 hi0 p1).2.1
  set lo1 := (emitNext64 lo0 hi0 p1).2.2.1
  set hi1 := (emitNext64 lo0 hi0 p1).2.2.2
  obtain ⟨⟨s3, hs3⟩, hv3, ho2_lt, hlo2_lt, hhi2_lt, hst2⟩ := emitNext64_spec lo1 hi1 p2 hlo1_lt hhi1_lt hv2
  set p3 := (emitNext64 lo1 hi1 p2).1
  set o2 := (emitNext64 lo1 hi1 p2).2.1
  set lo2 := (emitNext64 lo1 hi1 p2).2.2.1
  set hi2 := (emitNext64 lo1 hi1 p2).2.2.2
  obtain ⟨⟨s4, hs4⟩, hv4, ho3_lt, hlo3_lt, hhi3_lt, hst3⟩ := emitNext64_spec lo2 hi2 p3 hlo2_lt hhi2_lt hv3
  set p4 := (emitNext64 lo2 hi2 p3).1
  set o3 := (emitNext64 lo2 hi2 p3).2.1
  set lo3 := (emitNext64 lo2 hi2 p3).2.2.1
  set hi3 := (emitNext64 lo2 hi2 p3).2.2.2
  obtain ⟨⟨s5, hs5⟩, hv5, ho4_lt, -, -, hst4⟩ := emitNext64_spec lo3 hi3 p4 hlo3_lt hhi3_lt hv4
  set p5 := (emitNext64 lo3 hi3 p4).1
  set o4 := (emitNext64 lo3 hi3 p4).2.1
  have ho1_p5 : o1 < p5.length := by simp [p5, hs5, p4, hs4, p3, hs3]; omega
  have ho2_p5 : o2 < p5.length := by simp [p5, hs5, p4, hs4]; omega
  obtain ⟨⟨s6, hs6⟩, hv6, hnjA_lt, hnjA_val⟩ := emitNextLongJ_spec o1 o2 p5 ho1_p5 ho2_p5 hv5
  set p6 := (emitNextLongJ o1 o2 p5).1
  set njA := (emitNextLongJ o1 o2 p5).2
  set p7 := (emitOp p6 (.or1 njA)).1
  set a := (emitOp p6 (.or1 njA)).2
  have hv7 : ArxOpsValidFrom p7 0 := arxOpsValidFrom_snoc p6 (.or1 njA) hv6 trivial
  have ho3_p7 : o3 < p7.length := by simp [p7, emitOp, p6, hs6, p5, hs5]; omega
  have ho4_p7 : o4 < p7.length := by simp [p7, emitOp, p6, hs6]; omega
  obtain ⟨⟨s8, hs8⟩, hv8, hnjB_lt, hnjB_val⟩ := emitNextLongJ_spec o3 o4 p7 ho3_p7 ho4_p7 hv7
  set p8 := (emitNextLongJ o3 o4 p7).1
  set njB := (emitNextLongJ o3 o4 p7).2
  set p9 := (emitOp p8 (.or1 njB)).1
  set b := (emitOp p8 (.or1 njB)).2
  have hv9 : ArxOpsValidFrom p9 0 := arxOpsValidFrom_snoc p8 (.or1 njB) hv8 trivial
  have ha_p9 : a < p9.length := by
    have : a < p7.length := by simp [p7, a, emitOp]
    have : p7.length ≤ p9.length := by simp [p9, emitOp, p8, hs8]
    omega
  obtain ⟨⟨s10, hs10⟩, hv10, hxa_lt, hxa_val, hxa_bit0⟩ := emitMulConst_spec chunkX a p9 ha_p9 hv9
  set p10 := (emitMulConst chunkX a p9).1
  set xa := (emitMulConst chunkX a p9).2
  have hb_p10 : b < p10.length := by
    have : b < p9.length := by simp [p9, b, emitOp]
    have : p9.length ≤ p10.length := by simp [p10, hs10]
    omega
  obtain ⟨⟨s11, hs11⟩, hv11, hzb_lt, hzb_val, hzb_bit0⟩ := emitMulConst_spec chunkZ b p10 hb_p10 hv10
  set p11 := (emitMulConst chunkZ b p10).1
  set zb := (emitMulConst chunkZ b p10).2
  have hxa_p11 : xa < p11.length := by rw [hs11, List.length_append]; omega
  set p12 := (emitOp p11 (.add xa zb)).1
  set sum := (emitOp p11 (.add xa zb)).2
  have hv12 : ArxOpsValidFrom p12 0 := arxOpsValidFrom_snoc p11 (.add xa zb) hv11 ⟨hxa_p11, hzb_lt⟩
  set p13 := (emitOp p12 (.shl sum 4)).1
  set sh4 := (emitOp p12 (.shl sum 4)).2
  have hv13 : ArxOpsValidFrom p13 0 := arxOpsValidFrom_snoc p12 (.shl sum 4) hv12 trivial
  set p14 := (emitOp p13 (.xor sh4 wReg)).1
  set obs := (emitOp p13 (.xor sh4 wReg)).2
  have hv14 : ArxOpsValidFrom p14 0 := arxOpsValidFrom_snoc p13 (.xor sh4 wReg) hv13 trivial
  have hp0 : p0 = decoP0 := rfl
  have hwreg : wReg = decoWReg := rfl
  have hp1 : p1 = decoP1 := by
    change (emitXSetSeed wReg p0).1 = decoP1
    rw [hwreg, hp0, decoP1_eq]
  have hlo0 : lo0 = decoLo0 := by
    change (emitXSetSeed wReg p0).2.1 = decoLo0
    rw [hwreg, hp0, decoLo0_eq]
  have hhi0 : hi0 = decoHi0 := by
    change (emitXSetSeed wReg p0).2.2 = decoHi0
    rw [hwreg, hp0, decoHi0_eq]
  have hp2 : p2 = decoP2 := by
    change (emitNext64 lo0 hi0 p1).1 = decoP2
    rw [hlo0, hhi0, hp1, decoP2_eq]
  have ho1 : o1 = decoO1 := by
    change (emitNext64 lo0 hi0 p1).2.1 = decoO1
    rw [hlo0, hhi0, hp1, decoO1_eq]
  have hlo1 : lo1 = decoLo1 := by
    change (emitNext64 lo0 hi0 p1).2.2.1 = decoLo1
    rw [hlo0, hhi0, hp1, decoLo1_eq]
  have hhi1 : hi1 = decoHi1 := by
    change (emitNext64 lo0 hi0 p1).2.2.2 = decoHi1
    rw [hlo0, hhi0, hp1, decoHi1_eq]
  have hp3 : p3 = decoP3 := by
    change (emitNext64 lo1 hi1 p2).1 = decoP3
    rw [hlo1, hhi1, hp2, decoP3_eq]
  have ho2 : o2 = decoO2 := by
    change (emitNext64 lo1 hi1 p2).2.1 = decoO2
    rw [hlo1, hhi1, hp2, decoO2_eq]
  have hlo2 : lo2 = decoLo2 := by
    change (emitNext64 lo1 hi1 p2).2.2.1 = decoLo2
    rw [hlo1, hhi1, hp2, decoLo2_eq]
  have hhi2 : hi2 = decoHi2 := by
    change (emitNext64 lo1 hi1 p2).2.2.2 = decoHi2
    rw [hlo1, hhi1, hp2, decoHi2_eq]
  have hp4 : p4 = decoP4 := by
    change (emitNext64 lo2 hi2 p3).1 = decoP4
    rw [hlo2, hhi2, hp3, decoP4_eq]
  have ho3 : o3 = decoO3 := by
    change (emitNext64 lo2 hi2 p3).2.1 = decoO3
    rw [hlo2, hhi2, hp3, decoO3_eq]
  have hlo3 : lo3 = decoLo3 := by
    change (emitNext64 lo2 hi2 p3).2.2.1 = decoLo3
    rw [hlo2, hhi2, hp3, decoLo3_eq]
  have hhi3 : hi3 = decoHi3 := by
    change (emitNext64 lo2 hi2 p3).2.2.2 = decoHi3
    rw [hlo2, hhi2, hp3, decoHi3_eq]
  have hp5 : p5 = decoP5 := by
    change (emitNext64 lo3 hi3 p4).1 = decoP5
    rw [hlo3, hhi3, hp4, decoP5_eq]
  have ho4 : o4 = decoO4 := by
    change (emitNext64 lo3 hi3 p4).2.1 = decoO4
    rw [hlo3, hhi3, hp4, decoO4_eq]
  have hp6 : p6 = decoP6 := by
    change (emitNextLongJ o1 o2 p5).1 = decoP6
    rw [ho1, ho2, hp5, decoP6_eq]
  have hnjA : njA = decoNjA := by
    change (emitNextLongJ o1 o2 p5).2 = decoNjA
    rw [ho1, ho2, hp5, decoNjA_eq]
  have hp7 : p7 = decoP7 := by
    change (emitOp p6 (.or1 njA)).1 = decoP7
    rw [hp6, hnjA, decoP7_eq]
  have ha : a = decoA := by
    change (emitOp p6 (.or1 njA)).2 = decoA
    rw [hp6, hnjA, decoA_eq]
  have hp8 : p8 = decoP8 := by
    change (emitNextLongJ o3 o4 p7).1 = decoP8
    rw [ho3, ho4, hp7, decoP8_eq]
  have hnjB : njB = decoNjB := by
    change (emitNextLongJ o3 o4 p7).2 = decoNjB
    rw [ho3, ho4, hp7, decoNjB_eq]
  have hp9 : p9 = decoP9 := by
    change (emitOp p8 (.or1 njB)).1 = decoP9
    rw [hp8, hnjB, decoP9_eq]
  have hb : b = decoB := by
    change (emitOp p8 (.or1 njB)).2 = decoB
    rw [hp8, hnjB, decoB_eq]
  have hp10 : p10 = decoP10 chunkX := by
    change (emitMulConst chunkX a p9).1 = decoP10 chunkX
    rw [ha, hp9, decoP10_eq]
  have hxa : xa = decoXa chunkX := by
    change (emitMulConst chunkX a p9).2 = decoXa chunkX
    rw [ha, hp9, decoXa_eq]
  have hp11 : p11 = decoP11 chunkX chunkZ := by
    change (emitMulConst chunkZ b p10).1 = decoP11 chunkX chunkZ
    rw [hb, hp10, decoP11_eq]
  have hzb : zb = decoZb chunkX chunkZ := by
    change (emitMulConst chunkZ b p10).2 = decoZb chunkX chunkZ
    rw [hb, hp10, decoZb_eq]
  have hp12 : p12 = decoP12 chunkX chunkZ := by
    change (emitOp p11 (.add xa zb)).1 = decoP12 chunkX chunkZ
    rw [hp11, hxa, hzb, decoP12_eq]
  have hsum : sum = decoSum chunkX chunkZ := by
    change (emitOp p11 (.add xa zb)).2 = decoSum chunkX chunkZ
    rw [hp11, hxa, hzb, decoSum_eq]
  have hp13 : p13 = decoP13 chunkX chunkZ := by
    change (emitOp p12 (.shl sum 4)).1 = decoP13 chunkX chunkZ
    rw [hp12, hsum, decoP13_eq]
  have hsh4 : sh4 = decoSh4 chunkX chunkZ := by
    change (emitOp p12 (.shl sum 4)).2 = decoSh4 chunkX chunkZ
    rw [hp12, hsum, decoSh4_eq]
  have hp14 : p14 = decoP14 chunkX chunkZ := by
    change (emitOp p13 (.xor sh4 wReg)).1 = decoP14 chunkX chunkZ
    rw [hp13, hsh4, hwreg, decoP14_eq]
  have hobs : obs = decoObs chunkX chunkZ := by
    change (emitOp p13 (.xor sh4 wReg)).2 = decoObs chunkX chunkZ
    rw [hp13, hsh4, hwreg, decoObs_eq]
  have hp14_ext : ∃ suf, p14 = p0 ++ suf :=
    ⟨s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ [.or1 njA] ++ s8 ++ [.or1 njB] ++ s10 ++ s11 ++
      [.add xa zb, .shl sum 4, .xor sh4 wReg], by
      simp [p14, p13, p12, p11, hs11, p10, hs10, p9, p8, hs8, p7, p6, hs6, p5, hs5,
        p4, hs4, p3, hs3, p2, hs2, p1, hs1, emitOp, List.append_assoc]⟩
  obtain ⟨sufAll, hsufAll⟩ := hp14_ext
  have hp13_ext : ∃ suf, p13 = p0 ++ suf :=
    ⟨s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ [.or1 njA] ++ s8 ++ [.or1 njB] ++ s10 ++ s11 ++
      [.add xa zb, .shl sum 4], by
      simp [p13, p12, p11, hs11, p10, hs10, p9, p8, hs8, p7, p6, hs6, p5, hs5,
        p4, hs4, p3, hs3, p2, hs2, p1, hs1, emitOp, List.append_assoc]⟩
  obtain ⟨suf13, hsuf13⟩ := hp13_ext
  have hw_p14 : ∀ w, (evalArxProg p14 w).1.getD wReg 0 = w := fun w => by
    rw [hsufAll, evalArxProg_getD_append p0 sufAll w hw_p0]
    unfold p0 wReg decoP0 decoWReg emitOp evalArxProg
    rfl
  have hp14_pos : 0 < p14.length := by
    rw [hsufAll, List.length_append]
    have hp0_pos : 0 < p0.length := by
      unfold p0 decoP0 emitOp
      decide
    omega
  rw [← hp14, ← hobs]
  refine ⟨hv14, by simp [p14, obs, emitOp], hw0, hp14_pos,
    hw_p14, fun w => ?_, fun nCols i hi => ?_, fun nCols => ?_⟩
  · have h_w0 : (evalArxProg p0 w).1.getD wReg 0 = w := by
      unfold p0 wReg decoP0 decoWReg emitOp evalArxProg
      rfl
    have h_s0 : ((evalArxProg p1 w).1.getD lo0 0, (evalArxProg p1 w).1.getD hi0 0) = xSetSeed w := by
      have h := hset w
      rw [h_w0] at h
      exact h
    have h_o1 : (evalArxProg p2 w).1.getD o1 0 = next64Out (xSetSeed w) := by
      have h := (hst1 w).1
      rw [h_s0] at h
      exact h
    have h_s1 : ((evalArxProg p2 w).1.getD lo1 0, (evalArxProg p2 w).1.getD hi1 0) =
        next64State (xSetSeed w) := by
      have h := (hst1 w).2
      rw [h_s0] at h
      exact h
    have h_o2 : (evalArxProg p3 w).1.getD o2 0 = next64Out (next64State (xSetSeed w)) := by
      have h := (hst2 w).1
      rw [h_s1] at h
      exact h
    have h_s2 : ((evalArxProg p3 w).1.getD lo2 0, (evalArxProg p3 w).1.getD hi2 0) =
        next64State (next64State (xSetSeed w)) := by
      have h := (hst2 w).2
      rw [h_s1] at h
      exact h
    have h_o3 : (evalArxProg p4 w).1.getD o3 0 =
        next64Out (next64State (next64State (xSetSeed w))) := by
      have h := (hst3 w).1
      rw [h_s2] at h
      exact h
    have h_s3 : ((evalArxProg p4 w).1.getD lo3 0, (evalArxProg p4 w).1.getD hi3 0) =
        next64State (next64State (next64State (xSetSeed w))) := by
      have h := (hst3 w).2
      rw [h_s2] at h
      exact h
    have h_o4 : (evalArxProg p5 w).1.getD o4 0 =
        next64Out (next64State (next64State (next64State (xSetSeed w)))) := by
      have h := (hst4 w).1
      rw [h_s3] at h
      exact h
    have h_o1_p5 : (evalArxProg p5 w).1.getD o1 0 = (From2NextLongs (xSetSeed w)).1 := by
      have hp5_p2 : p5 = p2 ++ (s3 ++ s4 ++ s5) := by
        simp [p5, hs5, p4, hs4, p3, hs3, List.append_assoc]
      rw [hp5_p2, evalArxProg_getD_append p2 _ w ho1_lt, h_o1]
      rfl
    have h_o2_p5 : (evalArxProg p5 w).1.getD o2 0 = (From2NextLongs (xSetSeed w)).2 := by
      have hp5_p3 : p5 = p3 ++ (s4 ++ s5) := by simp [p5, hs5, p4, hs4, List.append_assoc]
      rw [hp5_p3, evalArxProg_getD_append p3 _ w ho2_lt, h_o2]
      rfl
    have h_o3_p7 : (evalArxProg p7 w).1.getD o3 0 =
        (From2NextLongs (next64State (next64State (xSetSeed w)))).1 := by
      have hp7_p4 : p7 = p4 ++ (s5 ++ s6 ++ [.or1 njA]) := by
        simp [p7, emitOp, p6, hs6, p5, hs5, List.append_assoc]
      rw [hp7_p4, evalArxProg_getD_append p4 _ w ho3_lt, h_o3]
      rfl
    have h_o4_p7 : (evalArxProg p7 w).1.getD o4 0 =
        (From2NextLongs (next64State (next64State (xSetSeed w)))).2 := by
      have hp7_p5 : p7 = p5 ++ (s6 ++ [.or1 njA]) := by
        simp [p7, emitOp, p6, hs6, List.append_assoc]
      rw [hp7_p5, evalArxProg_getD_append p5 _ w ho4_lt, h_o4]
      rfl
    have h_a_p7 : (evalArxProg p7 w).1.getD a 0 = (seedMultipliers w).1 := by
      rw [emitOp_val]; simp only [evalArxOp, hnjA_val w, h_o1_p5, h_o2_p5]; rfl
    have h_a_p9 : (evalArxProg p9 w).1.getD a 0 = (seedMultipliers w).1 := by
      have hp9_p7 : p9 = p7 ++ (s8 ++ [.or1 njB]) := by
        simp [p9, emitOp, p8, hs8, List.append_assoc]
      rw [hp9_p7, evalArxProg_getD_append p7 _ w (by simp [p7, a, emitOp]), h_a_p7]
    have h_b_p9 : (evalArxProg p9 w).1.getD b 0 = (seedMultipliers w).2 := by
      rw [emitOp_val]; simp only [evalArxOp, hnjB_val w, h_o3_p7, h_o4_p7]; rfl
    have h_b_p10 : (evalArxProg p10 w).1.getD b 0 = (seedMultipliers w).2 := by
      rw [hs10, evalArxProg_getD_append p9 s10 w (by simp [p9, b, emitOp]), h_b_p9]
    have h_xa_p11 : (evalArxProg p11 w).1.getD xa 0 = chunkX * (seedMultipliers w).1 := by
      rw [hs11, evalArxProg_getD_append p10 s11 w hxa_lt, hxa_val w, h_a_p9]
    have h_zb_p11 : (evalArxProg p11 w).1.getD zb 0 = chunkZ * (seedMultipliers w).2 := by
      rw [hzb_val w, h_b_p10]
    have h_sum : (evalArxProg p12 w).1.getD sum 0 =
        chunkX * (seedMultipliers w).1 + chunkZ * (seedMultipliers w).2 := by
      rw [emitOp_val]; simp only [evalArxOp, h_xa_p11, h_zb_p11]
    have h_sh4 : (evalArxProg p13 w).1.getD sh4 0 =
        (chunkX * (seedMultipliers w).1 + chunkZ * (seedMultipliers w).2) <<< 4 := by
      rw [emitOp_val]; simp only [evalArxOp, h_sum]
    rw [emitOp_val]; simp only [evalArxOp, h_sh4]
    rw [hsuf13, evalArxProg_getD_append p0 suf13 w hw_p0, h_w0,
        decorationSeed_eq_coordMix, coordMix_eq_shl4]
  · rw [show p14 = p13 ++ [.xor sh4 wReg] from rfl, show obs = p13.length from rfl,
        compileArxRows_snoc_last]
    simp only [compileArxOp, xorRow]
    rw [show p13 = p12 ++ [.shl sum 4] from rfl, show sh4 = p12.length from rfl,
        compileArxRows_snoc_last]
    simp only [compileArxOp, shlRow, show ¬ 4 ≤ i by omega, ↓reduceIte, BitVec.zero_xor]
    rw [show p12 ++ [.shl sum 4] = p13 from rfl, ← show sh4 = p12.length from rfl,
        show p13 ++ [.xor sh4 wReg] = p14 from rfl,
        hsufAll, hsuf13,
        compileArxRows_getD_append nCols p0 sufAll hw_p0,
        compileArxRows_getD_append nCols p0 suf13 hw_p0]
  · rw [show p14 = p13 ++ [.xor sh4 wReg] from rfl, show obs = p13.length from rfl,
        compileArxRows_snoc_last]
    simp only [compileArxOp, xorRow]
    have hw_row : (compileArxRows nCols p13).getD wReg (fun _ => 0) 4 =
        (compileArxRows nCols p14).getD wReg (fun _ => 0) 4 := by
      rw [hsufAll, hsuf13,
          compileArxRows_getD_append nCols p0 sufAll hw_p0,
          compileArxRows_getD_append nCols p0 suf13 hw_p0]
    rw [hw_row]
    congr 1
    rw [show p13 = p12 ++ [.shl sum 4] from rfl, show sh4 = p12.length from rfl,
        compileArxRows_snoc_last]
    simp only [compileArxOp, shlRow, show (4 : Nat) ≤ 4 from le_rfl, ↓reduceIte, Nat.sub_self]
    rw [show p12 = p11 ++ [.add xa zb] from rfl, show sum = p11.length from rfl,
        compileArxRows_snoc_last]
    simp only [compileArxOp, addRow, beq_self_eq_true, ↓reduceIte, BitVec.xor_zero]
    rw [hs11, compileArxRows_getD_append nCols p10 s11 hxa_lt, ← hs11]
    rw [hxa_bit0 nCols, hzb_bit0 nCols]
    have ha_row0 : (compileArxRows nCols p9).getD a (fun _ => 0) 0 = basisRow 0 0 := by
      have hp9_p7 : p9 = p7 ++ (s8 ++ [.or1 njB]) := by
        simp [p9, emitOp, p8, hs8, List.append_assoc]
      rw [hp9_p7, compileArxRows_getD_append nCols p7 _ (by simp [p7, a, emitOp])]
      rw [show p7 = p6 ++ [.or1 njA] from rfl, show a = p6.length from rfl,
          compileArxRows_snoc_last]
      simp [compileArxOp, or1Row]
    have hb_row0 : (compileArxRows nCols p10).getD b (fun _ => 0) 0 = basisRow 0 0 := by
      rw [hs10, compileArxRows_getD_append nCols p9 s10 (by simp [p9, b, emitOp])]
      rw [show p9 = p8 ++ [.or1 njB] from rfl, show b = p8.length from rfl,
          compileArxRows_snoc_last]
      simp [compileArxOp, or1Row]
    rw [ha_row0, hb_row0]
    cases chunkX.getLsbD 0 <;> cases chunkZ.getLsbD 0 <;> simp

def decorationObsReg (chunkX chunkZ : u64) :
    Fin ((decorationProg chunkX chunkZ).length + countAdds (decorationProg chunkX chunkZ)) :=
  ⟨(buildDecorationProg chunkX chunkZ).2.1, by
    have h := (buildDecorationProg_spec chunkX chunkZ).2.1
    simpa [decorationProg] using Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩

def decorationSeedReg (chunkX chunkZ : u64) :
    Fin ((decorationProg chunkX chunkZ).length + countAdds (decorationProg chunkX chunkZ)) :=
  ⟨0, by
    have h := (buildDecorationProg_spec chunkX chunkZ).2.2.2.1
    simpa [decorationProg] using Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩

def decorationSystem (chunkX chunkZ : u64) :
    ArxGf2System
      (((decorationProg chunkX chunkZ).length + countAdds (decorationProg chunkX chunkZ)) * 64)
      ((2 + countAdds (decorationProg chunkX chunkZ)) * 64) :=
  compileArxProg (decorationProg chunkX chunkZ)
    (decorationObsReg chunkX chunkZ) (decorationSeedReg chunkX chunkZ)

def packDecorationBasis (chunkX chunkZ w : u64) :
    BitVec ((2 + countAdds (decorationProg chunkX chunkZ)) * 64) :=
  packProgBasis (decorationProg chunkX chunkZ) w

def decorationSeedWire (chunkX chunkZ : u64) (i : Fin 64) :
    Fin (((decorationProg chunkX chunkZ).length + countAdds (decorationProg chunkX chunkZ)) * 64) :=
  progWire (decorationProg chunkX chunkZ) (decorationSeedReg chunkX chunkZ) i

def decorationObsWire (chunkX chunkZ : u64) (i : Fin 64) :
    Fin (((decorationProg chunkX chunkZ).length + countAdds (decorationProg chunkX chunkZ)) * 64) :=
  progWire (decorationProg chunkX chunkZ) (decorationObsReg chunkX chunkZ) i

lemma evalRow_decoration_seed (chunkX chunkZ w : u64) (i : Fin 64) :
    (decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w)
        (decorationSeedWire chunkX chunkZ i) = w.getLsbD i.val := by
  have hspec := buildDecorationProg_spec chunkX chunkZ
  have h0 : 0 < (decorationProg chunkX chunkZ).length := hspec.2.2.2.1
  have hw := hspec.2.2.2.2.1 w
  rw [hspec.2.2.1] at hw
  have heval := evalRow_compileArxProg_word (decorationProg chunkX chunkZ)
    (decorationObsReg chunkX chunkZ) (decorationSeedReg chunkX chunkZ)
    (decorationSeedReg chunkX chunkZ) w i
  simp only [decorationSeedReg, h0, ↓reduceIte] at heval
  exact heval.trans (by rw [decorationProg, hw])

lemma evalRow_decoration_obs (chunkX chunkZ w : u64) (i : Fin 64) :
    (decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w)
        (decorationObsWire chunkX chunkZ i) = (decorationSeed w chunkX chunkZ).getLsbD i.val := by
  have hspec := buildDecorationProg_spec chunkX chunkZ
  have hlt : (buildDecorationProg chunkX chunkZ).2.1 < (decorationProg chunkX chunkZ).length :=
    hspec.2.1
  have hobs := hspec.2.2.2.2.2.1 w
  have heval := evalRow_compileArxProg_word (decorationProg chunkX chunkZ)
    (decorationObsReg chunkX chunkZ) (decorationSeedReg chunkX chunkZ)
    (decorationObsReg chunkX chunkZ) w i
  simp only [decorationObsReg, hlt, ↓reduceIte] at heval
  exact heval.trans (by rw [decorationProg, hobs])

lemma decoration_carries_ok (chunkX chunkZ w : u64)
    {rel : CarryRel (((decorationProg chunkX chunkZ).length +
      countAdds (decorationProg chunkX chunkZ)) * 64)}
    (hrel : rel ∈ (decorationSystem chunkX chunkZ).carries) :
    rel.holds ((decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w)) :=
  compileArxProg_carries_ok (decorationProg chunkX chunkZ)
    (decorationObsReg chunkX chunkZ) (decorationSeedReg chunkX chunkZ) w
    (buildDecorationProg_spec chunkX chunkZ).1 hrel

/-- Row-level identity: for every chunk, observation bits `0..3` have the exact same
GF(2) row as world-seed bits `0..3`. -/
lemma decorationSystem_low4_row (chunkX chunkZ : u64) (i : Fin 64) (hi : i.val < 4) :
    (decorationSystem chunkX chunkZ).row (decorationObsWire chunkX chunkZ i) =
      (decorationSystem chunkX chunkZ).row (decorationSeedWire chunkX chunkZ i) := by
  have hspec := buildDecorationProg_spec chunkX chunkZ
  rw [decorationSystem, decorationObsWire, decorationSeedWire,
      row_compileArxProg_word, row_compileArxProg_word]
  simp only [progWordRows, decorationObsReg, decorationSeedReg, decorationProg,
    hspec.2.1, hspec.2.2.2.1, ↓reduceIte]
  have hrow := hspec.2.2.2.2.2.2.1 ((2 + countAdds (decorationProg chunkX chunkZ)) * 64) i.val hi
  rw [hspec.2.2.1] at hrow
  exact hrow

/-- Row-level identity at bit 4: observation bit 4 equals seed bit 4 XOR the chunk parity bit. -/
lemma decorationSystem_bit4_row (chunkX chunkZ : u64) :
    (decorationSystem chunkX chunkZ).row (decorationObsWire chunkX chunkZ ⟨4, by decide⟩) =
      (if chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0 then
        basisRow (n := (2 + countAdds (decorationProg chunkX chunkZ)) * 64) 0 0
      else 0) ^^^
      (decorationSystem chunkX chunkZ).row (decorationSeedWire chunkX chunkZ ⟨4, by decide⟩) := by
  have hspec := buildDecorationProg_spec chunkX chunkZ
  rw [decorationSystem, decorationObsWire, decorationSeedWire,
      row_compileArxProg_word, row_compileArxProg_word]
  simp only [progWordRows, decorationObsReg, decorationSeedReg, decorationProg,
    hspec.2.1, hspec.2.2.2.1, ↓reduceIte]
  have hrow := hspec.2.2.2.2.2.2.2 ((2 + countAdds (decorationProg chunkX chunkZ)) * 64)
  rw [hspec.2.2.1] at hrow
  exact hrow

/-- Row-level identity for same-parity chunks: observation bits `0..4` equal seed bits `0..4`. -/
lemma decorationSystem_low5_row (chunkX chunkZ : u64)
    (hpar : chunkX.getLsbD 0 = chunkZ.getLsbD 0) (i : Fin 64) (hi : i.val < 5) :
    (decorationSystem chunkX chunkZ).row (decorationObsWire chunkX chunkZ i) =
      (decorationSystem chunkX chunkZ).row (decorationSeedWire chunkX chunkZ i) := by
  by_cases h4 : i.val < 4
  · exact decorationSystem_low4_row chunkX chunkZ i h4
  · have hi4 : i.val = 4 := by omega
    have : i = ⟨4, by decide⟩ := Fin.ext hi4
    subst this
    rw [decorationSystem_bit4_row, hpar, Bool.xor_self]
    simp

/-- Low-4 observation identity recovered directly from the compiled row identity. -/
lemma decorationObs_low4_from_system (chunkX chunkZ w : u64) (i : Fin 64) (hi : i.val < 4) :
    (decorationObs chunkX chunkZ w).getLsbD i.val = w.getLsbD i.val := by
  rw [decorationObs, ← evalRow_decoration_obs chunkX chunkZ w i,
      ← evalRow_decoration_seed chunkX chunkZ w i,
      ArxGf2System.evalRow, ArxGf2System.evalRow,
      decorationSystem_low4_row chunkX chunkZ i hi]

/-- Low-5 observation identity for same-parity chunks recovered directly from the compiled row identity. -/
lemma decorationObs_low5_from_system (chunkX chunkZ w : u64)
    (hpar : chunkX.getLsbD 0 = chunkZ.getLsbD 0) (i : Fin 64) (hi : i.val < 5) :
    (decorationObs chunkX chunkZ w).getLsbD i.val = w.getLsbD i.val := by
  rw [decorationObs, ← evalRow_decoration_obs chunkX chunkZ w i,
      ← evalRow_decoration_seed chunkX chunkZ w i,
      ArxGf2System.evalRow, ArxGf2System.evalRow,
      decorationSystem_low5_row chunkX chunkZ hpar i hi]

/-!
## Step 2 / Step 5: Attaching a 3-gate `InvCircuit` decoder to `decorationSystem`
-/

/-- Wires of the combined white-box pipeline: the compiled `decorationSystem` PRNG trace,
the unconstrained guess bits `g_j(w)`, and the 3-gate decoder's internal gates. -/
inductive AttachedWire (chunkX chunkZ : u64) (I : InvCircuit) where
  | prng (r : Fin (((decorationProg chunkX chunkZ).length +
      countAdds (decorationProg chunkX chunkZ)) * 64))
  | guess (j : Fin (digitWidth I.rs))
  | gate (g : Fin I.c.size)

/-- Embed a wire of the decoder circuit into the combined PRNG + decoder wire space:
observation inputs map to `decorationObsWire`, guess inputs map to `.guess`, and gates to `.gate`. -/
def attachWire (chunkX chunkZ : u64) (I : InvCircuit) :
    Wire (64 + digitWidth I.rs) I.c.size → AttachedWire chunkX chunkZ I
  | .input u =>
      Fin.addCases (fun i => .prng (decorationObsWire chunkX chunkZ i))
        (fun j => .guess j) u
  | .gate g => .gate g

/-- Honest evaluation of the combined PRNG + decoder pipeline on world seed `w`. -/
def attachedTrace (chunkX chunkZ : u64) (I : InvCircuit) (w : u64) :
    AttachedWire chunkX chunkZ I → Bool
  | .prng r => (decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w) r
  | .guess j => I.digit w j
  | .gate g => I.tr w (.gate g)

lemma attachedTrace_prng_carries_ok (chunkX chunkZ : u64) (I : InvCircuit) (w : u64)
    {rel : CarryRel (((decorationProg chunkX chunkZ).length +
      countAdds (decorationProg chunkX chunkZ)) * 64)}
    (hrel : rel ∈ (decorationSystem chunkX chunkZ).carries) :
    rel.holds (fun r => attachedTrace chunkX chunkZ I w (.prng r)) :=
  decoration_carries_ok chunkX chunkZ w hrel

lemma attachedTrace_wire_eq (chunkX chunkZ : u64) (I : InvCircuit)
    (hobs : I.obs = decorationObs chunkX chunkZ) (w : u64)
    (v : Wire (64 + digitWidth I.rs) I.c.size) :
    attachedTrace chunkX chunkZ I w (attachWire chunkX chunkZ I v) = I.tr w v := by
  cases v with
  | input u =>
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · simp only [attachWire, Fin.addCases_left, attachedTrace]
      rw [evalRow_decoration_obs]
      have htr := I.tr_obs w i
      rw [hobs] at htr
      exact htr.symm
    · simp only [attachWire, Fin.addCases_right, attachedTrace]
      exact (I.tr_guess w j).symm
  | gate g => rfl

/-- Decoder attachment soundness: on every honest world seed `w`, every output wire of an
attached `InvCircuit` equals the corresponding world-seed wire of `decorationSystem`. -/
lemma attachedTrace_output_eq_seed (chunkX chunkZ : u64) (I : InvCircuit)
    (hobs : I.obs = decorationObs chunkX chunkZ) (w : u64) (k : Fin 64) :
    attachedTrace chunkX chunkZ I w (attachWire chunkX chunkZ I (I.c.outputs k)) =
      attachedTrace chunkX chunkZ I w (.prng (decorationSeedWire chunkX chunkZ k)) := by
  rw [attachedTrace_wire_eq chunkX chunkZ I hobs w (I.c.outputs k), I.tr_output w k]
  exact (evalRow_decoration_seed chunkX chunkZ w k).symm

/-!
## Parametric collision identity and white-box differential refutation
-/

/-- Parametric collision identity: whenever two world seeds produce the same top 60 bits
of `a` and `b` (equivalently, the same `16 * a` and `16 * b`), the XOR of their observations
equals the XOR of the world seeds for *every* chunk `(chunkX, chunkZ)`. -/
lemma decorationObs_xor_of_mult_collision (w₁ w₂ chunkX chunkZ : u64)
    (ha : (16 : u64) * (seedMultipliers w₁).1 = 16 * (seedMultipliers w₂).1)
    (hb : (16 : u64) * (seedMultipliers w₁).2 = 16 * (seedMultipliers w₂).2) :
    decorationObs chunkX chunkZ w₁ ^^^ decorationObs chunkX chunkZ w₂ = w₁ ^^^ w₂ := by
  simp only [decorationObs, decorationSeed_eq_multipliers]
  have h1 : (16 : u64) * chunkX * (seedMultipliers w₁).1 =
      16 * chunkX * (seedMultipliers w₂).1 := by
    calc (16 : u64) * chunkX * (seedMultipliers w₁).1
        = chunkX * (16 * (seedMultipliers w₁).1) := by
            rw [BitVec.mul_comm 16 chunkX, BitVec.mul_assoc]
      _ = chunkX * (16 * (seedMultipliers w₂).1) := by rw [ha]
      _ = 16 * chunkX * (seedMultipliers w₂).1 := by
            rw [BitVec.mul_comm 16 chunkX, BitVec.mul_assoc]
  have h2 : (16 : u64) * chunkZ * (seedMultipliers w₁).2 =
      16 * chunkZ * (seedMultipliers w₂).2 := by
    calc (16 : u64) * chunkZ * (seedMultipliers w₁).2
        = chunkZ * (16 * (seedMultipliers w₁).2) := by
            rw [BitVec.mul_comm 16 chunkZ, BitVec.mul_assoc]
      _ = chunkZ * (16 * (seedMultipliers w₂).2) := by rw [hb]
      _ = 16 * chunkZ * (seedMultipliers w₂).2 := by
            rw [BitVec.mul_comm 16 chunkZ, BitVec.mul_assoc]
  rw [h1, h2]
  set M := (16 : u64) * chunkX * (seedMultipliers w₂).1 +
    16 * chunkZ * (seedMultipliers w₂).2
  calc (M ^^^ w₁) ^^^ (M ^^^ w₂)
      = (M ^^^ M) ^^^ (w₁ ^^^ w₂) := by ac_rfl
    _ = w₁ ^^^ w₂ := by rw [BitVec.xor_self, BitVec.zero_xor]

/-- Differential evaluation on `decorationSystem`: evaluating any row on the XOR of two
honest basis vectors equals the XOR of its values on the two seeds. -/
lemma decorationSystem_diff_evalRow (chunkX chunkZ w₁ w₂ : u64)
    (r : Fin (((decorationProg chunkX chunkZ).length +
      countAdds (decorationProg chunkX chunkZ)) * 64)) :
    (decorationSystem chunkX chunkZ).evalRow
        (packDecorationBasis chunkX chunkZ w₁ ^^^ packDecorationBasis chunkX chunkZ w₂) r =
      ((decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w₁) r ^^
        (decorationSystem chunkX chunkZ).evalRow (packDecorationBasis chunkX chunkZ w₂) r) :=
  gf2Dot_xor_right _ _ _

/-- Differential refutation of any affine relation on `decorationSystem`: if a linear
combination `rowComb` of system rows has nonzero inner product with the basis differential
`packDecorationBasis w₁ ^^^ packDecorationBasis w₂`, then `gf2InnerProduct rowComb` cannot
be constant across all honest seeds `w`. -/
lemma decorationSystem_refute_const_of_diff (chunkX chunkZ w₁ w₂ : u64)
    (rowComb : BitVec ((2 + countAdds (decorationProg chunkX chunkZ)) * 64))
    (hdiff : gf2InnerProduct rowComb
      (packDecorationBasis chunkX chunkZ w₁ ^^^ packDecorationBasis chunkX chunkZ w₂) = true)
    (c : Bool) :
    ¬ (∀ w : u64, gf2InnerProduct rowComb (packDecorationBasis chunkX chunkZ w) = c) := by
  intro hall
  rw [gf2Dot_xor_right, hall w₁, hall w₂, Bool.xor_self] at hdiff
  exact Bool.false_ne_true hdiff

/-!
## Milestone: `decorationSystem 1 1` specialization and attached-decoder refutation
-/

def decorationSystem11 := decorationSystem 1 1

lemma evalRow_decoration11_seed (w : u64) (i : Fin 64) :
    decorationSystem11.evalRow (packDecorationBasis 1 1 w) (decorationSeedWire 1 1 i) =
      w.getLsbD i.val :=
  evalRow_decoration_seed 1 1 w i

lemma evalRow_decoration11_obs (w : u64) (i : Fin 64) :
    decorationSystem11.evalRow (packDecorationBasis 1 1 w) (decorationObsWire 1 1 i) =
      (decorationSeed w 1 1).getLsbD i.val :=
  evalRow_decoration_obs 1 1 w i

lemma decoration11_carries_ok (w : u64)
    {rel : CarryRel (((decorationProg 1 1).length + countAdds (decorationProg 1 1)) * 64)}
    (hrel : rel ∈ decorationSystem11.carries) :
    rel.holds (decorationSystem11.evalRow (packDecorationBasis 1 1 w)) :=
  decoration_carries_ok 1 1 w hrel

lemma decorationSystem11_low5_row (i : Fin 64) (hi : i.val < 5) :
    decorationSystem11.row (decorationObsWire 1 1 i) =
      decorationSystem11.row (decorationSeedWire 1 1 i) :=
  decorationSystem_low5_row 1 1 rfl i hi

/-- Attached-decoder milestone for `decorationSystem 1 1`: no 3-gate `InvCircuit` attached to
`decorationSystem 1 1` can recover a high world-seed bit (`k ≥ 5`) as an observation-only output. -/
lemma high_obs_output_impossible_decorationSystem11 (I : InvCircuit)
    (hobs : I.obs = decorationObs 1 1) (hsize : I.c.size ≤ 3) (hprod : I.rs.prod ≤ 2 ^ 58)
    {k : Fin 64} (hk : k ∈ outputsOf I.c .obs) (hk5 : 5 ≤ k.val) : False :=
  high_obs_output_impossible
    { toInvCircuit := I
      hsize := hsize
      hle := hprod
      hobs := hobs ▸ decorationSeed11_empirical_props }
    hk hk5

/-!
## Step 6: White-box observation refutations for a general chunk

The low observation bits are seed bits, up to the known parity correction at bit 4.
A high seed bit can therefore be flipped while those low observation bits stay put.
-/

/-- Flipping a seed bit at position `k ≥ 4` leaves every observation bit below 4 unchanged,
and those low observation bits equal the corresponding seed bits. -/
lemma decorationObs_low_twoPow_high (chunkX chunkZ : u64) {k i : Fin 64}
    (hk : 4 ≤ k.val) (hi : i.val < 4) :
    (decorationObs chunkX chunkZ (BitVec.twoPow 64 k.val)).getLsbD i.val = false ∧
      (BitVec.twoPow 64 k.val).getLsbD k.val = true := by
  refine ⟨?_, twoPow_getLsbD_self k⟩
  rw [decorationObs_low4 chunkX chunkZ _ _ hi]
  exact twoPow_getLsbD_ne (fun h => by
    have : k.val = i.val := congrArg Fin.val h
    omega)

/-- A high seed bit is not equal to any of the four readable low observation bits. -/
lemma decorationObs_highBit_ne_lowObs (chunkX chunkZ : u64) {k i : Fin 64}
    (hk : 4 ≤ k.val) (hi : i.val < 4) :
    ∃ w : u64, (decorationObs chunkX chunkZ w).getLsbD i.val ≠ w.getLsbD k.val := by
  refine ⟨BitVec.twoPow 64 k.val, ?_⟩
  obtain ⟨hobs, hseed⟩ := decorationObs_low_twoPow_high chunkX chunkZ hk hi
  rw [hobs, hseed]
  decide

/-- Same-parity chunks also copy seed bit 4, so a still higher seed bit is not that observation bit. -/
lemma decorationObs_highBit_ne_bit4 (chunkX chunkZ : u64)
    (hpar : chunkX.getLsbD 0 = chunkZ.getLsbD 0) {k : Fin 64} (hk : 5 ≤ k.val) :
    ∃ w : u64,
      (decorationObs chunkX chunkZ w).getLsbD 4 ≠ w.getLsbD k.val := by
  refine ⟨BitVec.twoPow 64 k.val, ?_⟩
  have hobs : (decorationObs chunkX chunkZ (BitVec.twoPow 64 k.val)).getLsbD 4 = false := by
    rw [decorationObs_low5 chunkX chunkZ hpar _ 4 (by decide)]
    exact twoPow_getLsbD_ne (a := ⟨4, by decide⟩) (k := k) (fun h => by
      have : k.val = 4 := congrArg Fin.val h
      omega)
  rw [hobs, twoPow_getLsbD_self]
  decide

lemma mul16_getLsbD_add4 (x : u64) (i : Nat) (hi : i < 4) :
    ((16 : u64) * x).getLsbD i = false := by
  rw [← BitVec.testBit_toNat]
  exact testBit_false_of_dvd_pow (sixteen_dvd_mul16 x) hi

lemma mul16_getLsbD_four (x : u64) : ((16 : u64) * x).getLsbD 4 = x.getLsbD 0 := by
  rw [u64_mul_16, BitVec.getLsbD_shiftLeft]
  simp

/-- Different-parity chunks set bit 4 of `16 * chunkX + 16 * chunkZ`. -/
lemma mask_bit4_of_odd_parity (chunkX chunkZ : u64)
    (hpar : chunkX.getLsbD 0 ≠ chunkZ.getLsbD 0) :
    ((16 : u64) * chunkX + 16 * chunkZ).getLsbD 4 = true := by
  have h16 : (16 : u64) * chunkX + (16 : u64) * chunkZ = (chunkX + chunkZ) <<< 4 := by
    rw [← BitVec.mul_add, u64_mul_16]
  change ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 = true
  rw [h16, BitVec.getLsbD_shiftLeft]
  simp only [show (4 : Nat) < 64 by decide, show ¬ (4 : Nat) < 4 by decide,
    decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
    BitVec.getLsbD_add (by decide : 0 < 64), BitVec.carry_zero, Bool.xor_false]
  cases hx : chunkX.getLsbD 0 <;> cases hz : chunkZ.getLsbD 0 <;> simp_all

/-- Different-parity chunks flip observation bit 4, so that bit is constantly unequal to seed bit 4
and still independent of every higher seed bit. -/
lemma decorationObs_bit4_eq_not_seed (chunkX chunkZ : u64)
    (hpar : chunkX.getLsbD 0 ≠ chunkZ.getLsbD 0) (w : u64) :
    (decorationObs chunkX chunkZ w).getLsbD 4 = !w.getLsbD 4 := by
  rw [decorationObs_getLsbD_low chunkX chunkZ w 4 (by decide),
    mask_bit4_of_odd_parity chunkX chunkZ hpar]
  cases w.getLsbD 4 <;> rfl

lemma decorationObs_highBit_ne_flipped_bit4 (chunkX chunkZ : u64)
    (hpar : chunkX.getLsbD 0 ≠ chunkZ.getLsbD 0) {k : Fin 64} (_hk : 5 ≤ k.val) :
    ∃ w : u64,
      (decorationObs chunkX chunkZ w).getLsbD 4 ≠ w.getLsbD k.val := by
  refine ⟨0, ?_⟩
  rw [decorationObs_bit4_eq_not_seed chunkX chunkZ hpar]
  simp

/-- On an honest seed, the attached decoder output wire equals the corresponding seed wire. -/
lemma attached_output_eq_seed_wire (chunkX chunkZ : u64) (I : InvCircuit)
    (hobs : I.obs = decorationObs chunkX chunkZ) (w : u64) (k : Fin 64) :
    attachedTrace chunkX chunkZ I w (attachWire chunkX chunkZ I (I.c.outputs k)) =
      w.getLsbD k.val := by
  rw [attachedTrace_output_eq_seed chunkX chunkZ I hobs w k, attachedTrace,
    evalRow_decoration_seed]

/-!
## General bridge and parametric low-5 / bit-5 white-box refutations
-/

/-- Same-parity chunks with even observation properties cannot be decoded with 3 gates and `2^58` guesses. -/
theorem decoration_3_2pow58_impossible_of_even
    (chunkX chunkZ : u64) (hprops : EvenParityObsProps (decorationObs chunkX chunkZ)) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) :=
  evenParity_3_2pow58_impossible (decorationObs chunkX chunkZ) hprops

/-- Different-parity chunks with odd observation properties cannot be decoded with 3 gates and `2^58` guesses. -/
theorem decoration_3_2pow58_impossible_of_odd
    (chunkX chunkZ : u64) (hprops : OddParityObsProps (decorationObs chunkX chunkZ)) :
    ¬ DecorationSeedTheorem chunkX chunkZ 3 (2 ^ 58) :=
  oddParity_3_2pow58_impossible (decorationObs chunkX chunkZ) hprops

/-- Bit 4 of `decorationObs` recovered directly from `decorationSystem_bit4_row`:
it equals seed bit 4 XOR the chunk-coordinate parity bit. -/
lemma decorationObs_bit4_from_system (chunkX chunkZ w : u64) :
    (decorationObs chunkX chunkZ w).getLsbD 4 =
      ((chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) ^^ w.getLsbD 4) := by
  have hobs := evalRow_decoration_obs chunkX chunkZ w ⟨4, by decide⟩
  have hseed := evalRow_decoration_seed chunkX chunkZ w ⟨4, by decide⟩
  have hrow := decorationSystem_bit4_row chunkX chunkZ
  have hone := packProgBasis_one (decorationProg chunkX chunkZ) w
  have hseed' :
      gf2InnerProduct
        ((decorationSystem chunkX chunkZ).row (decorationSeedWire chunkX chunkZ ⟨4, by decide⟩))
        (packDecorationBasis chunkX chunkZ w) = w.getLsbD 4 := by
    simpa [ArxGf2System.evalRow] using hseed
  rw [decorationObs, ← hobs, ArxGf2System.evalRow, hrow, gf2Dot_xor, hseed']
  cases hp : chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0
  · simp [gf2Dot_zero]
  · simp [packDecorationBasis, hone]

/-- For every chunk `(chunkX, chunkZ)`, any assignment to seed bits `5..63` and any desired
5-bit pattern on observation bits `0..4` can be realized simultaneously by an explicit seed. -/
lemma decorationObs_exists_hiAssign_lowObs (chunkX chunkZ : u64)
    (hiAssign : Fin 64 → Bool) (pat : Fin 5 → Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = hiAssign p) ∧
      (∀ i : Fin 5, (decorationObs chunkX chunkZ w).getLsbD i.val = pat i) := by
  let w : u64 := BitVec.ofFnLE fun i : Fin 64 =>
    if h4 : i.val < 4 then pat ⟨i.val, by omega⟩
    else if i.val = 4 then pat ⟨4, by decide⟩ ^^ (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)
    else hiAssign i
  refine ⟨w, fun p hp => ?_, fun i => ?_⟩
  · simp only [w, BitVec.getLsbD_ofFnLE, p.isLt, ↓reduceDIte,
      show ¬ p.val < 4 by omega, show ¬ p.val = 4 by omega, ↓reduceIte]
  · by_cases h4 : i.val < 4
    · rw [decorationObs_low4_from_system chunkX chunkZ w ⟨i.val, by omega⟩ h4]
      simp only [w, BitVec.getLsbD_ofFnLE, show i.val < 64 by omega, ↓reduceDIte, h4]
    · have hi4 : i.val = 4 := by omega
      have hi_eq : i = ⟨4, by decide⟩ := Fin.ext hi4
      subst hi_eq
      rw [decorationObs_bit4_from_system]
      simp only [w, BitVec.getLsbD_ofFnLE, show (4 : Nat) < 64 by decide, ↓reduceDIte,
        show ¬ (4 : Nat) < 4 by decide, ↓reduceIte]
      exact (by decide : ∀ p b : Bool, (b ^^ (p ^^ b)) = p) _ _

/-- For every chunk `(chunkX, chunkZ)`, no Boolean function of observation bits `0..4` alone
can equal any high seed bit `k ≥ 5` (regardless of circuit size). -/
lemma decorationObs_lowFn_ne_highBit (chunkX chunkZ : u64)
    (f : (Fin 5 → Bool) → Bool) {k : Fin 64} (hk : 5 ≤ k.val) :
    ∃ w : u64,
      f (fun i => (decorationObs chunkX chunkZ w).getLsbD i.val) ≠ w.getLsbD k.val := by
  let pat : Fin 5 → Bool := fun _ => false
  obtain ⟨w0, hw0_hi, hw0_obs⟩ := decorationObs_exists_hiAssign_lowObs chunkX chunkZ (fun _ => false) pat
  obtain ⟨w1, hw1_hi, hw1_obs⟩ := decorationObs_exists_hiAssign_lowObs chunkX chunkZ (fun _ => true) pat
  have hobs_eq : (fun i : Fin 5 => (decorationObs chunkX chunkZ w0).getLsbD i.val) =
      (fun i : Fin 5 => (decorationObs chunkX chunkZ w1).getLsbD i.val) := by
    funext i; rw [hw0_obs i, hw1_obs i]
  by_cases hf : f (fun i => (decorationObs chunkX chunkZ w0).getLsbD i.val) = false
  · refine ⟨w1, ?_⟩
    rw [← hobs_eq, hf, hw1_hi k hk]
    decide
  · refine ⟨w0, ?_⟩
    rw [hw0_hi k hk]
    exact hf

/-- For every chunk `(chunkX, chunkZ)`, no Boolean function of observation bits `0..4` alone
can equal the XOR of two distinct high seed bits `a, b ≥ 5`. -/
lemma decorationObs_lowFn_ne_xor_highBits (chunkX chunkZ : u64)
    (f : (Fin 5 → Bool) → Bool) {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) :
    ∃ w : u64,
      f (fun i => (decorationObs chunkX chunkZ w).getLsbD i.val) ≠
        (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  let pat : Fin 5 → Bool := fun _ => false
  obtain ⟨w0, hw0_hi, hw0_obs⟩ := decorationObs_exists_hiAssign_lowObs chunkX chunkZ (fun _ => false) pat
  obtain ⟨w1, hw1_hi, hw1_obs⟩ :=
    decorationObs_exists_hiAssign_lowObs chunkX chunkZ (fun p => decide (p = a)) pat
  have hobs_eq : (fun i : Fin 5 => (decorationObs chunkX chunkZ w0).getLsbD i.val) =
      (fun i : Fin 5 => (decorationObs chunkX chunkZ w1).getLsbD i.val) := by
    funext i; rw [hw0_obs i, hw1_obs i]
  by_cases hf : f (fun i => (decorationObs chunkX chunkZ w0).getLsbD i.val) = false
  · refine ⟨w1, ?_⟩
    rw [← hobs_eq, hf, hw1_hi a ha, hw1_hi b hb, decide_eq_true rfl, decide_eq_false hab.symm]
    decide
  · refine ⟨w0, ?_⟩
    rw [hw0_hi a ha, hw0_hi b hb, Bool.xor_false]
    exact hf

/-- Algebraic bit-1 formula for `X * a + Z * b` when `a` and `b` are odd. -/
lemma mul_add_mul_getLsbD_one (X Z a b : u64)
    (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (X * a + Z * b).getLsbD 1 =
      ((X.getLsbD 1 ^^ Z.getLsbD 1 ^^ (X.getLsbD 0 && Z.getLsbD 0)) ^^
        ((X.getLsbD 0 && a.getLsbD 1) ^^ (Z.getLsbD 0 && b.getLsbD 1))) := by
  have hbit0 : ∀ u : u64, u.getLsbD 0 = decide (u.toNat % 4 % 2 = 1) := fun u => by
    rw [← BitVec.testBit_toNat, Nat.testBit_zero]
    have : u.toNat % 4 % 2 = u.toNat % 2 := by omega
    rw [this]
  have hbit1 : ∀ u : u64, u.getLsbD 1 = decide (u.toNat % 4 / 2 = 1) := fun u => by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have : u.toNat / 2 ^ 1 % 2 = u.toNat % 4 / 2 := by omega
    rw [this]
  have hmod4 : (X * a + Z * b).toNat % 4 =
      ((X.toNat % 4) * (a.toNat % 4) + (Z.toNat % 4) * (b.toNat % 4)) % 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    have h4 : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h4, Nat.add_mod,
        Nat.mod_mod_of_dvd _ h4, Nat.mod_mod_of_dvd _ h4,
        Nat.mul_mod X.toNat a.toNat 4, Nat.mul_mod Z.toNat b.toNat 4,
        ← Nat.add_mod]
  rw [hbit1 (X * a + Z * b), hmod4,
      hbit1 X, hbit1 Z, hbit0 X, hbit0 Z, hbit1 a, hbit1 b]
  rw [hbit0 a, decide_eq_true_iff] at ha
  rw [hbit0 b, decide_eq_true_iff] at hb
  have hfin : ∀ x z u v : Fin 4, u.val % 2 = 1 → v.val % 2 = 1 →
      decide ((x.val * u.val + z.val * v.val) % 4 / 2 = 1) =
        ((decide (x.val / 2 = 1) ^^ decide (z.val / 2 = 1) ^^
          (decide (x.val % 2 = 1) && decide (z.val % 2 = 1))) ^^
          ((decide (x.val % 2 = 1) && decide (u.val / 2 = 1)) ^^
            (decide (z.val % 2 = 1) && decide (v.val / 2 = 1)))) := by
    decide
  exact hfin ⟨X.toNat % 4, Nat.mod_lt _ (by decide)⟩ ⟨Z.toNat % 4, Nat.mod_lt _ (by decide)⟩
    ⟨a.toNat % 4, Nat.mod_lt _ (by decide)⟩ ⟨b.toNat % 4, Nat.mod_lt _ (by decide)⟩ ha hb

/-- Exact white-box formula for observation bit 5 of `decorationObs chunkX chunkZ w`:
it separates into a chunk-only constant, a linear combination of `a(w)[1]` and `b(w)[1]`
controlled by `(chunkX[0], chunkZ[0])`, and seed bit `w[5]`. -/
lemma decorationObs_bit5_formula (chunkX chunkZ w : u64) :
    (decorationObs chunkX chunkZ w).getLsbD 5 =
      ((chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1 ^^ (chunkX.getLsbD 0 && chunkZ.getLsbD 0)) ^^
        ((chunkX.getLsbD 0 && (seedMultipliers w).1.getLsbD 1) ^^
          (chunkZ.getLsbD 0 && (seedMultipliers w).2.getLsbD 1)) ^^
        w.getLsbD 5) := by
  rw [decorationObs, decorationSeed_eq_coordMix, coordMix_eq_shl4, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft]
  simp only [show (5 : Nat) < 64 by decide, show ¬ (5 : Nat) < 4 by decide,
    decide_true, decide_false, Bool.not_false, Bool.true_and, show 5 - 4 = 1 by decide]
  have ha : (seedMultipliers w).1.getLsbD 0 = true := by
    simp [seedMultipliers, seedMultipliersOf]
  have hb : (seedMultipliers w).2.getLsbD 0 = true := by
    simp [seedMultipliers, seedMultipliersOf]
  rw [mul_add_mul_getLsbD_one chunkX chunkZ _ _ ha hb]

lemma mult_bit1_zero_0 :
    (seedMultipliers 0#64).1.getLsbD 1 = true ∧ (seedMultipliers 0#64).2.getLsbD 1 = false := by
  decide +kernel

lemma mult_bit1_zero_3 :
    (seedMultipliers 3#64).1.getLsbD 1 = false ∧ (seedMultipliers 3#64).2.getLsbD 1 = true := by
  decide +kernel

lemma mult_bit1_zero_7 :
    (seedMultipliers 7#64).1.getLsbD 1 = false ∧ (seedMultipliers 7#64).2.getLsbD 1 = false := by
  decide +kernel

lemma mult_bit1_one_0 :
    (seedMultipliers (BitVec.allOnes 64 ^^^ 0#64)).1.getLsbD 1 = false ∧
      (seedMultipliers (BitVec.allOnes 64 ^^^ 0#64)).2.getLsbD 1 = true := by
  decide +kernel

lemma mult_bit1_one_1 :
    (seedMultipliers (BitVec.allOnes 64 ^^^ 1#64)).1.getLsbD 1 = false ∧
      (seedMultipliers (BitVec.allOnes 64 ^^^ 1#64)).2.getLsbD 1 = false := by
  decide +kernel

lemma mult_bit1_one_2 :
    (seedMultipliers (BitVec.allOnes 64 ^^^ 2#64)).1.getLsbD 1 = true ∧
      (seedMultipliers (BitVec.allOnes 64 ^^^ 2#64)).2.getLsbD 1 = false := by
  decide +kernel

/-- For every chunk `(chunkX, chunkZ)` with at least one odd coordinate, observation bit 5
takes both `false` and `true` on seeds with all high bits `5..63` equal to `false`. -/
lemma decorationObs_bit5_highBits_zero_both (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (b : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
      (decorationObs chunkX chunkZ w).getLsbD 5 = b := by
  have hlt32 : ∀ (r : Nat), r < 32 → ∀ p : Fin 64, 5 ≤ p.val →
      (BitVec.ofNat 64 r).getLsbD p.val = false := fun r hr p hp => by
    rw [BitVec.getLsbD_ofNat, decide_eq_true p.isLt, Bool.true_and]
    have h32 : 32 ≤ 2 ^ p.val := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hp
      simpa using this
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h32)
  have h7 : ∀ p : Fin 64, 5 ≤ p.val → (7#64).getLsbD p.val = false := hlt32 7 (by decide)
  have h0 : ∀ p : Fin 64, 5 ≤ p.val → (0#64).getLsbD p.val = false := hlt32 0 (by decide)
  have h3 : ∀ p : Fin 64, 5 ≤ p.val → (3#64).getLsbD p.val = false := hlt32 3 (by decide)
  have h7_val : (decorationObs chunkX chunkZ 7#64).getLsbD 5 =
      (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1 ^^ (chunkX.getLsbD 0 && chunkZ.getLsbD 0)) := by
    rw [decorationObs_bit5_formula, mult_bit1_zero_7.1, mult_bit1_zero_7.2, h7 ⟨5, by decide⟩ (by decide)]
    simp
  by_cases hb7 : (decorationObs chunkX chunkZ 7#64).getLsbD 5 = b
  · exact ⟨7#64, h7, hb7⟩
  · unfold NotEvenChunkCoords at hodd
    cases hx : chunkX.getLsbD 0
    · simp only [hx, Bool.false_or] at hodd
      refine ⟨3#64, h3, ?_⟩
      have h3_val : (decorationObs chunkX chunkZ 3#64).getLsbD 5 =
          !(decorationObs chunkX chunkZ 7#64).getLsbD 5 := by
        rw [decorationObs_bit5_formula, mult_bit1_zero_3.1, mult_bit1_zero_3.2,
            h3 ⟨5, by decide⟩ (by decide), h7_val, hx, hodd]
        simp
      rw [h3_val]
      cases h : (decorationObs chunkX chunkZ 7#64).getLsbD 5 <;> cases b <;> simp_all
    · refine ⟨0#64, h0, ?_⟩
      have h0_val : (decorationObs chunkX chunkZ 0#64).getLsbD 5 =
          !(decorationObs chunkX chunkZ 7#64).getLsbD 5 := by
        rw [decorationObs_bit5_formula, mult_bit1_zero_0.1, mult_bit1_zero_0.2,
            h0 ⟨5, by decide⟩ (by decide), h7_val, hx]
        simp
      rw [h0_val]
      cases h : (decorationObs chunkX chunkZ 7#64).getLsbD 5 <;> cases b <;> simp_all

/-- For every chunk `(chunkX, chunkZ)` with at least one odd coordinate, observation bit 5
takes both `false` and `true` on seeds with all high bits `5..63` equal to `true`. -/
lemma decorationObs_bit5_highBits_one_both (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (b : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧
      (decorationObs chunkX chunkZ w).getLsbD 5 = b := by
  have hge32 : ∀ (r : Nat), r < 32 → ∀ p : Fin 64, 5 ≤ p.val →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r).getLsbD p.val = true := fun r hr p hp => by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, decide_eq_true p.isLt,
        BitVec.getLsbD_ofNat, decide_eq_true p.isLt, Bool.true_and,
        Nat.testBit_lt_two_pow (by
          have h32 : 32 ≤ 2 ^ p.val := by
            have := Nat.pow_le_pow_right (n := 2) (by decide) hp
            simpa using this
          exact lt_of_lt_of_le hr h32)]
    rfl
  have h1 := hge32 1 (by decide)
  have h0 := hge32 0 (by decide)
  have h2 := hge32 2 (by decide)
  have h1_val : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 =
      !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1 ^^ (chunkX.getLsbD 0 && chunkZ.getLsbD 0)) := by
    rw [decorationObs_bit5_formula, mult_bit1_one_1.1, mult_bit1_one_1.2,
        h1 ⟨5, by decide⟩ (by decide)]
    simp
  by_cases hb1 : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 = b
  · exact ⟨BitVec.allOnes 64 ^^^ 1#64, h1, hb1⟩
  · unfold NotEvenChunkCoords at hodd
    cases hx : chunkX.getLsbD 0
    · simp only [hx, Bool.false_or] at hodd
      refine ⟨BitVec.allOnes 64 ^^^ 0#64, h0, ?_⟩
      have h0_val : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 0#64)).getLsbD 5 =
          !(decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 := by
        rw [decorationObs_bit5_formula, mult_bit1_one_0.1, mult_bit1_one_0.2,
            h0 ⟨5, by decide⟩ (by decide), h1_val, hx, hodd]
        simp
      rw [h0_val]
      cases h : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 <;>
        cases b <;> simp_all
    · refine ⟨BitVec.allOnes 64 ^^^ 2#64, h2, ?_⟩
      have h2_val : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 2#64)).getLsbD 5 =
          !(decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 := by
        rw [decorationObs_bit5_formula, mult_bit1_one_2.1, mult_bit1_one_2.2,
            h2 ⟨5, by decide⟩ (by decide), h1_val, hx]
        simp
      rw [h2_val]
      cases h : (decorationObs chunkX chunkZ (BitVec.allOnes 64 ^^^ 1#64)).getLsbD 5 <;>
        cases b <;> simp_all

/-- For every chunk `(chunkX, chunkZ)` with at least one odd coordinate, no high seed bit
`k ≥ 5` equals observation bit 5 (with or without negation). -/
lemma decorationObs_highBit_ne_bit5 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {k : Fin 64} (hk : 5 ≤ k.val) (c : Bool) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD 5 ^^ c) ≠ w.getLsbD k.val := by
  obtain ⟨w, hhi, h5⟩ := decorationObs_bit5_highBits_zero_both chunkX chunkZ hodd (!c)
  refine ⟨w, ?_⟩
  rw [h5, hhi k hk]
  cases c <;> decide

/-- For every chunk `(chunkX, chunkZ)` with at least one odd coordinate, no high seed bit
`k ≥ 5` equals any observation bit `i ≤ 5` (with or without negation). -/
lemma decorationObs_highBit_ne_obs_le5 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 5) (hk : 5 ≤ k.val)
    (c : Bool) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD i.val ^^ c) ≠ w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact decorationObs_lowFn_ne_highBit chunkX chunkZ (fun v => v ⟨i.val, hi5⟩ ^^ c) hk
  · have hi_eq : i.val = 5 := by omega
    rw [hi_eq]
    exact decorationObs_highBit_ne_bit5 chunkX chunkZ hodd hk c

/-- Attached-decoder corollary: for every chunk `(chunkX, chunkZ)` with at least one odd
coordinate, no attached `InvCircuit` can directly wire an observation bit `i ≤ 5` to a high
seed output `k ≥ 5`. -/
lemma attached_direct_obs_le5_ne_highBit (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (I : InvCircuit)
    (hobs : I.obs = decorationObs chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 5)
    (hk : 5 ≤ k.val) :
    I.c.outputs k ≠ .input (Fin.castAdd (digitWidth I.rs) i) := by
  intro hout
  obtain ⟨w, hne⟩ := decorationObs_highBit_ne_obs_le5 chunkX chunkZ hodd hi hk false
  have heq := attached_output_eq_seed_wire chunkX chunkZ I hobs w k
  rw [hout] at heq
  simp only [attachWire, Fin.addCases_left, attachedTrace, evalRow_decoration_obs] at heq
  rw [Bool.xor_false] at hne
  exact hne heq

/-!
## General modular observation bit formula, bits 6–7 refutations, and partial collisions
-/

/-- Partial multiplier-collision identity: if two world seeds agree on the low `m` bits of
both `a` and `b` (`m + 4 ≤ 64`), then for *every* chunk `(chunkX, chunkZ)` the low `m + 4`
bits of `obs(w₁) ^^^ obs(w₂)` equal the low `m + 4` bits of `w₁ ^^^ w₂`. -/
lemma decorationObs_xor_setWidth_of_mult_mod_eq (w₁ w₂ chunkX chunkZ : u64)
    {m : Nat} (hm : m + 4 ≤ 64)
    (ha : (seedMultipliers w₁).1.setWidth m = (seedMultipliers w₂).1.setWidth m)
    (hb : (seedMultipliers w₁).2.setWidth m = (seedMultipliers w₂).2.setWidth m) :
    (decorationObs chunkX chunkZ w₁ ^^^ decorationObs chunkX chunkZ w₂).setWidth (m + 4) =
      (w₁ ^^^ w₂).setWidth (m + 4) := by
  have hm64 : m ≤ 64 := by omega
  have hsum_eq :
      (chunkX * (seedMultipliers w₁).1 + chunkZ * (seedMultipliers w₁).2).setWidth m =
        (chunkX * (seedMultipliers w₂).1 + chunkZ * (seedMultipliers w₂).2).setWidth m := by
    rw [BitVec.setWidth_add _ _ hm64, BitVec.setWidth_add _ _ hm64,
        BitVec.setWidth_mul _ _ hm64, BitVec.setWidth_mul _ _ hm64,
        BitVec.setWidth_mul _ _ hm64, BitVec.setWidth_mul _ _ hm64, ha, hb]
  have hshl_eq :
      ((chunkX * (seedMultipliers w₁).1 + chunkZ * (seedMultipliers w₁).2) <<< 4).setWidth (m + 4) =
        ((chunkX * (seedMultipliers w₂).1 + chunkZ * (seedMultipliers w₂).2) <<< 4).setWidth (m + 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft, show i < 64 by omega]
    by_cases h4 : i < 4
    · simp [h4]
    · simp only [decide_eq_false h4, Bool.not_false, Bool.true_and]
      have hbit := congrArg (fun v => v.getLsbD (i - 4)) hsum_eq
      simp only [BitVec.getLsbD_setWidth, show i - 4 < m by omega, decide_true,
        Bool.true_and] at hbit
      exact hbit
  simp only [decorationObs, decorationSeed_eq_coordMix, coordMix_eq_shl4,
    BitVec.setWidth_xor, hshl_eq]
  set M := ((chunkX * (seedMultipliers w₂).1 + chunkZ * (seedMultipliers w₂).2) <<< 4).setWidth (m + 4)
  calc (M ^^^ w₁.setWidth (m + 4)) ^^^ (M ^^^ w₂.setWidth (m + 4))
      = (M ^^^ M) ^^^ (w₁.setWidth (m + 4) ^^^ w₂.setWidth (m + 4)) := by ac_rfl
    _ = w₁.setWidth (m + 4) ^^^ w₂.setWidth (m + 4) := by rw [BitVec.xor_self, BitVec.zero_xor]

/-- Bit form of the partial-collision identity: below bit `m + 4`, observation bits of the
two seeds differ exactly when the seed bits differ. The chunk coordinates cancel. -/
lemma decorationObs_getLsbD_xor_of_mult_mod_eq (w₁ w₂ chunkX chunkZ : u64)
    {m : Nat} (hm : m + 4 ≤ 64)
    (ha : (seedMultipliers w₁).1.setWidth m = (seedMultipliers w₂).1.setWidth m)
    (hb : (seedMultipliers w₁).2.setWidth m = (seedMultipliers w₂).2.setWidth m)
    {i : Nat} (hi : i < m + 4) :
    ((decorationObs chunkX chunkZ w₁).getLsbD i ^^
        (decorationObs chunkX chunkZ w₂).getLsbD i) =
      (w₁.getLsbD i ^^ w₂.getLsbD i) := by
  have h := congrArg (fun v => v.getLsbD i)
    (decorationObs_xor_setWidth_of_mult_mod_eq w₁ w₂ chunkX chunkZ hm ha hb)
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hm
  simpa only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    hi64] using h

/-- A partial collision whose seeds differ at bit `i < m + 4` makes observation bit `i`
take both values, for every chunk. The two seeds are the witnesses. -/
lemma decorationObs_bit_both_of_mult_collision (w₁ w₂ : u64)
    {m : Nat} (hm : m + 4 ≤ 64)
    (ha : (seedMultipliers w₁).1.setWidth m = (seedMultipliers w₂).1.setWidth m)
    (hb : (seedMultipliers w₁).2.setWidth m = (seedMultipliers w₂).2.setWidth m)
    {i : Nat} (hi : i < m + 4) (hdiff : w₁.getLsbD i ≠ w₂.getLsbD i)
    (chunkX chunkZ : u64) (target : Bool) :
    ∃ w : u64, (w = w₁ ∨ w = w₂) ∧
      (decorationObs chunkX chunkZ w).getLsbD i = target := by
  have hx := decorationObs_getLsbD_xor_of_mult_mod_eq w₁ w₂ chunkX chunkZ hm ha hb hi
  have hobsDiff :
      (decorationObs chunkX chunkZ w₁).getLsbD i ≠
        (decorationObs chunkX chunkZ w₂).getLsbD i := by
    intro heq
    have hxor : (w₁.getLsbD i ^^ w₂.getLsbD i) = false := by
      rw [← hx, heq, Bool.xor_self]
    exact hdiff (bne_eq_false_iff_eq.mp hxor)
  by_cases h1 : (decorationObs chunkX chunkZ w₁).getLsbD i = target
  · exact ⟨w₁, Or.inl rfl, h1⟩
  · refine ⟨w₂, Or.inr rfl, ?_⟩
    have hbool : ∀ a b t : Bool, a ≠ t → a ≠ b → b = t := by decide
    exact hbool _ _ _ h1 hobsDiff

/-- If a partial collision differs at observation bit `i` and the two seeds share high
seed bit `k`, then that observation bit is not equal to seed bit `k` (with or without
negation), for every chunk. -/
lemma decorationObs_highBit_ne_obs_of_mult_collision (w₁ w₂ : u64)
    {m : Nat} (hm : m + 4 ≤ 64)
    (ha : (seedMultipliers w₁).1.setWidth m = (seedMultipliers w₂).1.setWidth m)
    (hb : (seedMultipliers w₁).2.setWidth m = (seedMultipliers w₂).2.setWidth m)
    {i k : Nat} (hi : i < m + 4) (hdiff : w₁.getLsbD i ≠ w₂.getLsbD i)
    (hk : w₁.getLsbD k = w₂.getLsbD k) (c : Bool) (chunkX chunkZ : u64) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD i ^^ c) ≠ w.getLsbD k := by
  obtain ⟨w, hw, hobs⟩ :=
    decorationObs_bit_both_of_mult_collision w₁ w₂ hm ha hb hi hdiff chunkX chunkZ
      (w₁.getLsbD k ^^ !c)
  refine ⟨w, ?_⟩
  have hwk : w.getLsbD k = w₁.getLsbD k := by
    rcases hw with rfl | rfl
    · rfl
    · exact hk.symm
  rw [hobs, hwk]
  cases w₁.getLsbD k <;> cases c <;> decide

/-- The seeds `9363259` and `9611393` agree on the low 24 bits of both multipliers.
Kernel evaluation of `seedMultipliers` checks the two concrete SplitMix/xoroshiro runs.
Both seeds are below `2^24`, so bits `24..63` are clear. -/
lemma seedMultipliers_mod24_9363259_9611393 :
    (seedMultipliers 9363259#64).1.setWidth 24 =
        (seedMultipliers 9611393#64).1.setWidth 24 ∧
      (seedMultipliers 9363259#64).2.setWidth 24 =
        (seedMultipliers 9611393#64).2.setWidth 24 := by
  decide +kernel

lemma seedBits_9363259_9611393_diff12 :
    (9363259#64).getLsbD 12 ≠ (9611393#64).getLsbD 12 := by
  decide +kernel

lemma seedBits_9363259_9611393_eq_of_ge24 {k : Nat} (hk : 24 ≤ k) :
    (9363259#64).getLsbD k = (9611393#64).getLsbD k := by
  have h1 : 9363259 < 2 ^ 24 := by decide
  have h2 : 9611393 < 2 ^ 24 := by decide
  change (BitVec.ofNat 64 9363259).getLsbD k = (BitVec.ofNat 64 9611393).getLsbD k
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  have ht1 : Nat.testBit 9363259 k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hk))
  have ht2 : Nat.testBit 9611393 k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hk))
  simp [ht1, ht2]

/-- The seeds `19281854` and `29256595` agree on the low 28 bits of both multipliers,
so the collision identity reaches observation bits below 32. -/
lemma seedMultipliers_mod28_19281854_29256595 :
    (seedMultipliers 19281854#64).1.setWidth 28 =
        (seedMultipliers 29256595#64).1.setWidth 28 ∧
      (seedMultipliers 19281854#64).2.setWidth 28 =
        (seedMultipliers 29256595#64).2.setWidth 28 := by
  decide +kernel

lemma seedBits_mod28_pair_diff :
    (19281854#64).getLsbD 5 ≠ (29256595#64).getLsbD 5 ∧
      (19281854#64).getLsbD 10 ≠ (29256595#64).getLsbD 10 ∧
      (19281854#64).getLsbD 11 ≠ (29256595#64).getLsbD 11 ∧
      (19281854#64).getLsbD 12 ≠ (29256595#64).getLsbD 12 ∧
      (19281854#64).getLsbD 14 ≠ (29256595#64).getLsbD 14 ∧
      (19281854#64).getLsbD 19 ≠ (29256595#64).getLsbD 19 ∧
      (19281854#64).getLsbD 20 ≠ (29256595#64).getLsbD 20 ∧
      (19281854#64).getLsbD 23 ≠ (29256595#64).getLsbD 23 := by
  decide +kernel

lemma seedBits_mod28_pair_eq_of_ge24 {k : Nat} (hk : 24 ≤ k) (hk64 : k < 64) :
    (19281854#64).getLsbD k = (29256595#64).getLsbD k := by
  have h : ∀ t : Fin 64, 24 ≤ t.val →
      (19281854#64).getLsbD t.val = (29256595#64).getLsbD t.val := by
    decide +kernel
  exact h ⟨k, hk64⟩ hk

/-- For every chunk, observation bit 12 takes both values. The witnesses are the
mod-`2^24` collision pair, whose bits `24..63` are clear. -/
lemma decorationObs_bit12_both_of_mod24_collision (chunkX chunkZ : u64) (target : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 24 ≤ p.val → w.getLsbD p.val = false) ∧
      (decorationObs chunkX chunkZ w).getLsbD 12 = target := by
  obtain ⟨ha, hb⟩ := seedMultipliers_mod24_9363259_9611393
  obtain ⟨w, hw, hobs⟩ :=
    decorationObs_bit_both_of_mult_collision (m := 24) 9363259#64 9611393#64
      (by decide) ha hb (by decide) seedBits_9363259_9611393_diff12 chunkX chunkZ target
  refine ⟨w, ?_, hobs⟩
  have hzero₁ : ∀ p : Fin 64, 24 ≤ p.val → (9363259#64).getLsbD p.val = false := by
    decide +kernel
  have hzero₂ : ∀ p : Fin 64, 24 ≤ p.val → (9611393#64).getLsbD p.val = false := by
    decide +kernel
  intro p hp
  rcases hw with rfl | rfl
  · exact hzero₁ p hp
  · exact hzero₂ p hp

/-- For every chunk, observation bits `5,10,11,12,14,19,20,23` take both values.
The witnesses are the mod-`2^28` collision pair. -/
lemma decorationObs_mod28_pair_bits_both (chunkX chunkZ : u64) {i : Nat}
    (hi : i = 5 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 14 ∨ i = 19 ∨ i = 20 ∨ i = 23)
    (target : Bool) :
    ∃ w : u64, (decorationObs chunkX chunkZ w).getLsbD i = target := by
  obtain ⟨ha, hb⟩ := seedMultipliers_mod28_19281854_29256595
  obtain ⟨h5, h10, h11, h12, h14, h19, h20, h23⟩ := seedBits_mod28_pair_diff
  have hdiff : (19281854#64).getLsbD i ≠ (29256595#64).getLsbD i := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hi32 : i < 28 + 4 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨w, _, hobs⟩ :=
    decorationObs_bit_both_of_mult_collision (m := 28) 19281854#64 29256595#64
      (by decide) ha hb hi32 hdiff chunkX chunkZ target
  exact ⟨w, hobs⟩

/-- For every chunk, no seed bit `k ≥ 24` equals observation bit 12, with or without
negation. Both mod-`2^24` collision seeds have bits `24..63` clear and differ at bit 12. -/
lemma decorationObs_highBit_ge24_ne_obs12 (chunkX chunkZ : u64) {k : Fin 64}
    (hk : 24 ≤ k.val) (c : Bool) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD 12 ^^ c) ≠ w.getLsbD k.val := by
  obtain ⟨ha, hb⟩ := seedMultipliers_mod24_9363259_9611393
  exact decorationObs_highBit_ne_obs_of_mult_collision (m := 24) 9363259#64 9611393#64
    (by decide) ha hb (by decide) seedBits_9363259_9611393_diff12
    (seedBits_9363259_9611393_eq_of_ge24 hk) c chunkX chunkZ

/-- For every chunk, no seed bit `k ≥ 24` equals any of the observation bits
`5,10,11,12,14,19,20,23`, with or without negation. The mod-`2^28` pair agrees on
bits `24..63` and differs at those observation indices. -/
lemma decorationObs_highBit_ge24_ne_mod28_pair_bits (chunkX chunkZ : u64) {i : Nat}
    (hi : i = 5 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 14 ∨ i = 19 ∨ i = 20 ∨ i = 23)
    {k : Fin 64} (hk : 24 ≤ k.val) (c : Bool) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD i ^^ c) ≠ w.getLsbD k.val := by
  obtain ⟨ha, hb⟩ := seedMultipliers_mod28_19281854_29256595
  obtain ⟨h5, h10, h11, h12, h14, h19, h20, h23⟩ := seedBits_mod28_pair_diff
  have hdiff : (19281854#64).getLsbD i ≠ (29256595#64).getLsbD i := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hi32 : i < 28 + 4 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact decorationObs_highBit_ne_obs_of_mult_collision (m := 28) 19281854#64 29256595#64
    (by decide) ha hb hi32 hdiff (seedBits_mod28_pair_eq_of_ge24 hk k.isLt) c chunkX chunkZ

/-- Observation bit `m + 4` depends on `chunkX, chunkZ, a(w), b(w)` only modulo `2^(m + 1)`. -/
lemma decorationObs_getLsbD_add4_mod (chunkX chunkZ w : u64) (m : Nat) (hm : m + 4 < 64) :
    (decorationObs chunkX chunkZ w).getLsbD (m + 4) =
      ((((chunkX.toNat % 2 ^ (m + 1)) * ((seedMultipliers w).1.toNat % 2 ^ (m + 1)) +
          (chunkZ.toNat % 2 ^ (m + 1)) * ((seedMultipliers w).2.toNat % 2 ^ (m + 1))) %
          2 ^ (m + 1)).testBit m ^^ w.getLsbD (m + 4)) := by
  rw [decorationObs, decorationSeed_eq_coordMix, coordMix_eq_shl4, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft]
  simp only [hm, show ¬ m + 4 < 4 by omega, decide_true, decide_false, Bool.not_false,
    Bool.true_and, Nat.add_sub_cancel]
  refine congrArg (· ^^ w.getLsbD (m + 4)) ?_
  rw [← BitVec.testBit_toNat]
  have htb : ∀ n : Nat, n.testBit m = (n % 2 ^ (m + 1)).testBit m := fun n => by
    rw [Nat.testBit_mod_two_pow]
    simp [Nat.lt_succ_self m]
  rw [htb]
  have hdvd : 2 ^ (m + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  -- Stated for arbitrary multipliers `a, b`: with `seedMultipliers w` in the goal, `simp`
  -- reduces its projections and unfolds the whole symbolic PRNG.
  have hmod : ∀ a b : u64,
      (chunkX * a + chunkZ * b).toNat % 2 ^ (m + 1) =
        ((chunkX.toNat % 2 ^ (m + 1)) * (a.toNat % 2 ^ (m + 1)) +
          (chunkZ.toNat % 2 ^ (m + 1)) * (b.toNat % 2 ^ (m + 1))) %
          2 ^ (m + 1) := fun a b => by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
        Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
        Nat.mul_mod chunkX.toNat _ (2 ^ (m + 1)),
        Nat.mul_mod chunkZ.toNat _ (2 ^ (m + 1)),
        ← Nat.add_mod]
  rw [hmod]

/-- Seed `r` on the high slice `bits 5..63 = hiVal`, for `r < 32`. -/
def highSliceSeed (hiVal : Bool) (r : Nat) : u64 :=
  if hiVal then BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r else BitVec.ofNat 64 r

lemma highBits_zero_of_lt32 (r : Nat) (hr : r < 32) :
    ∀ p : Fin 64, 5 ≤ p.val → (BitVec.ofNat 64 r).getLsbD p.val = false := fun p hp => by
  rw [BitVec.getLsbD_ofNat, decide_eq_true p.isLt, Bool.true_and]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) hp))

lemma highBits_one_of_lt32 (r : Nat) (hr : r < 32) :
    ∀ p : Fin 64, 5 ≤ p.val → (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r).getLsbD p.val = true :=
  fun p hp => by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, decide_eq_true p.isLt,
        BitVec.getLsbD_ofNat, decide_eq_true p.isLt, Bool.true_and,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) hp))]
    rfl

lemma highSliceSeed_getLsbD_hi (hiVal : Bool) (r : Nat) (hr : r < 32)
    (p : Fin 64) (hp : 5 ≤ p.val) :
    (highSliceSeed hiVal r).getLsbD p.val = hiVal := by
  cases hiVal
  · exact highBits_zero_of_lt32 r hr p hp
  · exact highBits_one_of_lt32 r hr p hp

/-- Odd multipliers of the 32-seed high slices, stored as literals so the covering
checker does not recompute SplitMix and xoroshiro at every residue. -/
def sliceCachedMultipliers (hiVal : Bool) (r : Nat) : u64 × u64 :=
  match hiVal with
  | false =>
    match r with
    | 0 => (0x2a2ca487ccbc22d7#64, 0x404e64b81dfbe5a9#64)
    | 1 => (0xf1a7acb25988f203#64, 0xe6b758750c5a3919#64)
    | 2 => (0x4b9029ab86e03caf#64, 0x6464078ba9f9a017#64)
    | 3 => (0xf3244ef938e0877d#64, 0xa4127dbe9f083f07#64)
    | 4 => (0x3c5cab0f7b09e01d#64, 0xf689f85bec89f327#64)
    | 5 => (0x6052afa155a9af4f#64, 0xd03f42f0da3648a9#64)
    | 6 => (0x379d66ac581442e3#64, 0xf62a815bb087af4f#64)
    | 7 => (0xfa110cf8a48606d5#64, 0x3a263f57990a2939#64)
    | 8 => (0xabf748c1d9d46241#64, 0x07744d65bb21ea07#64)
    | 9 => (0x7ca0a42aec704fc5#64, 0x6f48a28e2ad31aab#64)
    | 10 => (0x88994ffb9af7b0eb#64, 0x016ae7bfa517d01b#64)
    | 11 => (0xb00bcd488fa6b57f#64, 0x7012abf6f06ad28b#64)
    | 12 => (0x325fc2626027a909#64, 0x6a315962468aca67#64)
    | 13 => (0xea36390267e3beb9#64, 0x8220a4610961d04f#64)
    | 14 => (0x9975a92b0e69352d#64, 0xfc731e7278b4276f#64)
    | 15 => (0xe0bea66823d9c3b3#64, 0xb025612d4b983721#64)
    | 16 => (0x796e84b78196c64d#64, 0xdc2f5cd08fcb7ed1#64)
    | 17 => (0x9b5bec11394ff949#64, 0xe133231568a0469d#64)
    | 18 => (0x0289ceb2a341c32f#64, 0xfd1c7244760c33ff#64)
    | 19 => (0xfd076f252aa2f85d#64, 0xbf99ab5bf26ede97#64)
    | 20 => (0x6ae2311d03951de5#64, 0x1942b8b515a9e021#64)
    | 21 => (0xe3b49a917c14c5bb#64, 0xd04365f084838811#64)
    | 22 => (0xce90c493ea4a9fd7#64, 0x6098a025654c3131#64)
    | 23 => (0xe70878e87e04318f#64, 0xff9fcffe369d3d29#64)
    | 24 => (0x74d3fd27ec46dce3#64, 0x12846886358d8b41#64)
    | 25 => (0x574b024dabf7eabd#64, 0xde5d6469524a084b#64)
    | 26 => (0x6b73500673334a51#64, 0xfcfa30a23e974393#64)
    | 27 => (0xdb95b8146f0cc65b#64, 0xa4d57146b44b2ad5#64)
    | 28 => (0xe00eab765dd80383#64, 0xad69ef7ae6792a77#64)
    | 29 => (0x5301cebeedf8227f#64, 0x9687c644e56cbc1b#64)
    | 30 => (0x0f508a539c55f295#64, 0xb952eeecfcecfd17#64)
    | 31 => (0x46ea258fc642f321#64, 0xd8fd6c3edce56079#64)
    | _ => (0#64, 0#64)
  | true =>
    match r with
    | 0 => (0x8796dbdef3f229bd#64, 0xa8215b2de34b3dfb#64)
    | 1 => (0xe736d7b4180f532d#64, 0x80ff853ba6f33dd9#64)
    | 2 => (0xfb65aa58049145f3#64, 0x086d3e4f84c95a19#64)
    | 3 => (0x7d45655cfd6eba55#64, 0xd90618c88401ccc9#64)
    | 4 => (0xe1cdc203a85615f5#64, 0xd9cc6e0288dd6eff#64)
    | 5 => (0x5a07e736211c8ae5#64, 0x859d5a053f6a569d#64)
    | 6 => (0x2c08ec34ab323091#64, 0x4eff0e134d73c131#64)
    | 7 => (0x35fef02fa4e5a929#64, 0xfe67f0682ec6e545#64)
    | 8 => (0xf0c732d200d7aeb5#64, 0xe842ec99e00cae17#64)
    | 9 => (0x89126cd388d3d04f#64, 0x9e45f2d608f73479#64)
    | 10 => (0xc03520316e7d35b7#64, 0x8526458b3ef33c43#64)
    | 11 => (0x545f1dcdc233cfc3#64, 0xb71cf2440b3c6355#64)
    | 12 => (0xc28d14af0e05c779#64, 0x4af7116e6ff962ed#64)
    | 13 => (0x2009f79092d16fa5#64, 0x8b1fb9ac09648267#64)
    | 14 => (0x876742072196f3bd#64, 0xc2cffa7f73f9dfbb#64)
    | 15 => (0x1cfa7ca3592d3d71#64, 0xf7031f255f3041e7#64)
    | 16 => (0x7fe2400ba232e065#64, 0x98d51cbf23bf93b1#64)
    | 17 => (0xba4bb5fa2ce1d483#64, 0xf3e2fdd80075d2c9#64)
    | 18 => (0x70aedc1f8d7fa037#64, 0xfb1e878f8e04cf5b#64)
    | 19 => (0x1d39aa1d1c3d7cb7#64, 0x5cf343d76669569b#64)
    | 20 => (0xa591eb9ef6a4f2bb#64, 0x264f77cf0ecb0549#64)
    | 21 => (0x141bb7b0a3f0391f#64, 0x691e61f121857513#64)
    | 22 => (0x3094922b3ec02e5d#64, 0xd0792adbc2e493ed#64)
    | 23 => (0xc321e310251b57a9#64, 0x1f3d237cb2fe32bd#64)
    | 24 => (0xae1e572504768811#64, 0xb7f9a7910abd45c5#64)
    | 25 => (0xcd14fffffd2c8bbf#64, 0x165770f7dde2abf5#64)
    | 26 => (0x7ca162f5294a4255#64, 0x44c8ffa012ada8e9#64)
    | 27 => (0x6dcefca9a0a56d8f#64, 0x3f45d16e56799a2f#64)
    | 28 => (0x3bdbb9ae6a9e1cd5#64, 0xe3b98f8330b24167#64)
    | 29 => (0xd935720e9a8afa33#64, 0x9c67d159915d9e9d#64)
    | 30 => (0x62ec1cd8f21084a1#64, 0xf27be356a5b9ca4f#64)
    | 31 => (0xf00700f5120df5cd#64, 0x650da527ffd27fdd#64)
    | _ => (0#64, 0#64)

lemma sliceCachedMultipliers_eq_false :
    ∀ r : Fin 32, sliceCachedMultipliers false r.val =
      seedMultipliers (highSliceSeed false r.val) := by
  decide +kernel

lemma sliceCachedMultipliers_eq_true :
    ∀ r : Fin 32, sliceCachedMultipliers true r.val =
      seedMultipliers (highSliceSeed true r.val) := by
  decide +kernel

lemma sliceCachedMultipliers_eq (hiVal : Bool) {r : Nat} (hr : r < 32) :
    sliceCachedMultipliers hiVal r = seedMultipliers (highSliceSeed hiVal r) := by
  cases hiVal
  · exact sliceCachedMultipliers_eq_false ⟨r, hr⟩
  · exact sliceCachedMultipliers_eq_true ⟨r, hr⟩

/-- Bit `m` of `x * a(w) + z * b(w)`, using the same residues as
`decorationObs_getLsbD_add4_mod`. -/
def sliceMixBit (m x z : Nat) (w : u64) : Bool :=
  let a := (seedMultipliers w).1.toNat % 2 ^ (m + 1)
  let b := (seedMultipliers w).2.toNat % 2 ^ (m + 1)
  ((x * a + z * b) / 2 ^ m) % 2 == 1

/-- Same mix bit as `sliceMixBit`, read from the cached slice multipliers. -/
def sliceMixBitCached (m x z : Nat) (hiVal : Bool) (r : Nat) : Bool :=
  let a := (sliceCachedMultipliers hiVal r).1.toNat % 2 ^ (m + 1)
  let b := (sliceCachedMultipliers hiVal r).2.toNat % 2 ^ (m + 1)
  ((x * a + z * b) / 2 ^ m) % 2 == 1

lemma sliceMixBitCached_eq (m x z : Nat) (hiVal : Bool) {r : Nat} (hr : r < 32) :
    sliceMixBitCached m x z hiVal r = sliceMixBit m x z (highSliceSeed hiVal r) := by
  simp [sliceMixBitCached, sliceMixBit, sliceCachedMultipliers_eq hiVal hr]

lemma sliceMixBit_eq_testBit (m x z : Nat) (w : u64) :
    sliceMixBit m x z w =
      ((x * ((seedMultipliers w).1.toNat % 2 ^ (m + 1)) +
          z * ((seedMultipliers w).2.toNat % 2 ^ (m + 1))) %
        2 ^ (m + 1)).testBit m := by
  rw [sliceMixBit, Nat.testBit_mod_two_pow, show decide (m < m + 1) = true by simp,
      Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  cases h :
      ((x * ((seedMultipliers w).1.toNat % 2 ^ (m + 1)) +
          z * ((seedMultipliers w).2.toNat % 2 ^ (m + 1))) / 2 ^ m) % 2 == 1
  · have hne :
        ((x * ((seedMultipliers w).1.toNat % 2 ^ (m + 1)) +
            z * ((seedMultipliers w).2.toNat % 2 ^ (m + 1))) / 2 ^ m) % 2 ≠ 1 := by
      simpa using h
    simp [hne]
  · have heq :
        ((x * ((seedMultipliers w).1.toNat % 2 ^ (m + 1)) +
            z * ((seedMultipliers w).2.toNat % 2 ^ (m + 1))) / 2 ^ m) % 2 = 1 :=
      beq_iff_eq.mp h
    simp [heq]

/-- Kernel checker: on the 32-seed high slice, bit `m` of `x * a + z * b` takes both
values for every non-even residue pair `(x, z) mod 2^(m+1)`. Three seeds suffice through
bit 8, but later bits need a larger slice, so the checker always uses all 32 seeds. -/
def sliceCoverCheck (m : Nat) (hiVal : Bool) : Bool :=
  (List.range (2 ^ (m + 1))).all fun x =>
    (List.range (2 ^ (m + 1))).all fun z =>
      if x % 2 == 1 || z % 2 == 1 then
        (List.range 32).any (fun r => sliceMixBitCached m x z hiVal r) &&
          (List.range 32).any (fun r => !(sliceMixBitCached m x z hiVal r))
      else true

/-- If the 32-seed slice checker succeeds, observation bit `m + 4` takes both values on
that high slice for every chunk with at least one odd coordinate. -/
lemma decorationObs_bit_add4_of_slice_cover {m : Nat} (hm : m + 4 < 64)
    (hiVal : Bool) (hcov : sliceCoverCheck m hiVal = true)
    (hm1 : 1 ≤ m) (chunkX chunkZ : u64) (hodd : NotEvenChunkCoords chunkX chunkZ) (b : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = hiVal) ∧
      (decorationObs chunkX chunkZ w).getLsbD (m + 4) = b := by
  have hoddMod : chunkX.toNat % 2 ^ (m + 1) % 2 = 1 ∨ chunkZ.toNat % 2 ^ (m + 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (m + 1) := ⟨2 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ h2, Nat.mod_mod_of_dvd _ h2]
    unfold NotEvenChunkCoords at hodd
    simp only [Bool.or_eq_true, ← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_true_eq] at hodd
    exact hodd
  have hxlt : chunkX.toNat % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hzlt : chunkZ.toNat % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hchk := (List.all_eq_true.mp hcov) _ (List.mem_range.mpr hxlt)
  have hchk' := (List.all_eq_true.mp hchk) _ (List.mem_range.mpr hzlt)
  have hcond :
      (chunkX.toNat % 2 ^ (m + 1) % 2 == 1 || chunkZ.toNat % 2 ^ (m + 1) % 2 == 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact hoddMod
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at hchk'
  have hhit (target : Bool) :
      ∃ r ∈ List.range 32,
        sliceMixBitCached m (chunkX.toNat % 2 ^ (m + 1)) (chunkZ.toNat % 2 ^ (m + 1))
          hiVal r = target := by
    cases target
    · obtain ⟨r, hr, hbit⟩ := List.any_eq_true.mp hchk'.2
      exact ⟨r, hr, by simpa using hbit⟩
    · obtain ⟨r, hr, hbit⟩ := List.any_eq_true.mp hchk'.1
      exact ⟨r, hr, hbit⟩
  obtain ⟨r, hr, hmix⟩ := hhit (b ^^ hiVal)
  have hr32 : r < 32 := List.mem_range.mp hr
  refine ⟨highSliceSeed hiVal r, highSliceSeed_getLsbD_hi hiVal r hr32, ?_⟩
  rw [decorationObs_getLsbD_add4_mod chunkX chunkZ (highSliceSeed hiVal r) m hm,
      highSliceSeed_getLsbD_hi hiVal r hr32 ⟨m + 4, hm⟩ (by dsimp only; omega),
      ← sliceMixBit_eq_testBit, ← sliceMixBitCached_eq _ _ _ _ hr32, hmix]
  exact (by decide : ∀ b h : Bool, ((b ^^ h) ^^ h) = b) b hiVal

lemma sliceCoverCheck_zero_of_le8 {m : Nat} (hm2 : 2 ≤ m) (hm8 : m ≤ 8) :
    sliceCoverCheck m false = true := by
  have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma sliceCoverCheck_one_of_le8 {m : Nat} (hm2 : 2 ≤ m) (hm8 : m ≤ 8) :
    sliceCoverCheck m true = true := by
  have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Observation bits `6..12` take both values on either high slice, for every chunk
with at least one odd coordinate. -/
lemma decorationObs_bit_highBits_both_6_12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (hiVal : Bool) {i : Fin 64}
    (hi6 : 6 ≤ i.val) (hi12 : i.val ≤ 12) (b : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = hiVal) ∧
      (decorationObs chunkX chunkZ w).getLsbD i.val = b := by
  let m := i.val - 4
  have hm2 : 2 ≤ m := by omega
  have hm8 : m ≤ 8 := by omega
  have hm64 : m + 4 < 64 := by omega
  have hi_eq : i.val = m + 4 := by omega
  have hcov : sliceCoverCheck m hiVal = true := by
    cases hiVal
    · exact sliceCoverCheck_zero_of_le8 hm2 hm8
    · exact sliceCoverCheck_one_of_le8 hm2 hm8
  obtain ⟨w, hhi, hobs⟩ :=
    decorationObs_bit_add4_of_slice_cover hm64 hiVal hcov (by omega) chunkX chunkZ hodd b
  exact ⟨w, hhi, by simpa [hi_eq] using hobs⟩

/-- For every chunk `(chunkX, chunkZ)` with at least one odd coordinate, no high seed bit
`k ≥ 5` equals any observation bit `i ≤ 12` (with or without negation). -/
lemma decorationObs_highBit_ne_obs_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 12) (hk : 5 ≤ k.val)
    (c : Bool) :
    ∃ w : u64, ((decorationObs chunkX chunkZ w).getLsbD i.val ^^ c) ≠ w.getLsbD k.val := by
  by_cases hi5 : i.val ≤ 5
  · exact decorationObs_highBit_ne_obs_le5 chunkX chunkZ hodd hi5 hk c
  · obtain ⟨w, hhi, hobs⟩ :=
      decorationObs_bit_highBits_both_6_12 chunkX chunkZ hodd false (by omega) hi (!c)
    refine ⟨w, ?_⟩
    rw [hobs, hhi k hk]
    cases c <;> decide

/-- Attached-decoder corollary: for every chunk `(chunkX, chunkZ)` with at least one odd
coordinate, no attached `InvCircuit` can directly wire an observation bit `i ≤ 12` to a high
seed output `k ≥ 5`. -/
lemma attached_direct_obs_le12_ne_highBit (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (I : InvCircuit)
    (hobs : I.obs = decorationObs chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 12)
    (hk : 5 ≤ k.val) :
    I.c.outputs k ≠ .input (Fin.castAdd (digitWidth I.rs) i) := by
  intro hout
  obtain ⟨w, hne⟩ := decorationObs_highBit_ne_obs_le12 chunkX chunkZ hodd hi hk false
  have heq := attached_output_eq_seed_wire chunkX chunkZ I hobs w k
  rw [hout] at heq
  simp only [attachWire, Fin.addCases_left, attachedTrace, evalRow_decoration_obs] at heq
  rw [Bool.xor_false] at hne
  exact hne heq

/-- On either high slice `bits 5..63 = hiVal`, every observation bit `i ≤ 12` takes both
values, for every chunk with at least one odd coordinate. Bits `0..4` are realized by the
explicit low-bit seed; bit `5` is the algebraic formula; bits `6..12` are the 32-seed
modular covering checker. -/
lemma decorationObs_highSlice_covers_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (hiVal : Bool) {i : Fin 64}
    (hi : i.val ≤ 12) (b : Bool) :
    ∃ w : u64,
      (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = hiVal) ∧
      (decorationObs chunkX chunkZ w).getLsbD i.val = b := by
  by_cases hlow : i.val < 5
  · obtain ⟨w, hhi, hobs⟩ :=
      decorationObs_exists_hiAssign_lowObs chunkX chunkZ (fun _ => hiVal)
        (fun j => if j.val = i.val then b else false)
    refine ⟨w, hhi, ?_⟩
    simpa using hobs ⟨i.val, hlow⟩
  · by_cases hi5 : i.val = 5
    · rw [hi5]
      cases hiVal
      · exact decorationObs_bit5_highBits_zero_both chunkX chunkZ hodd b
      · exact decorationObs_bit5_highBits_one_both chunkX chunkZ hodd b
    · exact decorationObs_bit_highBits_both_6_12 chunkX chunkZ hodd hiVal (by omega) hi b

/-- Pinning any set of high seed bits to one value still leaves every observation bit
`i ≤ 12` free to take either value. The full high slice is a subset of those seeds. -/
lemma decorationObs_pinned_highBits_obs_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) (S : Finset (Fin 64))
    (hS : ∀ p ∈ S, 5 ≤ p.val) (hiVal : Bool) {i : Fin 64} (hi : i.val ≤ 12) (b : Bool) :
    ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = hiVal) ∧
      (decorationObs chunkX chunkZ w).getLsbD i.val = b := by
  obtain ⟨w, hhi, hobs⟩ := decorationObs_highSlice_covers_le12 chunkX chunkZ hodd hiVal hi b
  exact ⟨w, fun p hp => hhi p (hS p hp), hobs⟩

/-- On the slice where every high seed bit is `1`, observation bit `i ≤ 12` can still be
`0`. The AND of that observation bit with any other Boolean is then `0`, so it cannot
equal the high seed bit, which is `1` on this slice. -/
lemma decorationObs_obs_and_ne_highBit_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 12)
    (hk : 5 ≤ k.val) (Y : u64 → Bool) :
    ∃ w : u64,
      ((decorationObs chunkX chunkZ w).getLsbD i.val && Y w) ≠ w.getLsbD k.val := by
  obtain ⟨w, hhi, hobs⟩ :=
    decorationObs_highSlice_covers_le12 chunkX chunkZ hodd true hi false
  refine ⟨w, ?_⟩
  rw [hobs, hhi k hk, Bool.false_and]
  decide

/-- If `Y` vanishes whenever a high pin set `S` is zero, then on the zero slice the
XOR of observation bit `i ≤ 12` with `Y` equals that observation bit. Covering supplies
a seed on which the observation bit is `1` while every high seed bit, including the
target, is `0`. -/
lemma decorationObs_obs_xor_zeroOnLow_ne_highBit_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {i k : Fin 64} (hi : i.val ≤ 12)
    (hk : 5 ≤ k.val) (S : Finset (Fin 64)) (hS : ∀ p ∈ S, 5 ≤ p.val)
    (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → Y w = false) :
    ∃ w : u64,
      ((decorationObs chunkX chunkZ w).getLsbD i.val ^^ Y w) ≠ w.getLsbD k.val := by
  obtain ⟨w, hhi, hobs⟩ :=
    decorationObs_highSlice_covers_le12 chunkX chunkZ hodd false hi true
  have hpin : ∀ p ∈ S, w.getLsbD p.val = false := fun p hp => hhi p (hS p hp)
  refine ⟨w, ?_⟩
  rw [hobs, hY w hpin, Bool.xor_false, hhi k hk]
  decide

/-- Observation bit `i ≤ 12` XOR another high seed bit is not a high seed bit: pin the
partner bit to `0` and use the previous XOR witness. -/
lemma decorationObs_obs_xor_seedBit_ne_highBit_le12 (chunkX chunkZ : u64)
    (hodd : NotEvenChunkCoords chunkX chunkZ) {i k m : Fin 64} (hi : i.val ≤ 12)
    (hk : 5 ≤ k.val) (hm : 5 ≤ m.val) :
    ∃ w : u64,
      ((decorationObs chunkX chunkZ w).getLsbD i.val ^^ w.getLsbD m.val) ≠
        w.getLsbD k.val :=
  decorationObs_obs_xor_zeroOnLow_ne_highBit_le12 chunkX chunkZ hodd hi hk {m}
    (by simpa using hm) (fun w => w.getLsbD m.val)
    (fun w hw => hw m (Finset.mem_singleton_self m))

/-- Four seed pairs whose multipliers agree modulo `2^32`. Together they differ at every
observation bit `5..35`, so each of those bits has a chunk-independent collision witness. -/
def mod32CoverSeeds (i : Nat) : u64 × u64 :=
  match i with
  | 7 | 8 | 9 | 11 | 13 | 14 | 16 | 17 | 19 | 20 | 21 | 23 | 24 | 25 | 26 | 28 | 31 | 35 =>
      (0xd2116b395dc58f46#64, 0x5320f9a1ca7ee4c3#64)
  | 5 | 6 | 12 | 15 | 18 | 29 | 30 | 33 =>
      (0xf34aa4bb8c53f3bf#64, 0xe1812bb96f542250#64)
  | 10 | 32 | 34 =>
      (0x393cce0015ce6a9c#64, 0x81accdbf504fac6d#64)
  | 22 | 27 =>
      (0x6abc8f596a5537a8#64, 0x70d336b2e5957f93#64)
  | _ => (0#64, 0#64)

lemma seedMultipliers_mod32_cover_agree :
    ∀ i : Fin 36, 5 ≤ i.val →
      (seedMultipliers (mod32CoverSeeds i.val).1).1.setWidth 32 =
          (seedMultipliers (mod32CoverSeeds i.val).2).1.setWidth 32 ∧
        (seedMultipliers (mod32CoverSeeds i.val).1).2.setWidth 32 =
          (seedMultipliers (mod32CoverSeeds i.val).2).2.setWidth 32 := by
  decide +kernel

lemma seedBits_mod32_cover_diff :
    ∀ i : Fin 36, 5 ≤ i.val →
      (mod32CoverSeeds i.val).1.getLsbD i.val ≠ (mod32CoverSeeds i.val).2.getLsbD i.val := by
  decide +kernel

/-- For every chunk, every observation bit `5..35` takes both values. The witnesses are
partial multiplier collisions: once the multipliers agree modulo `2^32`, observation bits
below 36 follow the seed bits, independently of the chunk coordinates. -/
lemma decorationObs_bits_5_35_both (chunkX chunkZ : u64) {i : Nat}
    (hi5 : 5 ≤ i) (hi35 : i ≤ 35) (target : Bool) :
    ∃ w : u64, (decorationObs chunkX chunkZ w).getLsbD i = target := by
  have hi36 : i < 36 := by omega
  obtain ⟨ha, hb⟩ := seedMultipliers_mod32_cover_agree ⟨i, hi36⟩ hi5
  have hdiff := seedBits_mod32_cover_diff ⟨i, hi36⟩ hi5
  obtain ⟨w, _, hobs⟩ :=
    decorationObs_bit_both_of_mult_collision (m := 32)
      (mod32CoverSeeds i).1 (mod32CoverSeeds i).2
      (by decide) ha hb (by omega) hdiff chunkX chunkZ target
  exact ⟨w, hobs⟩

/-- Fifteen seed pairs whose multipliers agree modulo `2^32`. For every observation bit
`i ∈ [5, 35]` and every other seed bit `k ≠ i`, some pair differs at `i` and agrees at `k`.
The collision makes observation bit `i` follow seed bit `i`, independently of the chunk, so
that pair witnesses `obs i ≠ seed k` (with or without negation). The case `i = k` is
excluded: then the observation bit follows the same seed bit, and the collision identity
does not separate them. -/
def mod32NeqPairs : List (u64 × u64) :=
  [(0xd2116b395dc58f46#64, 0x5320f9a1ca7ee4c3#64),
    (0xd2d644ddfd7ebe33#64, 0x08846cf81224338b#64),
    (0x15e10744903f5f34#64, 0x7b65da51cec98b7e#64),
    (0x727d49e5b646247b#64, 0x42971c026ff30a8a#64),
    (0xf34aa4bb8c53f3bf#64, 0xe1812bb96f542250#64),
    (0x1c87c8af85a22e64#64, 0x0bc6c0109c88b374#64),
    (0xb17cc1edd3f1a94c#64, 0x9a797fd163e09d30#64),
    (0x67f6e6b06029a386#64, 0x85f8c09302cf2954#64),
    (0x2144934f0d607e50#64, 0x3d7b1b2889201179#64),
    (0xc2bb7da098fb3e14#64, 0x6ac80feb830e8896#64),
    (0x393cce0015ce6a9c#64, 0x81accdbf504fac6d#64),
    (0xfb0e37e7043e1fc2#64, 0xcd0cd8d8ddd635f9#64),
    (0x8658d0b9c2df1d1b#64, 0xeeb37de13909b982#64),
    (0xab7229baba297e4a#64, 0xcc8302bb0cd7413f#64),
    (0xc41abbe58da9cf53#64, 0xa0d9dc93dad3aedc#64)]

/-- Kernel check that both multipliers of a pair agree on the low 32 bits. -/
def mod32PairAgrees (p : u64 × u64) : Bool :=
  (seedMultipliers p.1).1.setWidth 32 == (seedMultipliers p.2).1.setWidth 32 &&
    (seedMultipliers p.1).2.setWidth 32 == (seedMultipliers p.2).2.setWidth 32

lemma seedMultipliers_mod32_neqPairs_agree :
    mod32NeqPairs.all mod32PairAgrees = true := by
  decide +kernel

/-- Kernel check: some stored pair differs at seed bit `i` and agrees at seed bit `k`. -/
def mod32NeqCheck (i k : Nat) : Bool :=
  mod32NeqPairs.any fun p =>
    p.1.getLsbD i != p.2.getLsbD i && p.1.getLsbD k == p.2.getLsbD k

lemma seedBits_mod32_neqPairs_cover :
    ∀ i k : Fin 64, 5 ≤ i.val → i.val ≤ 35 → i ≠ k →
      mod32NeqCheck i.val k.val = true := by
  decide +kernel

lemma exists_mod32NeqPair {i k : Nat} (h : mod32NeqCheck i k = true) :
    ∃ p ∈ mod32NeqPairs,
      p.1.getLsbD i ≠ p.2.getLsbD i ∧ p.1.getLsbD k = p.2.getLsbD k := by
  obtain ⟨p, hp, hany⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hany
  exact ⟨p, hp, hany⟩

lemma seedMultipliers_mod32_of_mem {p : u64 × u64} (hp : p ∈ mod32NeqPairs) :
    (seedMultipliers p.1).1.setWidth 32 = (seedMultipliers p.2).1.setWidth 32 ∧
      (seedMultipliers p.1).2.setWidth 32 = (seedMultipliers p.2).2.setWidth 32 := by
  have h := (List.all_eq_true.mp seedMultipliers_mod32_neqPairs_agree) p hp
  simp only [mod32PairAgrees, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- For every chunk, observation bit `i ∈ [5, 35]` is not equal to any other seed bit
`k ≠ i`, with or without negation. The witnesses are the mod-`2^32` collision pairs. -/
lemma decorationObs_seedBit_ne_obs_5_35_of_ne (chunkX chunkZ : u64) {i k : Fin 64}
    (hi5 : 5 ≤ i.val) (hi35 : i.val ≤ 35) (hne : i ≠ k) (c : Bool) :
    ∃ w : u64,
      ((decorationObs chunkX chunkZ w).getLsbD i.val ^^ c) ≠ w.getLsbD k.val := by
  have hchk := seedBits_mod32_neqPairs_cover i k hi5 hi35 hne
  obtain ⟨p, hp, hdiff, heq⟩ := exists_mod32NeqPair hchk
  obtain ⟨ha, hb⟩ := seedMultipliers_mod32_of_mem hp
  exact decorationObs_highBit_ne_obs_of_mult_collision (m := 32) p.1 p.2
    (by decide) ha hb (by omega) hdiff heq c chunkX chunkZ
