module

public import Minecraft.Computability.Unranker
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Radix Digit Forcing

Combinatorial bounds on the mixed-radix guess encoding `digitBits rs : Fin rs.prod → Fin (digitWidth rs) → Bool`.

When `rs.prod` lies within a small factor (`≤ 2 * 2^|J|` or `≤ 4 * 2^|J|`) of the capacity `2^|J|`
already accounted for by a known set `J` of digit bits, any extra missing digits cannot vary freely:
pinning at most `1` or `2` digits in `J` to `true` forces one of the missing digits to `false`.
-/

/-- If `rs.prod = 2 ^ M`, the mixed-radix bit width `digitWidth rs` equals `M`. -/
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

def headPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin c) :=
  Finset.univ.filter fun i => Fin.castAdd W i ∈ J

def tailPart {c W : ℕ} (J : Finset (Fin (c + W))) : Finset (Fin W) :=
  Finset.univ.filter fun j => Fin.natAdd c j ∈ J

lemma mem_headPart {c W : ℕ} {J : Finset (Fin (c + W))} {i : Fin c} :
    i ∈ headPart J ↔ Fin.castAdd W i ∈ J := by simp [headPart]

lemma mem_tailPart {c W : ℕ} {J : Finset (Fin (c + W))} {j : Fin W} :
    j ∈ tailPart J ↔ Fin.natAdd c j ∈ J := by simp [tailPart]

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

/-- If some valid guess `g` sets every digit in `J` to `true`, then `2 ^ |J| ≤ rs.prod`,
with strict inequality whenever `|J| < digitWidth rs`. -/
lemma digitBits_allTrue_bound (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    2 ^ J.card ≤ rs.prod ∧ (J.card < digitWidth rs → 2 ^ J.card < rs.prod) := by
  induction rs with
  | nil =>
    rw [card_digitBits_nil J]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := Nat.pos_of_ne_zero fun h => by rw [h] at hg_lt; simp at hg_lt
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    let c := Nat.clog 2 r
    have hJsplit : J.card = (headPart (c := c) J).card + (tailPart (c := c) J).card :=
      card_fin_add_split J
    have hh2 : (headPart (c := c) J).card < c → 2 ^ (headPart (c := c) J).card < r :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
    have hh1 : 2 ^ (headPart (c := c) J).card ≤ r := by
      by_cases hlt : (headPart (c := c) J).card < c
      · exact (hh2 hlt).le
      · have hle : (headPart (c := c) J).card ≤ c := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (headPart (c := c) J)
        have heq : (headPart (c := c) J).card = c := by omega
        have huniv : headPart (c := c) J = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact heq)
        have htop := testBit_top_ge (c := c) (t := c) (d := g.val / rs.prod) le_rfl fun i _ => by
          have hi : i ∈ headPart (c := c) J := huniv ▸ Finset.mem_univ i
          exact (digitBits_cons_castAdd r rs g i).symm.trans (hg _ (mem_headPart.mp hi))
        simp only [Nat.sub_self, pow_zero] at htop
        rw [heq]; omega
    obtain ⟨ht1, ht2⟩ := ih (tailPart (c := c) J) (Fin.modNat (m := r) g) fun j hj =>
      (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (mem_tailPart.mp hj))
    have hW : digitWidth (r :: rs) = c + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hJsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge (headPart (c := c) J).card c with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

lemma digitBits_cons_facts (r : ℕ) (rs : List ℕ) (J : Finset (Fin (Nat.clog 2 r + digitWidth rs)))
    (g₀ : Fin (r :: rs).prod) (hg₀ : ∀ j ∈ J, digitBits (r :: rs) g₀ j = true) :
    0 < rs.prod ∧ g₀.val / rs.prod < r ∧ J.card = (headPart J).card + (tailPart J).card ∧
    (∀ i ∈ headPart J, (g₀.val / rs.prod).testBit i.val = true) ∧
    (∀ j ∈ tailPart J, digitBits rs (Fin.modNat (m := r) g₀) j = true) ∧
    2 ^ (headPart J).card ≤ r ∧ ((headPart J).card < Nat.clog 2 r → 2 ^ (headPart J).card < r) ∧
    2 ^ (tailPart J).card ≤ rs.prod ∧
    ((tailPart J).card < digitWidth rs → 2 ^ (tailPart J).card < rs.prod) := by
  have hg_lt : g₀.val < r * rs.prod := by simpa [List.prod_cons] using g₀.isLt
  have hP : 0 < rs.prod := Nat.pos_of_ne_zero fun h => by rw [h] at hg_lt; simp at hg_lt
  have hd₀ : g₀.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
  have hghead : ∀ i ∈ headPart J, (g₀.val / rs.prod).testBit i.val = true := fun i hi =>
    (digitBits_cons_castAdd r rs g₀ i).symm.trans (hg₀ _ (mem_headPart.mp hi))
  have hgtail : ∀ j ∈ tailPart J, digitBits rs (Fin.modNat (m := r) g₀) j = true := fun j hj =>
    (digitBits_cons_natAdd r rs g₀ j).symm.trans (hg₀ _ (mem_tailPart.mp hj))
  have hh2 : (headPart J).card < Nat.clog 2 r → 2 ^ (headPart J).card < r :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
  have hhead_le : 2 ^ (headPart J).card ≤ r := by
    by_cases hlt : (headPart J).card < Nat.clog 2 r
    · exact (hh2 hlt).le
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
  exact ⟨hP, hd₀, card_fin_add_split J, hghead, hgtail, hhead_le, hh2, ht1, ht2⟩

/-- Isolate the single radix factor `r` of `rs` that owns the missing digit position `e ∉ J`. -/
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
    obtain ⟨hP, hd₀, hJsplit, -, hgtail, hh1, hh2, ht1, ht2⟩ :=
      digitBits_cons_facts r rs J' g hg
    revert he
    refine Fin.addCases (fun a₀ ha₀ => ?_) (fun e' he' => ?_) e
    · refine ⟨r, a₀, headPart J', ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩,
        rs.prod, (tailPart J').card, digitWidth rs,
        fun h => ha₀ (mem_headPart.mp h), List.prod_cons, rfl, hJsplit,
        fun _ => mem_headPart.symm, rfl, fun g' => ?_, ht1, ht2⟩
      have hg' : g'.val < r * rs.prod := by simpa [List.prod_cons] using g'.isLt
      exact ⟨g'.val / rs.prod, (Nat.div_lt_iff_lt_mul hP).mpr hg', digitBits_cons_castAdd r rs g'⟩
    · have he'J : e' ∉ tailPart J' := fun h => he' (mem_tailPart.mp h)
      obtain ⟨r₁, a₀, J₁, emb', P'', M'', W'', ha₀, hprod', hW', hJ', hembJ, hemba, hdig',
        hP''1, hP''2⟩ := ih (tailPart J') (Fin.modNat (m := r) g) hgtail e' he'J
      have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd₀
      have hP''_pos : 0 < P'' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hprod'; omega
      let natEmb : Fin (digitWidth rs) ↪ Fin (digitWidth (r :: rs)) :=
        ⟨Fin.natAdd c, Fin.natAdd_injective _ _⟩
      refine ⟨r₁, a₀, J₁, emb'.trans natEmb, r * P'', (headPart J').card + M'', c + W'',
        ha₀, by rw [List.prod_cons, hprod']; ring,
        by show c + digitWidth rs = _; rw [hW']; omega,
        by change J'.card = _; omega, fun i => by
          change Fin.natAdd c (emb' i) ∈ J' ↔ i ∈ J₁
          rw [← mem_tailPart, hembJ i],
        by change Fin.natAdd c (emb' a₀) = _; rw [hemba],
        fun g' => ?_, ?_, ?_⟩
      · obtain ⟨d, hd, hdig⟩ := hdig' (Fin.modNat (m := r) g')
        exact ⟨d, hd, fun i => (digitBits_cons_natAdd r rs g' (emb' i)).trans (hdig i)⟩
      · rw [pow_add]
        exact Nat.mul_le_mul hh1 hP''1
      · intro hlt
        rw [pow_add]
        rcases Nat.lt_or_ge (headPart J').card c with h | h
        · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) hP''1 hP''_pos
        · exact Nat.mul_lt_mul_of_le_of_lt hh1 (hP''2 (by omega)) hr_pos

lemma two_pow_add_mod_le {d i : ℕ} (hi : d.testBit i = true) : 2 ^ i + d % 2 ^ i ≤ d := by
  have hdiv := Nat.div_add_mod d (2 ^ i)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at hi
  generalize d / 2 ^ i = q at hi hdiv
  have hq : 1 ≤ q := by by_contra h; obtain rfl : q = 0 := by omega
                        simp at hi
  have := Nat.le_mul_of_pos_right (2 ^ i) hq
  omega

lemma two_pow_add_two_pow_le {d i j : ℕ} (hji : j < i) (hi : d.testBit i = true)
    (hj : d.testBit j = true) : 2 ^ i + 2 ^ j ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 : 2 ^ j ≤ d % 2 ^ i := Nat.ge_two_pow_of_testBit (by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hji, Bool.true_and, hj])
  omega

lemma two_pow_add_two_pow_add_two_pow_le {d i j k : ℕ} (hji : j < i) (hkj : k < j)
    (hi : d.testBit i = true) (hj : d.testBit j = true) (hk : d.testBit k = true) :
    2 ^ i + 2 ^ j + 2 ^ k ≤ d := by
  have h1 := two_pow_add_mod_le hi
  have h2 := two_pow_add_two_pow_le (d := d % 2 ^ i) hkj
    (by rw [Nat.testBit_mod_two_pow, decide_eq_true hji, Bool.true_and, hj])
    (by rw [Nat.testBit_mod_two_pow, decide_eq_true (hkj.trans hji), Bool.true_and, hk])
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
    by rw [Finset.card_erase_of_mem ha₀Top, hTop_card], fun d hd hK => ?_⟩
  cases hbit : d.testBit a₀.val
  · rfl
  · exfalso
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
      refine ⟨{thr, fou}, Finset.card_le_two, fun i hi => ?_, top, htop, fun d hd hK => ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hlow thr (by simp only [thr]; omega)
        · rw [Finset.mem_singleton.mp hi]; exact hlow fou (by simp only [fou]; omega)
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

/-- Setting every digit in `K` to `true` forces digit `e` to `false` across all guesses `g`. -/
@[expose] public def Forces (rs : List ℕ) (K : Finset (Fin (digitWidth rs)))
    (e : Fin (digitWidth rs)) : Prop :=
  ∀ g : Fin rs.prod, (∀ u ∈ K, digitBits rs g u = true) → digitBits rs g e = false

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

lemma head_gt_of_missing {r h m : ℕ} (hm : h + m ≤ Nat.clog 2 r) (hm1 : 1 ≤ m) :
    2 ^ (m - 1) * 2 ^ h < r := by
  have hr : 2 ^ (Nat.clog 2 r - 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  calc 2 ^ (m - 1) * 2 ^ h = 2 ^ (m - 1 + h) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (Nat.clog 2 r - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ < r := hr

/-- With at most 1 bit of slack (`rs.prod ≤ 2 * 2 ^ |J|`), out of any 2 missing digits at least one
is forced to `false` by pinning at most 1 digit of `J` to `true`. -/
public lemma digitBits_pair_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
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
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -, htail1, -⟩ :=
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
      · have h3 : 3 * rs.prod < 4 * 2 ^ (tailPart J).card := by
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
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -, htail1, -⟩ :=
      digitBits_cons_facts r rs J g₀ hg₀
    have hEsplit : Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E =
        (headPart E).card + (tailPart E).card := card_fin_add_split E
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
        · have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
            rw [hJh] at hle
            by_contra hcon
            have hm := Nat.mul_lt_mul'' (show 7 * 2 ^ (Nat.clog 2 r - 1) < 4 * r by omega)
              (show 7 * 2 ^ (tailPart J).card < 4 * rs.prod by omega)
            nlinarith [Nat.mul_pos (Nat.two_pow_pos (Nat.clog 2 r - 1)) hTpos]
          obtain ⟨K₀, hK₀, hK₀c, hF⟩ := digitBits_single_forcing rs (tailPart J) _ hgtail 3
            (by norm_num) (by norm_num; omega) t hfree
          obtain ⟨K, hK, hKc, hF'⟩ := forces_lift_tail r rs J K₀ t hK₀ hF
          exact ⟨K, hK, by omega, _, mem_tailPart.mp htE, hF'⟩
      · have h2r := head_gt_of_missing (m := 2) (h := (headPart J).card) (r := r) (by omega) (by omega)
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

/-- With at most 2 bits of slack (`rs.prod ≤ 4 * 2 ^ |J|`), out of any 3 missing digits at least one
is forced to `false` by pinning at most 2 digits of `J` to `true`. -/
public lemma digitBits_three_forcing (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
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
    obtain ⟨hP, hd₀, hJsplit, hghead, hgtail, hhead_le, -, htail1, -⟩ :=
      digitBits_cons_facts r rs J g₀ hg₀
    have hEsplit : Finset.card (α := Fin (Nat.clog 2 r + digitWidth rs)) E =
        (headPart E).card + (tailPart E).card := card_fin_add_split E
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
      · have h4 : rs.prod * 4 ≤ 7 * 2 ^ (tailPart J).card := by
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
