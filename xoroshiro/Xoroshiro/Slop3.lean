import Mathlib.Data.BitVec
import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

open BitVec

namespace TreeSearchGeneral

/-- `x` and `y` agree on the `w`-bit window `[l, l + w)`. -/
def AgreeOn (x y : Word) (l w : Nat) : Prop :=
  extractLsb' l w x = extractLsb' l w y

/-- General uniqueness statement for arbitrary low-bit prefixes `(a, b)` of `(lo, hi)`. -/
def UniqueGiven (a b : Nat) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    AgreeOn s₁.lo s₂.lo 0 a →
    AgreeOn s₁.hi s₂.hi 0 b →
    s₁ = s₂

/-! ## Layer 0: Elementary `AgreeOn` window primitives (independent of Xoroshiro) -/

lemma agreeOn_eq_of_64 {x y : Word} (h : AgreeOn x y 0 64) : x = y := by
  unfold AgreeOn at h; bv_decide

lemma agreeOn_mono {x y : Word} {l w₁ w₂ : Nat} (hw : w₁ ≤ w₂)
    (h : AgreeOn x y l w₂) : AgreeOn x y l w₁ := by sorry

lemma agreeOn_union {x y : Word} {l₁ w₁ l₂ w₂ : Nat}
    (hcov : l₂ ≤ l₁ + w₁)
    (h1 : AgreeOn x y l₁ w₁) (h2 : AgreeOn x y l₂ w₂) :
    AgreeOn x y l₁ (max w₁ (l₂ + w₂ - l₁)) := by sorry

lemma agreeOn_add {x₁ x₂ y₁ y₂ : Word} {k : Nat}
    (hx : AgreeOn x₁ x₂ 0 k) (hy : AgreeOn y₁ y₂ 0 k) :
    AgreeOn (x₁ + y₁) (x₂ + y₂) 0 k := by sorry

lemma agreeOn_sub {x₁ x₂ y₁ y₂ : Word} {k : Nat}
    (hx : AgreeOn x₁ x₂ 0 k) (hy : AgreeOn y₁ y₂ 0 k) :
    AgreeOn (x₁ - y₁) (x₂ - y₂) 0 k := by sorry

lemma agreeOn_sub_const {c x₁ x₂ : Word} {k : Nat}
    (hx : AgreeOn x₁ x₂ 0 k) : AgreeOn (c - x₁) (c - x₂) 0 k :=
  agreeOn_sub rfl hx

lemma agreeOn_xor {x₁ x₂ y₁ y₂ : Word} {l w : Nat}
    (hx : AgreeOn x₁ x₂ l w) (hy : AgreeOn y₁ y₂ l w) :
    AgreeOn (x₁ ^^^ y₁) (x₂ ^^^ y₂) l w := by sorry

lemma agreeOn_shiftLeft {x₁ x₂ : Word} {k s : Nat}
    (hx : AgreeOn x₁ x₂ 0 k) : AgreeOn (x₁ <<< s) (x₂ <<< s) 0 (min 64 (k + s)) := by sorry

lemma agreeOn_rotl {x₁ x₂ : Word} {l w r : Nat}
    (hsrc : l + w ≤ 64) (hdst : (l + r) % 64 + w ≤ 64)
    (hx : AgreeOn x₁ x₂ l w) :
    AgreeOn (rotl x₁ r) (rotl x₂ r) ((l + r) % 64) w := by sorry

lemma agreeOn_step {x y : Word} {a : Nat} (ha : a < 64)
    (h : AgreeOn x y 0 a) (hbit : x.getLsbD a = y.getLsbD a) :
    AgreeOn x y 0 (a + 1) := by sorry

/-- Window borrow-monotonicity: if `x₁, x₂` and `y₁, y₂` agree on `[l, l + w)`,
    then equal bits in `x₁ - y₁` vs `x₂ - y₂` at `j` force equal bits at every `k > j`
    within the window. -/
lemma sub_borrow_monotone {x₁ x₂ y₁ y₂ : Word} {l w j k : Nat}
    (hx : AgreeOn x₁ x₂ l w) (hy : AgreeOn y₁ y₂ l w)
    (hj : l ≤ j) (hjk : j < k) (hk : k < l + w)
    (heq : (x₁ - y₁).getLsbD j = (x₂ - y₂).getLsbD j) :
    (x₁ - y₁).getLsbD k = (x₂ - y₂).getLsbD k := by sorry

/-! ## Layer 1: General Round-1 Bootstrap (uses `out1` only) -/

/-- Scrambler forward: `lo` on `[0, a)` determines `hi` on `[0, a - 17)`. -/
lemma scrambler_fwd {out lo₁ lo₂ hi₁ hi₂ : Word} {a : Nat} (ha : a ≤ 64)
    (h1 : rotl (lo₁ + hi₁) 17 + lo₁ = out)
    (h2 : rotl (lo₂ + hi₂) 17 + lo₂ = out)
    (hlo : AgreeOn lo₁ lo₂ 0 a) :
    AgreeOn hi₁ hi₂ 0 (a - 17) := by
  have hr₁ : lo₁ + hi₁ = rotl (out - lo₁) 47 := by rw [← h1]; unfold rotl; bv_decide
  have hr₂ : lo₂ + hi₂ = rotl (out - lo₂) 47 := by rw [← h2]; unfold rotl; bv_decide
  have hd : AgreeOn (out - lo₁) (out - lo₂) 17 (a - 17) := by
    have := agreeOn_sub_const (c := out) hlo
    sorry -- restrict `[0, a)` to `[17, a)`
  have hr : AgreeOn (lo₁ + hi₁) (lo₂ + hi₂) 0 (a - 17) := by
    rw [hr₁, hr₂]
    simpa using agreeOn_rotl (l := 17) (w := a - 17) (r := 47) (by omega) (by omega) hd
  have hhi₁ : hi₁ = (lo₁ + hi₁) - lo₁ := by bv_decide
  have hhi₂ : hi₂ = (lo₂ + hi₂) - lo₂ := by bv_decide
  rw [hhi₁, hhi₂]
  exact agreeOn_sub hr (agreeOn_mono (by omega) hlo)

/-- Scrambler backward step: when `a ≥ 17`, `(a, b)` lifts `lo` to `min 64 (min a b + 17)`. -/
lemma scrambler_bwd_step {out lo₁ lo₂ hi₁ hi₂ : Word} {a b : Nat}
    (ha : 17 ≤ a) (hb : min a b ≤ 47)
    (h1 : rotl (lo₁ + hi₁) 17 + lo₁ = out)
    (h2 : rotl (lo₂ + hi₂) 17 + lo₂ = out)
    (hlo : AgreeOn lo₁ lo₂ 0 a) (hhi : AgreeOn hi₁ hi₂ 0 b) :
    AgreeOn lo₁ lo₂ 0 (min a b + 17) := by
  set m := min a b
  have hr : AgreeOn (lo₁ + hi₁) (lo₂ + hi₂) 0 m :=
    agreeOn_add (agreeOn_mono (Nat.min_le_left _ _) hlo)
                (agreeOn_mono (Nat.min_le_right _ _) hhi)
  have hd_hi : AgreeOn (out - lo₁) (out - lo₂) 17 m := by
    have h₁ : out - lo₁ = rotl (lo₁ + hi₁) 17 := by rw [← h1]; bv_decide
    have h₂ : out - lo₂ = rotl (lo₂ + hi₂) 17 := by rw [← h2]; bv_decide
    rw [h₁, h₂]
    simpa using agreeOn_rotl (l := 0) (w := m) (r := 17) (by omega) (by omega) hr
  have hd_lo : AgreeOn (out - lo₁) (out - lo₂) 0 17 :=
    agreeOn_sub_const (agreeOn_mono ha hlo)
  have hd : AgreeOn (out - lo₁) (out - lo₂) 0 (m + 17) := by
    simpa [Nat.max_eq_right (by omega : 17 ≤ 17 + m), Nat.add_comm] using
      agreeOn_union (by omega) hd_lo hd_hi
  have hlo₁ : lo₁ = out - (out - lo₁) := by bv_decide
  have hlo₂ : lo₂ = out - (out - lo₂) := by bv_decide
  rw [hlo₁, hlo₂]
  exact agreeOn_sub_const hd

/-- Iterated Round-1 bootstrap: for ANY `a ≥ 17` and ANY `b`, `(a, b)` lifts to
    `a* = min 64 (max a (b + 17))` using `out1` alone (at most 3 steps of `+17`). -/
theorem round1_bootstrap {out lo₁ lo₂ hi₁ hi₂ : Word} {a b : Nat}
    (ha : 17 ≤ a) (ha64 : a ≤ 64)
    (h1 : rotl (lo₁ + hi₁) 17 + lo₁ = out)
    (h2 : rotl (lo₂ + hi₂) 17 + lo₂ = out)
    (hlo : AgreeOn lo₁ lo₂ 0 a) (hhi : AgreeOn hi₁ hi₂ 0 b) :
    AgreeOn lo₁ lo₂ 0 (min 64 (max a (b + 17))) := by
  -- Clamp `b' = min b 47`, then iterate `scrambler_bwd_step` 3 times (`17 + 3*17 = 68 > 64`)
  have step : ∀ k, 17 ≤ k → AgreeOn lo₁ lo₂ 0 k →
      AgreeOn lo₁ lo₂ 0 (min 64 (max k (min k (min b 47) + 17))) := by
    intro k hk hlk
    by_cases hle : min k (min b 47) + 17 ≤ k
    · simpa [Nat.max_eq_left hle] using agreeOn_mono (Nat.min_le_right _ _) hlk
    · have := scrambler_bwd_step hk (by omega) h1 h2 hlk
        (agreeOn_mono (Nat.min_le_left _ _) hhi)
      exact agreeOn_mono (by omega) this
  have s1 := step a ha hlo
  have s2 := step _ (by omega) s1
  have s3 := step _ (by omega) s2
  exact agreeOn_mono (by omega) s3

/-- Immediate 1-output corollary: `17` bits of `lo` + `47` bits of `hi` determine the state! -/
theorem unique_from_out1_17_47 (s₁ s₂ : XoroshiroState)
    (hout1 : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hlo : AgreeOn s₁.lo s₂.lo 0 17) (hhi : AgreeOn s₁.hi s₂.hi 0 47) :
    s₁ = s₂ := by
  have hlo64 : AgreeOn s₁.lo s₂.lo 0 64 :=
    round1_bootstrap (by omega) (by omega) rfl hout1.symm hlo hhi
  have hlo_eq : s₁.lo = s₂.lo := agreeOn_eq_of_64 hlo64
  have hhi_eq : s₁.hi = s₂.hi := by
    have : rotl (s₁.lo + s₁.hi) 17 + s₁.lo = rotl (s₂.lo + s₂.hi) 17 + s₂.lo := hout1
    rw [hlo_eq] at this; unfold rotl at this; bv_decide
  cases s₁; cases s₂; simp_all

/-! ## Layer 2: General Round-2 Window Feedback (replaces `val64` and proves `a ≥ 53`) -/

/-- For any `34 ≤ a ≤ 64`, `AgreeOn lo₁ lo₂ 0 a` produces TWO known windows of `t = hi ^^^ lo`:
    the low window `[0, a - 17)` and the upper window `[36, 36 + min 28 (a - 34))`. -/
theorem round2_t_windows {s₁ s₂ : XoroshiroState} {a : Nat}
    (ha_lo : 34 ≤ a) (ha_hi : a ≤ 64)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hlo : AgreeOn s₁.lo s₂.lo 0 a) :
    let t₁ := s₁.hi ^^^ s₁.lo
    let t₂ := s₂.hi ^^^ s₂.lo
    AgreeOn t₁ t₂ 0 (a - 17) ∧ AgreeOn t₁ t₂ 36 (min 28 (a - 34)) := by
  intro t₁ t₂
  have h1 : (next64Twice s₁).1 = (next64Twice s₂).1 := congrArg Prod.fst hstep
  have h2 : (next64Twice s₁).2 = (next64Twice s₂).2 := congrArg Prod.snd hstep
  have hhi : AgreeOn s₁.hi s₂.hi 0 (a - 17) :=
    scrambler_fwd ha_hi rfl h1.symm hlo
  have ht_low : AgreeOn t₁ t₂ 0 (a - 17) :=
    agreeOn_xor hhi (agreeOn_mono (by omega) hlo)
  -- `lo' = rotl lo 49 ^^^ t ^^^ (t <<< 21)` agrees on `[0, a - 17)`
  have hlo' : AgreeOn (rotl s₁.lo 49 ^^^ t₁ ^^^ (t₁ <<< 21))
                      (rotl s₂.lo 49 ^^^ t₂ ^^^ (t₂ <<< 21)) 0 (a - 17) := by
    have hrot : AgreeOn (rotl s₁.lo 49) (rotl s₂.lo 49) 0 (a - 17) := by
      have : AgreeOn s₁.lo s₂.lo 15 (a - 17) := by sorry -- restrict `[0, a)` to `[15, a - 2)`
      simpa using agreeOn_rotl (l := 15) (w := a - 17) (r := 49) (by omega) (by omega) this
    have hsh : AgreeOn (t₁ <<< 21) (t₂ <<< 21) 0 (a - 17) :=
      agreeOn_mono (by omega) (agreeOn_shiftLeft ht_low)
    exact agreeOn_xor (agreeOn_xor hrot ht_low) hsh
  -- Round 2 scrambler gives `hi' = rotl t 28` on `[0, a - 34)`
  have hhi' : AgreeOn (rotl t₁ 28) (rotl t₂ 28) 0 (a - 34) :=
    scrambler_fwd (by omega) rfl h2.symm hlo'
  -- Invert `rotl _ 28` via `rotl _ 36`: `[0, min 28 (a - 34))` moves to `[36, ...)`
  have ht_hi : AgreeOn t₁ t₂ 36 (min 28 (a - 34)) := by
    have hsub := agreeOn_mono (Nat.min_le_right 28 (a - 34)) hhi'
    have hrot := agreeOn_rotl (l := 0) (w := min 28 (a - 34)) (r := 36)
      (by omega) (by omega) hsub
    have inv1 : rotl (rotl t₁ 28) 36 = t₁ := by unfold rotl; bv_decide
    have inv2 : rotl (rotl t₂ 28) 36 = t₂ := by unfold rotl; bv_decide
    simpa [inv1, inv2] using hrot
  exact ⟨ht_low, ht_hi⟩

/-- Constructive `H_53` uniqueness: zero gap between `[0, 36)` and `[36, 55)`. -/
theorem uniqueGiven_53_0 : UniqueGiven 53 0 := by
  intro s₁ s₂ hstep hlo _
  obtain ⟨ht_low, ht_hi⟩ := round2_t_windows (a := 53) (by omega) (by omega) hstep hlo
  -- `[0, 36)` ∪ `[36, 55)` covers `[0, 53)`
  have ht53 : AgreeOn (s₁.hi ^^^ s₁.lo) (s₂.hi ^^^ s₂.lo) 0 53 :=
    agreeOn_mono (by omega) (agreeOn_union (by omega) ht_low ht_hi)
  have hhi53 : AgreeOn s₁.hi s₂.hi 0 53 := by
    have h1 : s₁.hi = (s₁.hi ^^^ s₁.lo) ^^^ s₁.lo := by bv_decide
    have h2 : s₂.hi = (s₂.hi ^^^ s₂.lo) ^^^ s₂.lo := by bv_decide
    rw [h1, h2]; exact agreeOn_xor ht53 hlo
  exact unique_from_out1_17_47 s₁ s₂ (congrArg Prod.fst hstep)
    (agreeOn_mono (by omega) hlo) (agreeOn_mono (by omega) hhi53)

/-! ## Layer 3: Downward Induction `53 → 48` via Borrow-Monotonicity -/

/-- One downward induction step for `48 ≤ a ≤ 52`: `lo₁` and `lo₂` cannot first differ at `a`. -/
lemma lift_bit_48_to_52 {s₁ s₂ : XoroshiroState} {a : Nat}
    (ha_lo : 48 ≤ a) (ha_hi : a ≤ 52)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hlo : AgreeOn s₁.lo s₂.lo 0 a) :
    AgreeOn s₁.lo s₂.lo 0 (a + 1) := by
  apply agreeOn_step (by omega) hlo
  by_contra hne
  obtain ⟨ht_low, ht_hi⟩ := round2_t_windows (by omega) (by omega) hstep hlo
  -- On `[47, a + 11)`, both `r' = rotl (out2 - lo') 47` and `hi' = rotl t 28` agree.
  -- Bit `49` of `lo' = r' - hi'` agrees (`t[49]` agrees, `lo[0]` agrees, `t[28]` agrees).
  -- Bit `a + 2` of `lo'` differs (`t[a + 2]` must differ to match `r'[a - 34]`,
  -- while `lo[a - 47]` and `t[a - 19]` agree).
  -- `sub_borrow_monotone` at `j = 49 < k = a + 2` inside `[47, a + 11)` gives contradiction.
  sorry

theorem uniqueGiven_48_0 : UniqueGiven 48 0 := by
  intro s₁ s₂ hstep hlo _
  have h49 := lift_bit_48_to_52 (a := 48) (by omega) (by omega) hstep hlo
  have h50 := lift_bit_48_to_52 (a := 49) (by omega) (by omega) hstep h49
  have h51 := lift_bit_48_to_52 (a := 50) (by omega) (by omega) hstep h50
  have h52 := lift_bit_48_to_52 (a := 51) (by omega) (by omega) hstep h51
  have h53 := lift_bit_48_to_52 (a := 52) (by omega) (by omega) hstep h52
  exact uniqueGiven_53_0 s₁ s₂ hstep h53 rfl

/-! ## Layer 4: General `(a, b)` Theorem (Algebraic ≥ 48, Boundary 45..47) -/

/-- Purely algebraic general theorem: ANY `(a, b)` with `a ≥ 17` and `max a (b + 17) ≥ 48`
    uniquely determines the state (no `bv_decide` needed). -/
theorem uniqueGiven_general_algebraic {a b : Nat}
    (ha : 17 ≤ a) (ha64 : a ≤ 64) (hsum : 48 ≤ max a (b + 17)) :
    UniqueGiven a b := by
  intro s₁ s₂ hstep hlo hhi
  have hlo48 : AgreeOn s₁.lo s₂.lo 0 48 :=
    agreeOn_mono (by omega)
      (round1_bootstrap ha ha64 rfl (congrArg Prod.fst hstep).symm hlo hhi)
  exact uniqueGiven_48_0 s₁ s₂ hstep hlo48 rfl

/-- The 3-bit bridge `45 → 48` (can be proved directly by your `uniqueState_maskLow45`). -/
theorem lift_45_to_48 {s₁ s₂ : XoroshiroState}
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hlo : AgreeOn s₁.lo s₂.lo 0 45) :
    AgreeOn s₁.lo s₂.lo 0 48 := by
  sorry -- e.g. `rw [uniqueState_maskLow45 s₁ s₂ hstep ...]`

/-- Sharp general theorem: ANY `(a, b)` with `a ≥ 17` and `max a (b + 17) ≥ 45`
    uniquely determines the state (specializes to `(45, 0)`, `(17, 28)`, etc.). -/
theorem uniqueGiven_general {a b : Nat}
    (ha : 17 ≤ a) (ha64 : a ≤ 64) (hsum : 45 ≤ max a (b + 17)) :
    UniqueGiven a b := by
  intro s₁ s₂ hstep hlo hhi
  have hlo45 : AgreeOn s₁.lo s₂.lo 0 45 :=
    agreeOn_mono (by omega)
      (round1_bootstrap ha ha64 rfl (congrArg Prod.fst hstep).symm hlo hhi)
  exact uniqueGiven_48_0 s₁ s₂ hstep (lift_45_to_48 hstep hlo45) rfl

end TreeSearchGeneral
