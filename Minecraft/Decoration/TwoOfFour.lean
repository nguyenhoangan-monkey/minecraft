module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace

/-!
# The 2-of-4 unranker at chunk `(1, 0)`: guess encoding and coverage

The target is `t := world.extractLsb' 5 59`, so target bit `j` is world bit `j + 5`.
The subspace `V₀ = span(2^28 ⊕ 2^58, 2^29 ⊕ 2^59)` of world seeds becomes the span of
target bits `{23, 53}` and `{24, 54}`, so every target lies in a coset of four.

A guess names a coset (57 bits) and one selector bit `t`. The circuit tests the three
members `δ ∈ {1, 2, 3}` against the observation and outputs the first (`t = false`) or
second (`t = true`) consistent one, falling back to the untested member `δ = 0`.
Two guesses per coset reach every consistent member exactly when no observation has three
consistent members in one coset (`NoV0Triple`). This file proves that equivalence and the
reduction to `High59Unranker`; the circuit itself and its cost are in `V0Unranker`.
-/

/-- The `V₀` offset with coordinate `δ`: `δ₀` flips target bits 23 and 53, `δ₁` flips 24 and 54. -/
@[expose] public def v0Target (δ : BitVec 2) : BitVec 59 :=
  (δ.setWidth 59 <<< 23) ||| (δ.setWidth 59 <<< 53)

/--
The coset representative: `c` with the bits `1, 1` inserted at target positions 23 and 24.
Those are world bits 28 and 29, and `kSilver[28..29] = 3`, so the representative has
SplitMix input `x₀[28..29] = 0`. Then member `δ` has `x[28..29] = δ`, and for `δ ≠ 0`
adding `kGolden` always carries into bit 30.
-/
@[expose] public def cosetRep (c : BitVec 57) : BitVec 59 :=
  (c.setWidth 23).setWidth 59 ||| (3#59 <<< 23) ||| ((c >>> 23).setWidth 59 <<< 25)

/-- Member `δ` of coset `c`. -/
@[expose] public def candidate (c : BitVec 57) (δ : BitVec 2) : BitVec 59 :=
  cosetRep c ^^^ v0Target δ

/-- Bit `i` of the coset representative: the coset bits, with `1, 1` spliced in at 23 and 24. -/
public theorem cosetRep_getLsbD (c : BitVec 57) {i : Nat} (hi : i < 59) :
    (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
  simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h23 : i < 23
  · simp [h23, show ¬ 25 ≤ i by omega]
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      · simp
      · simp
        decide
    · have h3 : Nat.testBit 3 (i - 23) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]

/-- Bit `i` of the `V₀` offset: `δ₀` at 23 and 53, `δ₁` at 24 and 54, zero elsewhere. -/
theorem v0Target_getLsbD (δ : BitVec 2) {i : Nat} (hi : i < 59) :
    (v0Target δ).getLsbD i =
      if i = 23 then δ.getLsbD 0 else if i = 24 then δ.getLsbD 1
      else if i = 53 then δ.getLsbD 0 else if i = 54 then δ.getLsbD 1 else false := by
  simp only [v0Target, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases h23 : i < 23
  · simp [h23, show i < 53 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega,
      show i ≠ 53 by omega, show i ≠ 54 by omega]
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      all_goals simp
    · by_cases h53 : i < 53
      · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
          show i ≠ 53 by omega, show i ≠ 54 by omega,
          BitVec.getLsbD_of_ge δ (i - 23) (by omega)]
      · by_cases h55 : i < 55
        · obtain rfl | rfl : i = 53 ∨ i = 54 := by omega
          all_goals simp
        · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
            show i ≠ 53 by omega, show i ≠ 54 by omega,
            BitVec.getLsbD_of_ge δ (i - 23) (by omega),
            BitVec.getLsbD_of_ge δ (i - 53) (by omega)]

/--
Bit `i` of member `δ` of coset `c`. Only four bits depend on `δ`: bits 23 and 24 are the
inserted ones flipped by `δ`, and bits 53 and 54 are coset bits 51 and 52 flipped by `δ`.
-/
public theorem candidate_getLsbD (c : BitVec 57) (δ : BitVec 2) {i : Nat} (hi : i < 59) :
    (candidate c δ).getLsbD i =
      if i < 23 then c.getLsbD i
      else if i = 23 then (true ^^ δ.getLsbD 0)
      else if i = 24 then (true ^^ δ.getLsbD 1)
      else if i = 53 then (c.getLsbD 51 ^^ δ.getLsbD 0)
      else if i = 54 then (c.getLsbD 52 ^^ δ.getLsbD 1)
      else c.getLsbD (i - 2) := by
  rw [candidate, BitVec.getLsbD_xor, cosetRep_getLsbD c hi, v0Target_getLsbD δ hi]
  by_cases h23 : i < 23
  · simp [h23, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 53 by omega,
      show i ≠ 54 by omega]
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      all_goals simp
    · by_cases h5355 : i = 53 ∨ i = 54
      · rcases h5355 with rfl | rfl <;> simp
      · simp [h23, h25, show i ≠ 23 by omega, show i ≠ 24 by omega,
          show i ≠ 53 by omega, show i ≠ 54 by omega]

/-- The coordinate of a target inside its coset. -/
def cosetSel (t : BitVec 59) : BitVec 2 :=
  t.extractLsb' 23 2 ^^^ 3#2

/-- The coset of a target: fold out its `V₀` coordinate, then delete bits 23 and 24. -/
def cosetIndex (t : BitVec 59) : BitVec 57 :=
  let r := t ^^^ v0Target (cosetSel t)
  (r.setWidth 23).setWidth 57 ||| ((r >>> 25).setWidth 57 <<< 23)

theorem candidate_cosetIndex (t : BitVec 59) :
    candidate (cosetIndex t) (cosetSel t) = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [candidate, BitVec.getLsbD_xor, cosetRep_getLsbD _ hi]
  simp only [cosetIndex, cosetSel]
  by_cases h23 : i < 23
  · simp only [h23, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, show i < 57 by omega, decide_true,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    generalize t.getLsbD i = a
    generalize (v0Target (t.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
    cases a <;> cases b <;> rfl
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      all_goals simp [v0Target]
    · simp only [h23, h25, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
        show i - 2 < 57 by omega, show ¬ i - 2 < 23 by omega, show i - 2 - 23 < 57 by omega,
        show 25 + (i - 2 - 23) = i by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, Bool.false_and, Bool.false_or]
      generalize t.getLsbD i = a
      generalize (v0Target (t.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
      cases a <;> cases b <;> rfl

/-- The coordinate of a member is read back from its bits 23 and 24. -/
theorem cosetSel_candidate (c : BitVec 57) (δ : BitVec 2) : cosetSel (candidate c δ) = δ := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [cosetSel, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
      candidate_getLsbD c δ (show 23 + 0 < 59 by omega)]
    simp
  · rw [cosetSel, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
      candidate_getLsbD c δ (show 23 + 1 < 59 by omega)]
    simp

/-- The coset of a member is read back by folding out its coordinate and deleting bits 23, 24. -/
theorem cosetIndex_candidate (c : BitVec 57) (δ : BitVec 2) :
    cosetIndex (candidate c δ) = c := by
  have hr : candidate c δ ^^^ v0Target (cosetSel (candidate c δ)) = cosetRep c := by
    rw [cosetSel_candidate, candidate, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [cosetIndex, hr, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  by_cases h23 : j < 23
  · simp [h23, cosetRep_getLsbD c (show j < 59 by omega)]
  · simp [h23, cosetRep_getLsbD c (show 25 + (j - 23) < 59 by omega),
      show j - 23 < 57 by omega, show ¬ 25 + (j - 23) < 23 by omega,
      show ¬ 25 + (j - 23) < 25 by omega, show 25 + (j - 23) - 2 = j by omega]

/-- Different (coset, coordinate) pairs give different targets. -/
theorem candidate_inj {c c' : BitVec 57} {δ δ' : BitVec 2}
    (h : candidate c δ = candidate c' δ') : c = c' ∧ δ = δ' :=
  ⟨by rw [← cosetIndex_candidate c δ, h, cosetIndex_candidate],
    by rw [← cosetSel_candidate c δ, h, cosetSel_candidate]⟩

/--
The world whose observation is `o` and whose high 59 bits are `x`. At `(1, 0)` the mask is
`16`, so the low 5 bits of the world are the low 5 bits of `o ^^^ 16`.
-/
@[expose] public def worldOf (o : u64) (x : BitVec 59) : u64 :=
  (x.setWidth 64 <<< 5) ||| ((o ^^^ 16).setWidth 5).setWidth 64

/-- World bit `j + 5` is target bit `j`. -/
public theorem worldOf_getLsbD_high (o : u64) (x : BitVec 59) {j : Nat} (hj : j < 59) :
    (worldOf o x).getLsbD (5 + j) = x.getLsbD j := by
  simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    show 5 + j < 64 by omega, show ¬ 5 + j < 5 by omega, show 5 + j - 5 = j by omega,
    show j < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
    Bool.false_and, Bool.or_false]

theorem worldOf_high59 (o : u64) (x : BitVec 59) : (worldOf o x).extractLsb' 5 59 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    worldOf_getLsbD_high o x hj]

theorem worldOf_decorationSeed (w : u64) :
    worldOf (decorationSeed w 1 0) (w.extractLsb' 5 59) = w := by
  have hlow := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 : u64) * 1 + (16 : u64) * 0 = 16 := by decide
  rw [hm] at hlow
  simp only [worldOf, hlow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h5 : i < 5
  · simp [h5]
  · simp [h5, show i - 5 < 59 by omega, show i - 5 < 64 by omega,
      show 5 + (i - 5) = i by omega]

/--
The low five world bits are wired from the observation, never guessed: bits `0..3` copy
`o[0..3]`, and bit 4 is `!o[4]` because the `(1, 0)` mask is `16`.
-/
public theorem worldOf_getLsbD_low (o : u64) (x : BitVec 59) {i : Nat} (hi : i < 5) :
    (worldOf o x).getLsbD i = (o.getLsbD i ^^ decide (i = 4)) := by
  have h16 : ∀ i, i < 5 → Nat.testBit 16 i = decide (i = 4) := by decide
  simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, h16 i hi, hi,
    show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_or]

/--
So the SplitMix input `x₀ = world ^^^ kSilver` has its low five bits fixed by the
observation alone: `x₀[0..4] = o[0..4] ^^^ 16 ^^^ kSilver[0..4]`, the same for every
candidate and every guess.
-/
public theorem worldOf_xor_kSilver_low5 (o : u64) (x : BitVec 59) :
    (worldOf o x ^^^ kSilver).setWidth 5 = (o ^^^ 16 ^^^ kSilver).setWidth 5 := by
  have h16 : ∀ i, i < 5 → (16 : u64).getLsbD i = decide (i = 4) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
    worldOf_getLsbD_low o x hi, h16 i hi]

/-- The `V₀` offset with coordinate `δ` in world coordinates: bits `28, 58` and `29, 59`. -/
@[expose] public def v0World (δ : BitVec 2) : u64 :=
  (δ.setWidth 64 <<< 28) ||| (δ.setWidth 64 <<< 58)

/-- Member `δ` of a coset is the representative's world XOR `δ` on bits `28..29` and `58..59`. -/
public theorem worldOf_candidate (o : u64) (c : BitVec 57) (δ : BitVec 2) :
    worldOf o (candidate c δ) = worldOf o (cosetRep c) ^^^ v0World δ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [worldOf, candidate, v0World, v0Target, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h5 : i < 5
  · simp [h5, show i < 28 by omega, show i < 58 by omega]
  · by_cases h28 : i < 28
    · simp [h5, h28, show i < 58 by omega, show i - 5 < 59 by omega,
        show i - 5 < 23 by omega, show i - 5 < 53 by omega]
    · by_cases h58 : i < 58
      · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
          show i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
          show i - 5 < 64 by omega, show i - 28 < 59 by omega, show i - 28 < 64 by omega]
      · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
          show ¬ i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
          show i - 5 - 53 = i - 58 by omega, show i - 5 < 64 by omega,
          show i - 28 < 59 by omega, show i - 28 < 64 by omega, show i - 58 < 59 by omega,
          show i - 58 < 64 by omega]

/-- The representative pins exactly SplitMix input bits `x₀[28..29]` to zero. -/
public theorem cosetRep_x0_pinned (o : u64) (c : BitVec 57) :
    (worldOf o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
  have hk28 : kSilver.getLsbD 28 = true := by decide
  have hk29 : kSilver.getLsbD 29 = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [worldOf, cosetRep, hk28]
  · simp [worldOf, cosetRep, hk29]

/--
The 57 coset bits fill world bits `5..27` and `30..63` in order, so world bits `58..59` come
from the guess like any other high bit.
-/
public theorem cosetRep_guess_bits (o : u64) (c : BitVec 57) :
    (worldOf o (cosetRep c)).extractLsb' 5 23 = c.extractLsb' 0 23 ∧
      (worldOf o (cosetRep c)).extractLsb' 30 34 = c.extractLsb' 23 34 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  · rw [worldOf_getLsbD_high o _ (by omega), cosetRep_getLsbD c (by omega)]
    simp [hj]
  · rw [show 30 + j = 5 + (25 + j) by omega, worldOf_getLsbD_high o _ (by omega),
      cosetRep_getLsbD c (by omega)]
    simp [show ¬ 25 + j < 23 by omega, show ¬ 25 + j < 25 by omega,
      show 25 + j - 2 = 23 + j by omega]

/-- Target `x` is consistent with observation `o`: its world really produces `o`. -/
@[expose] public def consistent (o : u64) (x : BitVec 59) : Bool :=
  decorationSeed (worldOf o x) 1 0 == o

/--
The selector logic. `p` marks the consistent members; only `δ ∈ {1, 2, 3}` are tested.
`t = false` gives the first tested consistent member and `t = true` the second, and either
falls back to `δ = 0` when there are not enough.
-/
@[expose] public def pick (p : BitVec 2 → Bool) (t : Bool) : BitVec 2 :=
  (([1, 2, 3] : List (BitVec 2)).filter p ++ [0]).getD t.toNat 0

/-- The function the 2-of-4 circuit must compute from the observation and a guess. -/
@[expose] public def twoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick (fun δ => consistent o (candidate c δ)) t)

/--
No observation has three consistent members in one `V₀` coset. The untested member `δ = 0`
counts too: it is only ever reached as the fallback.
-/
@[expose] public def NoV0Triple : Prop :=
  ∀ (o : u64) (c : BitVec 57),
    (([0, 1, 2, 3] : List (BitVec 2)).filter fun δ => consistent o (candidate c δ)).length ≤ 2

theorem bitVec2_cases (δ : BitVec 2) : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by
  revert δ
  decide

/-- With at most two marked members, the two selector values reach every marked member. -/
theorem pick_covers (p : BitVec 2 → Bool) (δ : BitVec 2) (hδ : p δ = true)
    (hlen : (([0, 1, 2, 3] : List (BitVec 2)).filter p).length ≤ 2) :
    ∃ t : Bool, pick p t = δ := by
  simp only [pick, Bool.exists_bool]
  rcases bitVec2_cases δ with rfl | rfl | rfl | rfl <;>
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
  simp_all [List.filter]

/-- With three or more marked members, some marked member is reached by neither selector. -/
theorem pick_misses (p : BitVec 2 → Bool)
    (hlen : 2 < (([0, 1, 2, 3] : List (BitVec 2)).filter p).length) :
    ∃ δ, p δ = true ∧ ∀ t : Bool, pick p t ≠ δ := by
  simp only [pick, Bool.forall_bool]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
  simp_all [List.filter]
  all_goals first
    | exact ⟨0, h0, by decide⟩
    | exact ⟨3, h3, by decide⟩

/--
The 2-of-4 encoding reaches every world exactly when `NoV0Triple` holds.

If no coset has three consistent members, a world sits at position 0 or 1 of its coset's
consistent list (or is the fallback), so one of its two guesses outputs it. If some coset has
three consistent members for an observation, the two guesses for that coset output at most two
of them, and the world behind a third one is never produced.
-/
public theorem twoOfFour_covers_iff :
    (∀ w : u64, ∃ (c : BitVec 57) (t : Bool),
      twoOfFour (decorationSeed w 1 0) c t = w.extractLsb' 5 59) ↔ NoV0Triple := by
  constructor
  · intro hcov o c
    by_contra hlen
    obtain ⟨δ, hδ, hmiss⟩ := pick_misses _ (Nat.lt_of_not_le hlen)
    -- The world behind the missed member produces `o` and has that member as its target.
    set w := worldOf o (candidate c δ)
    have hD : decorationSeed w 1 0 = o := by simpa [consistent] using hδ
    obtain ⟨c', t, ht⟩ := hcov w
    rw [hD, worldOf_high59] at ht
    obtain ⟨rfl, hpick⟩ := candidate_inj ht
    exact hmiss t hpick
  · intro htri w
    -- The world's own target is a consistent member of its coset.
    have hcons : consistent (decorationSeed w 1 0)
        (candidate (cosetIndex (w.extractLsb' 5 59)) (cosetSel (w.extractLsb' 5 59))) := by
      rw [consistent, candidate_cosetIndex, worldOf_decorationSeed]
      exact beq_self_eq_true _
    obtain ⟨t, ht⟩ := pick_covers _ _ hcons (htri _ _)
    exact ⟨cosetIndex _, t, by rw [twoOfFour, ht, candidate_cosetIndex]⟩

/-- Guesses are `g = 2c + t` with `rs = [2^57, 2]`: the coset index, then the selector bit. -/
@[expose] public def guessCoset (g : Fin [2 ^ 57, 2].prod) : BitVec 57 :=
  BitVec.ofNat 57 (g.val / 2)

@[expose] public def guessSel (g : Fin [2 ^ 57, 2].prod) : Bool :=
  g.val % 2 == 1

theorem exists_guess (c : BitVec 57) (t : Bool) :
    ∃ g : Fin [2 ^ 57, 2].prod, guessCoset g = c ∧ guessSel g = t := by
  have hc := c.isLt
  refine ⟨⟨2 * c.toNat + t.toNat, ?_⟩, ?_, ?_⟩
  · cases t <;> simp [List.prod] <;> omega
  · apply BitVec.eq_of_toNat_eq
    cases t <;> simp [guessCoset]
    omega
  · cases t <;> simp [guessSel]

/-- The first 57 guess wires carry the coset index, bit by bit. -/
public theorem inputWires_guessCoset (o : u64) (g : Fin [2 ^ 57, 2].prod)
    (i : Fin (Nat.clog 2 (2 ^ 57))) :
    inputWires [2 ^ 57, 2] o g (Fin.natAdd 64 (Fin.castAdd (digitWidth [2]) i)) =
      (guessCoset g).getLsbD i := by
  have hi : (i : Nat) < 57 := by
    have := i.isLt
    have h57 : Nat.clog 2 (2 ^ 57) = 57 := Nat.clog_pow 2 57 (by norm_num)
    omega
  refine (inputWires_natAdd [2 ^ 57, 2] o g _).trans ?_
  refine (digitBits_cons_castAdd _ _ g i).trans ?_
  simp only [guessCoset, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rfl

/-- The last guess wire carries the selector bit. -/
public theorem inputWires_guessSel (o : u64) (g : Fin [2 ^ 57, 2].prod)
    (j : Fin (digitWidth [2])) :
    inputWires [2 ^ 57, 2] o g (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57)) j)) =
      guessSel g := by
  have hj : (j : Nat) = 0 := by
    have := j.isLt
    have h1 : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by norm_num)
    simp only [digitWidth] at this
    omega
  refine (inputWires_natAdd [2 ^ 57, 2] o g _).trans ?_
  refine (digitBits_cons_natAdd _ _ g j).trans ?_
  rw [digitBits_singleton, hj]
  show (g.val % 2).testBit 0 = (g.val % 2 == 1)
  rcases Nat.mod_two_eq_zero_or_one g.val with h | h <;> simp [h]

/--
Any circuit computing `twoOfFour` from the observation and a guess is a `High59Unranker`
for `(1, 0)` with `2^58` guesses, provided no observation has three consistent members in a
`V₀` coset.
-/
public theorem high59Unranker_of_twoOfFour {budget : Nat}
    (circ : LUTCircuit (64 + digitWidth [2 ^ 57, 2]) 59)
    (hcost : circ.program.cost affineLUTCost ≤ budget)
    (hspec : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      BitVec.ofFnLE (circ.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
        twoOfFour o (guessCoset g) (guessSel g))
    (htri : NoV0Triple) :
    High59Unranker 1 0 budget := by
  refine ⟨[2 ^ 57, 2], circ, by simp [List.prod], by simp [List.prod], hcost, fun w => ?_⟩
  obtain ⟨c, t, hct⟩ := twoOfFour_covers_iff.mpr htri w
  obtain ⟨g, rfl, rfl⟩ := exists_guess c t
  exact ⟨g, (hspec _ g).trans hct⟩
