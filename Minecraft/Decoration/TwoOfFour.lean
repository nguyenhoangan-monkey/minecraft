module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Std.Tactic.BVDecide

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
reduction to `High59Unranker`; the circuit itself and its cost come later.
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

/-- The coordinate of a target inside its coset. -/
def cosetSel (t : BitVec 59) : BitVec 2 :=
  t.extractLsb' 23 2 ^^^ 3#2

/-- The coset of a target: fold out its `V₀` coordinate, then delete bits 23 and 24. -/
def cosetIndex (t : BitVec 59) : BitVec 57 :=
  let r := t ^^^ v0Target (cosetSel t)
  (r.setWidth 23).setWidth 57 ||| ((r >>> 25).setWidth 57 <<< 23)

theorem candidate_cosetIndex (t : BitVec 59) :
    candidate (cosetIndex t) (cosetSel t) = t := by
  simp only [candidate, cosetIndex, cosetRep, cosetSel, v0Target]
  bv_decide

/-- Different (coset, coordinate) pairs give different targets. -/
theorem candidate_inj {c c' : BitVec 57} {δ δ' : BitVec 2}
    (h : candidate c δ = candidate c' δ') : c = c' ∧ δ = δ' := by
  simp only [candidate, cosetRep, v0Target] at h
  constructor <;> bv_decide

/--
The world whose observation is `o` and whose high 59 bits are `x`. At `(1, 0)` the mask is
`16`, so the low 5 bits of the world are the low 5 bits of `o ^^^ 16`.
-/
@[expose] public def worldOf (o : u64) (x : BitVec 59) : u64 :=
  (x.setWidth 64 <<< 5) ||| ((o ^^^ 16).setWidth 5).setWidth 64

theorem worldOf_high59 (o : u64) (x : BitVec 59) : (worldOf o x).extractLsb' 5 59 = x := by
  simp only [worldOf]
  bv_decide

theorem worldOf_decorationSeed (w : u64) :
    worldOf (decorationSeed w 1 0) (w.extractLsb' 5 59) = w := by
  have hlow := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 : u64) * 1 + (16 : u64) * 0 = 16 := by decide
  rw [hm] at hlow
  simp only [worldOf, hlow]
  bv_decide

/--
The low five world bits are wired from the observation, never guessed: bits `0..3` copy
`o[0..3]`, and bit 4 is `!o[4]` because the `(1, 0)` mask is `16`.
-/
public theorem worldOf_getLsbD_low (o : u64) (x : BitVec 59) {i : Nat} (hi : i < 5) :
    (worldOf o x).getLsbD i = (o.getLsbD i ^^ decide (i = 4)) := by
  interval_cases i <;> simp only [worldOf] <;> bv_decide

/--
So the SplitMix input `x₀ = world ^^^ kSilver` has its low five bits fixed by the
observation alone: `x₀[0..4] = o[0..4] ^^^ 16 ^^^ kSilver[0..4]`, the same for every
candidate and every guess.
-/
public theorem worldOf_xor_kSilver_low5 (o : u64) (x : BitVec 59) :
    (worldOf o x ^^^ kSilver).setWidth 5 = (o ^^^ 16 ^^^ kSilver).setWidth 5 := by
  simp only [worldOf, kSilver]
  bv_decide

/-- The `V₀` offset with coordinate `δ` in world coordinates: bits `28, 58` and `29, 59`. -/
@[expose] public def v0World (δ : BitVec 2) : u64 :=
  (δ.setWidth 64 <<< 28) ||| (δ.setWidth 64 <<< 58)

/-- Member `δ` of a coset is the representative's world XOR `δ` on bits `28..29` and `58..59`. -/
public theorem worldOf_candidate (o : u64) (c : BitVec 57) (δ : BitVec 2) :
    worldOf o (candidate c δ) = worldOf o (cosetRep c) ^^^ v0World δ := by
  simp only [worldOf, candidate, cosetRep, v0Target, v0World]
  bv_decide

/-- The representative pins exactly SplitMix input bits `x₀[28..29]` to zero. -/
public theorem cosetRep_x0_pinned (o : u64) (c : BitVec 57) :
    (worldOf o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
  simp only [worldOf, cosetRep, kSilver]
  bv_decide

/--
The 57 coset bits fill world bits `5..27` and `30..63` in order, so world bits `58..59` come
from the guess like any other high bit.
-/
public theorem cosetRep_guess_bits (o : u64) (c : BitVec 57) :
    (worldOf o (cosetRep c)).extractLsb' 5 23 = c.extractLsb' 0 23 ∧
      (worldOf o (cosetRep c)).extractLsb' 30 34 = c.extractLsb' 23 34 := by
  simp only [worldOf, cosetRep]
  constructor <;> bv_decide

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
