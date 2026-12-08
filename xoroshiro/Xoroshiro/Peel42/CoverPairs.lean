module

import Std.Tactic.BVDecide
import Xoroshiro.Peel42.Prober
public import Xoroshiro.Peel42.Cover
public import Xoroshiro.Peel42.Predicates
public import Xoroshiro.SATProber

/-!
Existing `of_pair` only eliminates cubes when the *first two* tags `(t₀, t₁)` collide.
Generalizing to any pair among `{t₀, t₁, t₂}` lets any UNSAT opposite-parity pair delete
6 cubes across the cover immediately.
-/

@[expose] public section

def Cube42 (t₀ t₁ t₂ : BitVec 3) : Prop :=
  NoTagCollisionsFast 42 peel42 t₀ [t₁, t₂]

/-- 2-state pair UNSAT predicate (run with a 5–10s SAT timeout per pair).
Note: `{0,4}`, `{2,6}`, `{1,5}`, `{3,7}` are GUARANTEED SAT (they host `(44,1)` witnesses),
so only test the 8 remaining same-parity pairs and 16 opposite-parity pairs. -/
def Pair42UNSAT (t₀ t₁ : BitVec 3) : Prop :=
  NoTagCollisionsFast 42 peel42 t₀ [t₁]

theorem cube42_of_pair_01 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₀ t₁) : Cube42 t₀ t₁ t₂ := sorry

theorem cube42_of_pair_02 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₀ t₂) : Cube42 t₀ t₁ t₂ := sorry

theorem cube42_of_pair_12 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₁ t₂) : Cube42 t₀ t₁ t₂ := sorry

-- 8 non-44-bit same-parity candidates (each UNSAT eliminates 4 cubes via `cube42_of_pair_01`)
theorem pair42_02_unsat : Pair42UNSAT 0#3 2#3 := sorry
theorem pair42_06_unsat : Pair42UNSAT 0#3 6#3 := sorry
theorem pair42_24_unsat : Pair42UNSAT 2#3 4#3 := sorry
theorem pair42_46_unsat : Pair42UNSAT 4#3 6#3 := sorry
theorem pair42_13_unsat : Pair42UNSAT 1#3 3#3 := sorry
theorem pair42_17_unsat : Pair42UNSAT 1#3 7#3 := sorry
theorem pair42_35_unsat : Pair42UNSAT 3#3 5#3 := sorry
theorem pair42_57_unsat : Pair42UNSAT 5#3 7#3 := sorry

-- 16 opposite-parity candidates: `Pair42UNSAT e o` for `e ∈ {0,2,4,6}`, `o ∈ {1,3,5,7}`
-- (each UNSAT eliminates 6 cubes via `cube42_of_pair_02` and `cube42_of_pair_12`)
theorem pair42_01_unsat : Pair42UNSAT 0#3 1#3 := sorry
theorem pair42_03_unsat : Pair42UNSAT 0#3 3#3 := sorry
theorem pair42_05_unsat : Pair42UNSAT 0#3 5#3 := sorry
theorem pair42_07_unsat : Pair42UNSAT 0#3 7#3 := sorry

theorem pair42_21_unsat : Pair42UNSAT 2#3 1#3 := sorry
theorem pair42_23_unsat : Pair42UNSAT 2#3 3#3 := sorry
theorem pair42_25_unsat : Pair42UNSAT 2#3 5#3 := sorry
theorem pair42_27_unsat : Pair42UNSAT 2#3 7#3 := sorry

theorem pair42_41_unsat : Pair42UNSAT 4#3 1#3 := sorry
theorem pair42_43_unsat : Pair42UNSAT 4#3 3#3 := sorry
theorem pair42_45_unsat : Pair42UNSAT 4#3 5#3 := sorry
theorem pair42_47_unsat : Pair42UNSAT 4#3 7#3 := sorry

theorem pair42_61_unsat : Pair42UNSAT 6#3 1#3 := sorry
theorem pair42_63_unsat : Pair42UNSAT 6#3 3#3 := sorry
theorem pair42_65_unsat : Pair42UNSAT 6#3 5#3 := sorry
theorem pair42_67_unsat : Pair42UNSAT 6#3 7#3 := sorry

end
