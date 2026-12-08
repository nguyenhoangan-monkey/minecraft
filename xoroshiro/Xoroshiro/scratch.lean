import Xoroshiro.OptimalBounds
import Xoroshiro.SATProber

theorem known_bounds_summary :
    SufficientBits 45 1 ∧
    SufficientBits 43 2 ∧
    (∀ a ≤ 45, NecessaryBits a 1) :=
  ⟨TreeSearch45.sufficient_classical,
   UNSATCube43.sufficient,
   Naive45.necessary_le_45bits_one⟩


-- theorem generic1 : SufficientBits 4 2 := by
--   probe_bits


-- -- slower
-- theorem generic1 : SufficientBits 43 2 := by
--   probe_sufficient_bits

-- private theorem cube43_00 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 1#2] := by probe_cube_with peel43
-- private theorem cube43_01 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 3#2] := by probe_cube_with peel43
-- private theorem cube43_10 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 0#2] := by probe_cube_with peel43
-- private theorem cube43_11 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 2#2] := by probe_cube_with peel43

-- theorem sufficientBits_43_2 : SufficientBits 43 2 :=
--   sufficientBits_of_atMostCollisions
--     (atMostCollisions_43_2_of_cubes peel43_sound cube43_00 cube43_01 cube43_10 cube43_11)
