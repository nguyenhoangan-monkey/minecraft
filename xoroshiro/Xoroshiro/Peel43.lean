import Xoroshiro.WorldToDecoration
import Xoroshiro.SATProber

private theorem cube43_00 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 1#2] := by probe_cube_43_2
private theorem cube43_01 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 3#2] := by probe_cube_43_2
private theorem cube43_10 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 0#2] := by probe_cube_43_2
private theorem cube43_11 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 2#2] := by probe_cube_43_2

theorem sufficient : SufficientBits 43 2 :=
  sufficientBits_of_atMostCollisions
    (atMostCollisions_43_2_of_cubes peel43_sound cube43_00 cube43_01 cube43_10 cube43_11)
