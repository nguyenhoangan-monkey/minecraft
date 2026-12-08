module

import Std.Tactic.BVDecide
public import Xoroshiro.Peel42Naive.Predicates

@[expose] public section

theorem bits01_0 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 0#3) = 0#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_1 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 1#3) = 1#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_2 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 2#3) = 2#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_3 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 3#3) = 3#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_4 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 4#3) = 0#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_5 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 5#3) = 1#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_6 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 6#3) = 2#2 := by
  dsimp only [mkU]; bv_decide
theorem bits01_7 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 7#3) = 3#2 := by
  dsimp only [mkU]; bv_decide

theorem bit0_0 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 0#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_1 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 1#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_2 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 2#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_3 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 3#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_4 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 4#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_5 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 5#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_6 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 6#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem bit0_7 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 7#3) = 1#1 := by
  dsimp only [mkU]; bv_decide


theorem bv2_0_ne_1 : (0#2 = 1#2) = False := by decide
theorem bv2_0_ne_2 : (0#2 = 2#2) = False := by decide
theorem bv2_0_ne_3 : (0#2 = 3#2) = False := by decide
theorem bv2_1_ne_0 : (1#2 = 0#2) = False := by decide
theorem bv2_1_ne_2 : (1#2 = 2#2) = False := by decide
theorem bv2_1_ne_3 : (1#2 = 3#2) = False := by decide
theorem bv2_2_ne_0 : (2#2 = 0#2) = False := by decide
theorem bv2_2_ne_1 : (2#2 = 1#2) = False := by decide
theorem bv2_2_ne_3 : (2#2 = 3#2) = False := by decide
theorem bv2_3_ne_0 : (3#2 = 0#2) = False := by decide
theorem bv2_3_ne_1 : (3#2 = 1#2) = False := by decide
theorem bv2_3_ne_2 : (3#2 = 2#2) = False := by decide

end
