import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

theorem probe_ax_test : (12345678 : ℕ) * 3 = 37037034 := by
  native_decide
