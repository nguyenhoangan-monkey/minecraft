import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

/--
Whitebox `V₀`-differential 2-of-4 unranker for chunk `(1, 0)`: if no observation has three
consistent members in one `V₀` coset, the high 59 bits of the world seed can be recovered from
`decorationSeed world 1 0` and a guess from a list of at most `2^58` candidates by a circuit of
at most 42000 affine-LUT gates.
-/
theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000 := by
  sorry
