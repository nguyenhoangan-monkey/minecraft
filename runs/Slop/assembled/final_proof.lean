import Minecraft.Decoration.Example_1_0

/-!
Companion statement for the proved theorem in
`Minecraft/Decoration/Example_1_0.lean`.
-/

#check example_1_0

theorem example_1_0_statement :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
by
  exact example_1_0
