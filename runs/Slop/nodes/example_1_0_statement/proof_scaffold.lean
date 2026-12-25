-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Example_1_0

/-!
Companion statement for the proved theorem in
`Minecraft/Decoration/Example_1_0.lean`.
-/

#check example_1_0
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem example_1_0_statement :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
by
  exact example_1_0
-- [END_PROOF]