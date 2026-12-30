import Minecraft.Decoration.Definition
import Minecraft.Decoration.Example_1_0
set_option maxHeartbeats 4000000

theorem abstract_3_2pow58_impossible
    (F : u64 → u64) (parity : Bool)
    (hshell : TwoAdicShell F parity)
    (hobs : CircuitObstruction F) :
    ¬ DecorationSeedTheoremFor F 3 (2 ^ 58) := by
  sorry
