import Xoroshiro.OptimalBounds

theorem known_bounds_summary :
    SufficientBits 45 1 ∧
    SufficientBits 43 2 ∧
    (∀ a ≤ 45, NecessaryBits a 1) :=
  ⟨TreeSearch45.sufficient_classical,
   UNSATCube43.sufficient,
   Naive45.necessary_le_45bits_one⟩
