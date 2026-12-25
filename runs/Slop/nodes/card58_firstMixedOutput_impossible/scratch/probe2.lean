import Minecraft.Decoration.Definition
example : ∀ k : Fin 64, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) := by
    intro k hk
    obtain ⟨v, hv⟩ := k
    simp only at hk
    interval_cases v <;> decide +revert
example : ∀ k : Fin 64, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) := by
    intro k hk
    obtain ⟨v, hv⟩ := k
    simp only at hk
    interval_cases v <;> simp [Finset.mem_insert]
example : ∀ k : Fin 64, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) := by
    decide
