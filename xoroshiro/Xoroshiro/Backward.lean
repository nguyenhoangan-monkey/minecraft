/--
  first as a sanity check, we want to see that Xoroshiro should be
  reversable
-/

noncomputable def rightInv {α : Sort u} {β : Sort v} (f : α → β) (default : α) (y : β) : α :=
  open Classical in
  if h : ∃ x, f x = y then
    Classical.choose h
  else
    default

theorem rightInv_spec {α : Sort u} {β : Sort v} (f : α → β) (default : α) (x : α) :
    f (rightInv f default (f x)) = f x := by
  have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
  dsimp only [rightInv]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex
