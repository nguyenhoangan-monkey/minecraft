import Minecraft.Slop

#check @Fin.coe_castAdd
#check @Fin.castAdd
#check @Finset.card_empty
#check @Finset.empty_subset
#check @not_le
#check @Fin.card_filter_val_lt
#check @Finset.card_image_of_injective
#check @Finset.card_le_card
#check @Finset.mem_image
-- s2 generic statement with universe-polymorphic types
#check ∀ {α : Type u} {β : Type v} {γ : Type w} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (S : Finset α) (G : Finset β)
    (h : ∀ a ∈ S, ∃ b ∈ G, f a = g b), S.card ≤ G.card
-- wire_class_facts statement (verbatim) elaborates
#check ∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64),
    (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
        ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
        ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
    ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
        (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
    (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
        (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
        (S_mix c).card + R.card ≤ (G_mix c).card)
