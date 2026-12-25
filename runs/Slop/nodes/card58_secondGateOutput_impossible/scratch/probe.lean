import Minecraft.Slop

#check @Option.elim
#check @Sum.elim
#check @Cslib.Circuits.Program.trace_input
#check @Cslib.Circuits.Program.wireSupport_input
#check @Cslib.Circuits.Wire.gate.inj
#check @inputWires_castAdd
#check @inputWires_natAdd
#check @BitVec.getLsbD_ofFnLE
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_ofNat
#check @Nat.testBit_lt_two_pow
#check @Finset.eq_univ_of_card
#check @Finset.card_image_of_injective
#check @Finset.card_le_card
#check @Finset.card_univ_diff
#check @Finset.card_eq_one
#check @DecObsProps.not_zero_B0_16

#check (∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
    (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)),
    (T.card = D → ∀ j : Fin D, ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) ∧
    (T.card + 1 = D → ∃ j₀ : Fin D, ∀ j : Fin D, j ≠ j₀ →
        ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) : Prop)

#check (∀ (obs : u64 → u64)
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hPair : ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val))
    (hB0 : ∀ i : Fin 64, ∃ r : Fin 16,
      (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true)
    {D : ℕ} (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
    (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D)
    (V : u64 → Option (Fin 64 ⊕ Fin D) → Bool)
    (hVnone : ∀ w : u64, V w none =
      (if isXor₀ then ((obs w).getLsbD i₀.val ^^ U w j₀)
       else ((obs w).getLsbD i₀.val && U w j₀)))
    (hVobs : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val)
    (hVguess : ∀ (w : u64) (j : Fin D), V w (some (Sum.inr j)) = U w j)
    (isXor : Bool) (d d' : Option (Fin 64 ⊕ Fin D))
    (hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
      (∃ i, d' = some (Sum.inl i)))
    (hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
      (∃ j, d' = some (Sum.inr j)))
    (hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then (V w d ^^ V w d') else (V w d && V w d'))),
    False : Prop)
