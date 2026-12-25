import Minecraft.Slop
#check ∀ {m : ℕ} (u v z : BitVec m),
    gf2InnerProduct (u ^^^ v) z = (gf2InnerProduct u z ^^ gf2InnerProduct v z)
#check ∀ {n : ℕ} (z : BitVec n) (idx : Fin n),
    gf2InnerProduct (BitVec.twoPow n idx.val) z = z.getLsbD idx.val
#check ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 →
    (seed64 r).getLsbD k = decide (32 ≤ r.val)
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs),
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val)
#check @Finset.card_insert_le
#check @Finset.subset_iff
#check @Finset.mem_filter
#check @BitVec.ofNat_eq_ofNat
#check @Bool.not_xor
#check @Bool.true_xor
