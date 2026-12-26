import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

#check @gf2Dot_zero
#check @gf2Dot_xor
#check @gf2Dot_unit
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_ofNat
#check @Nat.testBit_lt_two_pow

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

example : ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 → (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  intro r k hk5 hk64
  have hlow : ∀ n : ℕ, n < 32 → (BitVec.ofNat 64 n).getLsbD k = false := by
    intro n hn
    rw [BitVec.getLsbD_ofNat]
    have h2 : n < 2 ^ k := lt_of_lt_of_le hn
      (by calc (32:ℕ) = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5)
    simp [Nat.testBit_lt_two_pow h2]
  unfold seed64
  split_ifs with h
  · rw [hlow r.val h]; simp; omega
  · rw [BitVec.getLsbD_xor, hlow (r.val - 32) (by omega), BitVec.getLsbD_allOnes]
    simp [hk64]; omega

example (i : Fin 64) : (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 i.val).getLsbD t.val = true)).card ≤ 1 := by
  calc _ ≤ ({i} : Finset (Fin 64)).card := Finset.card_le_card (by
          intro t ht
          simp [BitVec.getLsbD_twoPow] at ht ⊢
          exact (Fin.ext ht).symm)
    _ = 1 := Finset.card_singleton i

example (p q : Fin 64) : (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 p.val ^^^ BitVec.twoPow 64 q.val).getLsbD t.val = true)).card ≤ 2 := by
  calc _ ≤ ({p, q} : Finset (Fin 64)).card := Finset.card_le_card (by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
            BitVec.getLsbD_twoPow] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          push_neg at hne
          have h1 : p.val ≠ t.val := fun h => hne.1 (Fin.ext h).symm
          have h2 : q.val ≠ t.val := fun h => hne.2 (Fin.ext h).symm
          simp [h1, h2] at ht)
    _ ≤ 2 := Finset.card_le_two

example (M₁ M₂ : u64) : (Finset.univ.filter (fun t : Fin 64 => (M₁ ^^^ M₂).getLsbD t.val = true)).card ≤ (Finset.univ.filter (fun t : Fin 64 => M₁.getLsbD t.val = true)).card + (Finset.univ.filter (fun t : Fin 64 => M₂.getLsbD t.val = true)).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor] at ht
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h1 : M₁.getLsbD t.val <;> cases h2 : M₂.getLsbD t.val <;> simp_all
