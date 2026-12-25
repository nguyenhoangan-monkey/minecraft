    · have hs := s.isLt
      have ht : (s.val - 32).testBit j = false := Nat.testBit_lt_two_pow (by omega)
      simp [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, ht, hj64]
      omega
  -- The mask of a list of obs indices: `mask L = ⊕_{i ∈ L} e_i`, kept opaque.
  obtain ⟨mask, hmask_nil, hmask_cons⟩ : ∃ mask : List (Fin 64) → u64, mask [] = 0#64 ∧
      ∀ (i : Fin 64) (L : List (Fin 64)), mask (i :: L) = BitVec.twoPow 64 i.val ^^^ mask L :=
    ⟨fun L => L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64, rfl, fun _ _ => rfl⟩
  -- (M1) its inner product reproduces the affine fold.
  have hM1 : ∀ (L : List (Fin 64)) (b : Bool) (v : u64),
      (gf2InnerProduct (mask L) v ^^ b) = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := by
    intro L b v
    induction L with
    | nil => rw [hmask_nil, hdot0]; simp
    | cons i L ih => rw [hmask_cons, hdotxor, hdotunit, Bool.xor_assoc, ih, List.foldr_cons]
  -- (M2) its weight is at most the length of the list.
  have hM2 : ∀ L : List (Fin 64),
      (Finset.univ.filter (fun t : Fin 64 => (mask L).getLsbD t.val = true)).card ≤
        L.length := by
    intro L
    induction L with
    | nil =>
      rw [hmask_nil]
      simp
    | cons i L ih =>
      calc _ ≤ (insert i (Finset.univ.filter (fun t : Fin 64 =>
              (mask L).getLsbD t.val = true))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter, hmask_cons, BitVec.getLsbD_xor] at ht
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hti : i = t
            · exact Or.inl hti.symm
            · right
              refine ⟨Finset.mem_univ t, ?_⟩
              have hne : i.val ≠ t.val := fun h => hti (Fin.ext h)
              have h2 : (BitVec.twoPow 64 i.val).getLsbD t.val = false := by
                rw [BitVec.getLsbD_twoPow]
                simp [hne]
              rw [h2, Bool.false_xor] at ht
              exact ht.2
        _ ≤ _ := (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)
  -- (E1) an obs-affine form of length ≤ 3 equals the high bit `w_k` only for `k = 4`, `b = true`.
  have hE1 : ∀ (L : List (Fin 64)), L.length ≤ 3 → ∀ b : Bool,
      (∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) →
      k.val = 4 ∧ b = true := by
    intro L hL b h
    by_cases h5 : 5 ≤ k.val
    · exfalso
      have hw := hM2 L
      have hb1 : b.toNat ≤ 1 := by cases b <;> decide
      have hli := hobs.lin_indep (mask L) b true
        (by simp only [Bool.toNat_true]; omega)
        (by
          intro s
          rw [hM1 L b (obs (seed64 s)), h (seed64 s), hSd s k.val h5 k.isLt]
          simp)
      exact absurd hli.2.2 (by simp)
    · have hk4 : k.val = 4 := by omega
      refine ⟨hk4, ?_⟩
      let i4 : Fin 64 := ⟨4, by norm_num⟩
      have hw := hM2 (i4 :: L)
      simp only [List.length_cons] at hw
      have hb1 : (!b).toNat ≤ 1 := by cases b <;> decide
      have hli := hobs.lin_indep (mask (i4 :: L)) (!b) false
        (by simp only [Bool.toNat_false]; omega)
        (by
          intro s
          have e1 := hM1 L b (obs (seed64 s))
          rw [h (seed64 s), hk4] at e1
          rw [hmask_cons, hdotxor, hdotunit (obs (seed64 s)) i4]
          have h4 : (obs (seed64 s)).getLsbD i4.val = !((seed64 s).getLsbD 4) :=
            hobs.low_eq4 (seed64 s)
          rw [h4]
          revert e1
          generalize gf2InnerProduct (mask L) (obs (seed64 s)) = X
          generalize (seed64 s).getLsbD 4 = W
          cases X <;> cases b <;> cases W <;> simp)
      have hb := hli.2.1
      cases b <;> simp_all
