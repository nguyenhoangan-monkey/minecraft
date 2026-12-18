# Mathematical Context Briefing for Subgoal: `decorationSign_eq_neg_world_mul_linear`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decorationSeedBitMatrix_columnGram_bound
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (∑ l, ∑ l', (∑ h, (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1) *
        (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l' - 1)) ^ 2) ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits * ((2 : ℝ) ^ hBits + (2 : ℝ) ^ lBits)
```

## 2. Active Target Goal
- **Node ID**: `decorationSign_eq_neg_world_mul_linear`
- **Target Lean Declaration**:
```lean
theorem decorationSign_eq_neg_world_mul_linear (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    decorationSign k hBits lBits j lowBits chunkX chunkZ h l =
      - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
        reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decoration_energy_eq_linearForm (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64)
    (hworld : ∀ (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)),
      (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
        if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
        else h.val.testBit (j - 5 - k - lBits))
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (Δ : Fin (2 ^ hBits)) :
    rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ) Δ =
      rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ`
- **Parent Blueprint**: If `nodes/decoration_energy_eq_linearForm/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decorationSeedBitMatrix_columnGram_bound
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (∑ l, ∑ l', (∑ h, (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1) *
        (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l' - 1)) ^ 2) ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits * ((2 : ℝ) ^ hBits + (2 : ℝ) ^ lBits) :=
by
  
  have hk43 : k ≤ 43 := by
    have h16 : 16 ≤ hBits + lBits := Nat.add_le_add hh hl
    omega
  have hx : k ≤ chunkX.ctz.toNat := by
    rw [hk]
    exact min_le_left _ _
  have hz : k ≤ chunkZ.ctz.toNat := by
    rw [hk]
    exact min_le_right _ _
  have hlt : k + 4 < j := by omega
  rcases reducedChunk_one_odd chunkX chunkZ k hk hk43 with ⟨_, hchunk⟩
  have hSsq : ∀ h l, decorationSign k hBits lBits j lowBits chunkX chunkZ h l ^ 2 = 1 := by
    intro h l
    rcases decorationSeedBitMatrix_eq_zero_or_one k hBits lBits j lowBits chunkX chunkZ h l
      with h0 | h1
    · simp only [decorationSign, h0]; norm_num
    · simp only [decorationSign, h1]; norm_num
  have hworld : ∀ (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)),
      (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
        if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
        else h.val.testBit (j - 5 - k - lBits) :=
    fun h l => splitWorldSeed_bit_splits k hBits lBits j lowBits hsplit hh hl hj_lo hj_hi h l
  have hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4) :=
    fun a b => linearForm_highBit_shift chunkX chunkZ a b k j hx hz hk43 hlt hj_hi
  rcases rowGram_xor_decomposition
      (decorationSign k hBits lBits j lowBits chunkX chunkZ) hSsq with ⟨hE0, hTsum, _⟩
  
  have u64_or_one_mod_two (x : u64) : (x ||| (1 : u64)).toNat % 2 = 1 := by
    have hone : (1 : u64).getLsbD 0 = true := by
      rw [← BitVec.testBit_toNat]
      decide
    have hbit : (x ||| (1 : u64)).getLsbD 0 = true := by
      rw [BitVec.getLsbD_or, hone]
      simp only [Bool.or_true]
    have htest : (x ||| (1 : u64)).toNat.testBit 0 = true := by
      rw [BitVec.testBit_toNat, hbit]
    rw [Nat.testBit_zero] at htest
    exact decide_eq_true_eq.mp htest
  
  have hbitSq (b : Bool) : bitSign b ^ 2 = 1 := by
    cases b <;> simp only [bitSign] <;> norm_num
  have hxor (b1 b2 : Bool) : bitSign (b1 ^^ b2) = -(bitSign b1 * bitSign b2) := by
    cases b1 <;> cases b2 <;> simp only [bitSign, Bool.xor] <;> norm_num
  obtain ⟨σb, hσ⟩ := reducedSum_bit1_mod4 (chunkX >>> k) (chunkZ >>> k) hchunk
  have hDiff : ∀ Δ : Fin (2 ^ hBits), Δ ≠ 0 →
      rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ) Δ ≤
        7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits := by
    intro Δ hΔ
    rw [decoration_energy_eq_linearForm k lowBits chunkX chunkZ hk hBits lBits hsplit hh hl j
      hj_lo hj_hi hworld hshift Δ]
    by_cases hj : j = 5 + k
    · 
      have hbitEq : ∀ (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)),
          reducedLinearBit k hBits lBits j lowBits chunkX chunkZ h l =
            (scramblerSelectBit (chunkX >>> k) (chunkZ >>> k)
              (splitWorldSeed k hBits lBits lowBits h l) ^^ σb) := by
        intro h l
        have hr1 : j - k - 4 = 1 := by omega
        simp only [reducedLinearBit, hr1]
        set w := splitWorldSeed k hBits lBits lowBits h l
        have ha : (decorationOddPair w).1.toNat % 2 = 1 := by
          simpa only [decorationOddPair] using u64_or_one_mod_two _
        have hb : (decorationOddPair w).2.toNat % 2 = 1 := by
          simpa only [decorationOddPair] using u64_or_one_mod_two _
        have hpair :
            paritySelectBit (chunkX >>> k) (chunkZ >>> k) (decorationOddPair w).1
                (decorationOddPair w).2 =
              scramblerSelectBit (chunkX >>> k) (chunkZ >>> k) w := by
          have h8 := oddPair_bit1_eq_bit33 w
          simp only [paritySelectBit, scramblerSelectBit]
          split_ifs <;> simp only [h8.1, h8.2]
        rw [hσ (decorationOddPair w).1 (decorationOddPair w).2 ha hb, hpair]
      let Sφ := scramblerSign k hBits lBits lowBits chunkX chunkZ
      let c : ℝ := - bitSign σb
      let σf : Fin (2 ^ hBits) → ℝ := fun _ => c
      let τf : Fin (2 ^ lBits) → ℝ := fun _ => 1
      have hpoint : ∀ h l, reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l =
          σf h * τf l * Sφ h l := by
        intro h l
        simp only [reducedLinearSign, scramblerSign, Sφ, σf, τf, hbitEq h l]
        rw [hxor _ σb]
        simp only [c]
        ring
      have hbase : ∀ h l, Sφ h l ^ 2 = 1 := by
        intro h l
        simpa only [Sφ, scramblerSign] using hbitSq _
      have hc2 : c ^ 2 = 1 := by
        calc c ^ 2 = bitSign σb ^ 2 := by simp only [c]; ring
          _ = 1 := hbitSq σb
      have hσsq : ∀ h, σf h ^ 2 = 1 := fun _ => hc2
      have hτsq : ∀ l, τf l ^ 2 = 1 := fun _ => by norm_num
      have hinv := (signMatrix_rowColumn_invariant Sφ hbase σf τf hσsq hτsq).1 Δ
      have hfun : reducedLinearSign k hBits lBits j lowBits chunkX chunkZ =
          fun h l => σf h * τf l * Sφ h l := by
        funext h l
        exact hpoint h l
      rw [hfun, hinv]
      exact bottomBit_rowEnergy k lowBits chunkX chunkZ hk hBits lBits hsplit hh hl Δ hΔ
    · have hj' : 5 + k < j := by omega
      exact higherBit_rowEnergy k lowBits chunkX chunkZ hk hBits lBits hsplit hh hl j hj' hj_hi
        hchunk Δ hΔ
  
  have hsumle : ∑ Δ, rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ) Δ ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits *
        ((2 : ℝ) ^ hBits + (2 : ℝ) ^ lBits) := by
    let E := rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ)
    have h0 : E 0 = ↑(2 ^ hBits) * ↑(2 ^ lBits) ^ 2 := hE0
    have hΔ : ∀ Δ : Fin (2 ^ hBits), Δ ≠ 0 → E Δ ≤ 7 * ↑(2 ^ hBits) * ↑(2 ^ lBits) := by
      intro Δ hΔne
      simpa [E, Nat.cast_pow] using hDiff Δ hΔne
    have hpow : 1 ≤ 2 ^ hBits := Nat.one_le_pow hBits 2 (by decide)
    have hmem : (0 : Fin (2 ^ hBits)) ∈ (Finset.univ : Finset (Fin (2 ^ hBits))) :=
      Finset.mem_univ _
    have hcard : ((Finset.univ : Finset (Fin (2 ^ hBits))).erase 0).card = 2 ^ hBits - 1 := by
      rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin]
    let mR : ℝ := ↑(2 ^ hBits)
    let nR : ℝ := ↑(2 ^ lBits)
    let s : Finset (Fin (2 ^ hBits)) := (Finset.univ : Finset (Fin (2 ^ hBits))).erase 0
    have hΔ' : ∀ Δ ∈ s, E Δ ≤ 7 * mR * nR := by
      intro Δ hmems
      have hne : Δ ≠ 0 := (Finset.mem_erase.mp hmems).1
      simpa [mR, nR] using hΔ Δ hne
    have htail : ∑ Δ ∈ s, E Δ ≤ ((2 ^ hBits - 1 : ℕ) : ℝ) * (7 * mR * nR) := by
      have hle := Finset.sum_le_sum hΔ'
      have hconst : ∑ Δ ∈ s, (7 * mR * nR) =
          ((2 ^ hBits - 1 : ℕ) : ℝ) * (7 * mR * nR) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      exact hle.trans (le_of_eq hconst)
    have hsplitE := Finset.sum_erase_add (Finset.univ : Finset (Fin (2 ^ hBits))) E hmem
    have hsum : ∑ Δ, E Δ = (∑ Δ ∈ s, E Δ) + E 0 := hsplitE.symm
    have hcoe : ((2 ^ hBits - 1 : ℕ) : ℝ) * (7 * mR * nR) = (mR - 1) * (7 * mR * nR) := by
      have hsub : ((2 ^ hBits - 1 : ℕ) : ℝ) = mR - 1 := by
        simp [mR]
      rw [hsub]
    have hbound : ∑ Δ, E Δ ≤ 7 * mR * nR * (mR + nR) := by
      calc ∑ Δ, E Δ = (∑ Δ ∈ s, E Δ) + E 0 := hsum
        _ ≤ ((2 ^ hBits - 1 : ℕ) : ℝ) * (7 * mR * nR) + E 0 := add_le_add_left htail (E 0)
        _ = (mR - 1) * (7 * mR * nR) + mR * nR ^ 2 := by rw [hcoe, h0]
        _ ≤ 7 * mR * nR * (mR + nR) := by
            have hgap : 7 * mR * nR * (mR + nR) -
                ((mR - 1) * (7 * mR * nR) + mR * nR ^ 2) = mR * nR * (6 * nR + 7) := by ring
            have hnn : 0 ≤ mR * nR * (6 * nR + 7) := by positivity
            linarith
    simpa [mR, nR, Nat.cast_pow] using hbound
  have hform :
      rectangleForm (decorationSign k hBits lBits j lowBits chunkX chunkZ) =
        ∑ l, ∑ l', (∑ h,
          (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1) *
            (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l' - 1)) ^ 2 := by
    rfl
  rw [← hform, ← hTsum]
  exact hsumle

theorem decoration_energy_eq_linearForm (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64)
    (hworld : ∀ (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)),
      (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
        if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
        else h.val.testBit (j - 5 - k - lBits))
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (Δ : Fin (2 ^ hBits)) :
    rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ) Δ =
      rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ :=
by
  have _ := hk
  have _ := hsplit
  have _ := hh
  have _ := hl
  have _ := hj_lo
  have _ := hj_hi
  
  have hbitSq (b : Bool) : bitSign b ^ 2 = 1 := by
    cases b <;> simp only [bitSign] <;> norm_num
  have hnegSq (b : Bool) : (-bitSign b) ^ 2 = 1 := by
    rw [neg_sq]
    exact hbitSq b
  have hSlin :
      ∀ h l, reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l ^ 2 = 1 := by
    intro h l
    simpa only [reducedLinearSign] using hbitSq _
  
  
  
  
  have signMatrix_rowColumn_invariant {p q : Nat}
      (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
      (hS : ∀ h l, S h l ^ 2 = 1)
      (σ : Fin (2 ^ p) → ℝ) (τ : Fin (2 ^ q) → ℝ)
      (hσ : ∀ h, σ h ^ 2 = 1) (hτ : ∀ l, τ l ^ 2 = 1) :
      (∀ Δ, rowDiffEnergy (fun h l => σ h * τ l * S h l) Δ = rowDiffEnergy S Δ) ∧
        rectangleForm (fun h l => σ h * τ l * S h l) = rectangleForm S := by
    have _ := hS
    have row_inner_scale (h₁ h₂ : Fin (2 ^ p)) :
        (∑ l : Fin (2 ^ q), (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)) =
          (σ h₁ * σ h₂) * ∑ l : Fin (2 ^ q), S h₁ l * S h₂ l := by
      have hpoint : ∀ l : Fin (2 ^ q),
          (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l) =
            (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by
        intro l
        have hτl : τ l * τ l = 1 := by
          rw [← pow_two]
          exact hτ l
        calc
          (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)
              = (σ h₁ * σ h₂) * ((τ l * τ l) * (S h₁ l * S h₂ l)) := by ring
          _ = (σ h₁ * σ h₂) * (1 * (S h₁ l * S h₂ l)) := by rw [hτl]
          _ = (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by rw [one_mul]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => hpoint l) ?_
      rw [← Finset.mul_sum]
    have column_inner_scale (l₁ l₂ : Fin (2 ^ q)) :
        (∑ h : Fin (2 ^ p), (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)) =
          (τ l₁ * τ l₂) * ∑ h : Fin (2 ^ p), S h l₁ * S h l₂ := by
      have hpoint : ∀ h : Fin (2 ^ p),
          (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂) =
            (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by
        intro h
        have hσh : σ h * σ h = 1 := by
          rw [← pow_two]
          exact hσ h
        calc
          (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)
              = (σ h * σ h) * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by ring
          _ = 1 * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by rw [hσh]
          _ = (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by rw [one_mul]
      refine Eq.trans (Finset.sum_congr rfl fun h _ => hpoint h) ?_
      rw [← Finset.mul_sum]
    refine And.intro ?_ ?_
    · intro Δ
      unfold rowDiffEnergy
      apply Finset.sum_congr rfl
      intro h _
      rw [row_inner_scale h (finXor h Δ)]
      calc
        ((σ h * σ (finXor h Δ)) *
            ∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2
            = (σ h * σ (finXor h Δ)) ^ 2 *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [mul_pow]
        _ = (σ h ^ 2 * σ (finXor h Δ) ^ 2) *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [mul_pow]
        _ = (1 * 1) *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [hσ h, hσ (finXor h Δ)]
        _ = 1 * (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [one_mul]
        _ = (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [one_mul]
    · unfold rectangleForm
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro l' _
      rw [column_inner_scale l l']
      calc
        ((τ l * τ l') * ∑ h : Fin (2 ^ p), S h l * S h l') ^ 2
            = (τ l * τ l') ^ 2 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [mul_pow]
        _ = (τ l ^ 2 * τ l' ^ 2) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [mul_pow]
        _ = (1 * 1) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [hτ l, hτ l']
        _ = 1 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [one_mul]
        _ = (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [one_mul]
  
  suffices
      ∃ (σ : Fin (2 ^ hBits) → ℝ) (τ : Fin (2 ^ lBits) → ℝ),
        (∀ h, σ h ^ 2 = 1) ∧
        (∀ l, τ l ^ 2 = 1) ∧
          decorationSign k hBits lBits j lowBits chunkX chunkZ =
            fun h l =>
              σ h * τ l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l by
    obtain ⟨σ, τ, hσ, hτ, hfun⟩ := this
    have hinv :=
      (signMatrix_rowColumn_invariant
        (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ)
        hSlin σ τ hσ hτ).1 Δ
    rw [hfun]
    exact hinv
  by_cases hj : j < 5 + k + lBits
  · 
    refine ⟨fun _ => 1, fun l => - bitSign (l.val.testBit (j - 5 - k)), ?_, ?_, ?_⟩
    · intro _
      show (1 : ℝ) ^ 2 = 1
      norm_num
    · intro l
      exact hnegSq (l.val.testBit (j - 5 - k))
    · funext h l
      have hpoint :=
        decorationSign_eq_neg_world_mul_linear k hBits lBits j lowBits chunkX chunkZ
          hshift h l
      have hw : (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
          l.val.testBit (j - 5 - k) := by
        simpa [hj] using hworld h l
      have hfactor :
          - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) =
            (fun _ => (1 : ℝ)) h *
              (fun l => - bitSign (l.val.testBit (j - 5 - k))) l := by
        rw [hw]
        show - bitSign (l.val.testBit (j - 5 - k)) =
          1 * (- bitSign (l.val.testBit (j - 5 - k)))
        rw [one_mul]
      calc
        decorationSign k hBits lBits j lowBits chunkX chunkZ h l
            = - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              exact hpoint
          _ = ((fun _ => (1 : ℝ)) h *
                (fun l => - bitSign (l.val.testBit (j - 5 - k))) l) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rw [hfactor]
          _ = (fun _ => (1 : ℝ)) h *
                (fun l => - bitSign (l.val.testBit (j - 5 - k))) l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rfl
  · 
    refine ⟨fun h => - bitSign (h.val.testBit (j - 5 - k - lBits)), fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      exact hnegSq (h.val.testBit (j - 5 - k - lBits))
    · intro _
      show (1 : ℝ) ^ 2 = 1
      norm_num
    · funext h l
      have hpoint :=
        decorationSign_eq_neg_world_mul_linear k hBits lBits j lowBits chunkX chunkZ
          hshift h l
      have hw : (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
          h.val.testBit (j - 5 - k - lBits) := by
        simpa [hj] using hworld h l
      have hfactor :
          - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) =
            (fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
              (fun _ => (1 : ℝ)) l := by
        rw [hw]
        show - bitSign (h.val.testBit (j - 5 - k - lBits)) =
          - bitSign (h.val.testBit (j - 5 - k - lBits)) * 1
        rw [mul_one]
      calc
        decorationSign k hBits lBits j lowBits chunkX chunkZ h l
            = - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              exact hpoint
          _ = ((fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
                (fun _ => (1 : ℝ)) l) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rw [hfactor]
          _ = (fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
                (fun _ => (1 : ℝ)) l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rfl
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/decorationSign_eq_neg_world_mul_linear/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/decorationSign_eq_neg_world_mul_linear/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
> [!CAUTION]
> **STRICT LOCAL SCRATCH RULE**: NEVER write files to global `/tmp/` or `/var/tmp/`. All intermediate and trial scripts MUST stay in your assigned `scratch/` folder.

- You may inspect peer directories for status awareness (read-only):
  - Peer blueprint: `nodes/<peer_id>/scratch/blueprint.md`
  - Peer findings: `nodes/<peer_id>/findings.md`
  - Peer failure report: `nodes/<peer_id>/failure_report.md` (only exists where the verifier rejected a submission)
  - Peer compiler logs: `nodes/<peer_id>/logs/`

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
The cell identity is one calculation: bit j of the decoration seed is the xor of the linear-form bit and the world bit, and bitSign turns that xor into a product whose minus sits on the world factor. decorationOddPair matches the pair inside decorationSeed because ||| 1 does not touch the generator state; hshift then replaces the linear bit. The four boolean cases are written out, so there is no child lemma, and signMatrix_rowColumn_invariant is not used.
```

## 7. Established Findings
- **Your own**: `nodes/decorationSign_eq_neg_world_mul_linear/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/decorationSign_eq_neg_world_mul_linear/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem linearForm_highBit_shift (chunkX chunkZ a b : u64) (k j : Nat)
    (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat)
    (hk : k ≤ 43) (hj : k + 4 < j) (hj64 : j < 64) :
    (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
      ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4)
theorem reducedChunk_one_odd (chunkX chunkZ : u64) (k : Nat)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat) (hk_le : k ≤ 43) :
    k < 64 ∧ ((chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1)
theorem reducedSum_bit1_mod4 (cX' cZ' : u64)
    (hodd : cX'.toNat % 2 = 1 ∨ cZ'.toNat % 2 = 1) :
    ∃ σ : Bool, ∀ a b : u64, a.toNat % 2 = 1 → b.toNat % 2 = 1 →
      (cX' * a + cZ' * b).getLsbD 1 = (paritySelectBit cX' cZ' a b ^^ σ)
theorem rowGram_xor_decomposition {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1) :
    rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2 ∧
      (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) = rectangleForm S ∧
      rectangleForm S = rowDiffEnergy S 0 +
        ∑ Δ ∈ (Finset.univ : Finset (Fin (2 ^ p))).erase 0, rowDiffEnergy S Δ
theorem signMatrix_rowColumn_invariant {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1)
    (σ : Fin (2 ^ p) → ℝ) (τ : Fin (2 ^ q) → ℝ)
    (hσ : ∀ h, σ h ^ 2 = 1) (hτ : ∀ l, τ l ^ 2 = 1) :
    (∀ Δ, rowDiffEnergy (fun h l => σ h * τ l * S h l) Δ = rowDiffEnergy S Δ) ∧
      rectangleForm (fun h l => σ h * τ l * S h l) = rectangleForm S
theorem splitWorldSeed_bit_splits (k hBits lBits j : Nat) (lowBits : u64)
    (hsplit : hBits + lBits = 59 - k) (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (hj_lo : 5 + k ≤ j) (hj_hi : j < 64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
      if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
      else h.val.testBit (j - 5 - k - lBits)
theorem rectangleForm_eq_rowInner {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ) :
    rectangleForm S =
      ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
        (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2
theorem rowDiffEnergy_sum_eq_rowInner {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ) :
    (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) =
      ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
        (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2
theorem rowDiffEnergy_zero {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1) :
    rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2
theorem shiftLeft_mul {w : Nat} (x y : BitVec w) (n : Nat) :
    (x <<< n) * y = (x * y) <<< n
theorem u64_lowMask_getLsbD_ge (n i : Nat) (x : BitVec 64) (hn : n < 64) (hi : n ≤ i) :
    (x &&& ((1#64 <<< n) - 1#64)).getLsbD i = false
theorem u64_odd_of_shift_ctz (x : u64) (t : Nat)
    (ht : t = x.ctz.toNat) (ht_lt : t < 64) :
    (x >>> t).toNat % 2 = 1
theorem u64_shiftedField_getLsbD (shift width j v : Nat) (hv : v < 2 ^ width) (hj : j < 64) :
    (BitVec.ofNat 64 v <<< shift).getLsbD j =
      (decide (shift ≤ j) && decide (j < shift + width) && v.testBit (j - shift))
theorem ushiftRight_shiftLeft_of_le_ctz {w : Nat} (x : BitVec w) (k : Nat)
    (hk : k ≤ x.ctz.toNat) : (x >>> k) <<< k = x
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=submit --node_id=decorationSign_eq_neg_world_mul_linear --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier/nodes/decorationSign_eq_neg_world_mul_linear/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=replan --node_id=decorationSign_eq_neg_world_mul_linear --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

