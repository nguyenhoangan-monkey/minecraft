# Mathematical Context Briefing for Subgoal: `decorationSeedBitMatrix_columnGram_bound`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `decorationSeedBitMatrix_columnGram_bound`
- **Target Lean Declaration**:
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

> [!IMPORTANT]
> **Why you were called: this decomposition was approved before, and the branch under it has been re-planning itself since without closing anything — 4.0 planning attempts on its worst child branch, where a healthy branch is 1.** Work already exists below it. Retiring it now orphans that work, so default to `--action=approved` unless the split is actually wrong. Slowness is not wrongness; a hard problem taking a long time is the system working.

## 3. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
The ten children match the blueprint, the glue applies each of them, and both analytic bounds are strictly easier than the rectangle estimate: one nonzero row-difference of a reduced circuit, with the world-seed xor, the shift, and the sum over differences removed. The algebraic children are bit or mod-4 identities, the crux stays in higherBit_rowEnergy, and the sign error in the xor homomorphism is a constant sign absorbed by signMatrix_rowColumn_invariant.
```

## 8. Plan of Record
- `nodes/decorationSeedBitMatrix_columnGram_bound/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem reducedChunk_one_odd (chunkX chunkZ : u64) (k : Nat)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat) (hk_le : k ≤ 43) :
    k < 64 ∧ ((chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1)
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
theorem linearForm_highBit_shift (chunkX chunkZ a b : u64) (k j : Nat)
    (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat)
    (hk : k ≤ 43) (hj : k + 4 < j) (hj64 : j < 64) :
    (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
      ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4)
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
      rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ
theorem rowGram_xor_decomposition {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1) :
    rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2 ∧
      (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) = rectangleForm S ∧
      rectangleForm S = rowDiffEnergy S 0 +
        ∑ Δ ∈ (Finset.univ : Finset (Fin (2 ^ p))).erase 0, rowDiffEnergy S Δ
theorem oddPair_bit1_eq_bit33 (w : u64) :
    (decorationOddPair w).1.getLsbD 1 = (secondNext64 w).getLsbD 33 ∧
      (decorationOddPair w).2.getLsbD 1 = (fourthNext64 w).getLsbD 33
theorem reducedSum_bit1_mod4 (cX' cZ' : u64)
    (hodd : cX'.toNat % 2 = 1 ∨ cZ'.toNat % 2 = 1) :
    ∃ σ : Bool, ∀ a b : u64, a.toNat % 2 = 1 → b.toNat % 2 = 1 →
      (cX' * a + cZ' * b).getLsbD 1 = (paritySelectBit cX' cZ' a b ^^ σ)
theorem bottomBit_rowEnergy (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (Δ : Fin (2 ^ hBits)) (hΔ : Δ ≠ 0) :
    rowDiffEnergy (scramblerSign k hBits lBits lowBits chunkX chunkZ) Δ ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits
theorem higherBit_rowEnergy (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k < j) (hj_hi : j < 64)
    (hodd : (chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1)
    (Δ : Fin (2 ^ hBits)) (hΔ : Δ ≠ 0) :
    rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits
```

Combined into the target by this sketch:

```lean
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
```

| Child | Status | Findings |
|---|---|---|
| `reducedChunk_one_odd` | formal_proved | `nodes/reducedChunk_one_odd/findings.md` |
| `signMatrix_rowColumn_invariant` | formal_proved | `nodes/signMatrix_rowColumn_invariant/findings.md` |
| `splitWorldSeed_bit_splits` | formal_proved | `nodes/splitWorldSeed_bit_splits/findings.md` |
| `linearForm_highBit_shift` | formal_proved | `nodes/linearForm_highBit_shift/findings.md` |
| `decoration_energy_eq_linearForm` | formal_proved | `nodes/decoration_energy_eq_linearForm/findings.md` |
| `rowGram_xor_decomposition` | formal_proved | `nodes/rowGram_xor_decomposition/findings.md` |
| `oddPair_bit1_eq_bit33` | formal_sketched | `nodes/oddPair_bit1_eq_bit33/findings.md` |
| `reducedSum_bit1_mod4` | formal_proved | `nodes/reducedSum_bit1_mod4/findings.md` |
| `bottomBit_rowEnergy` | formal_statement | `nodes/bottomBit_rowEnergy/findings.md` |
| `higherBit_rowEnergy` | formal_statement | `nodes/higherBit_rowEnergy/findings.md` |

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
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
      rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ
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
theorem decorationSign_eq_neg_world_mul_linear (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    decorationSign k hBits lBits j lowBits chunkX chunkZ h l =
      - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
        reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l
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

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=approved --node_id=decorationSeedBitMatrix_columnGram_bound --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=replan --node_id=decorationSeedBitMatrix_columnGram_bound --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

