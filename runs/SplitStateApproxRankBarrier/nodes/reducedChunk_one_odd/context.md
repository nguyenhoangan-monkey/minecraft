# Mathematical Context Briefing for Subgoal: `reducedChunk_one_odd`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `reducedChunk_one_odd`
- **Target Lean Declaration**:
```lean
theorem reducedChunk_one_odd (chunkX chunkZ : u64) (k : Nat)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat) (hk_le : k ≤ 43) :
    k < 64 ∧ ((chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1)
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decorationSeedBitMatrix_columnGram_bound
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (∑ l, ∑ l', (∑ h, (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1) *
        (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l' - 1)) ^ 2) ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits * ((2 : ℝ) ^ hBits + (2 : ℝ) ^ lBits)`
- **Parent Blueprint**: If `nodes/decorationSeedBitMatrix_columnGram_bound/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/reducedChunk_one_odd/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem u64_odd_of_shift_ctz (x : u64) (t : Nat)
    (ht : t = x.ctz.toNat) (ht_lt : t < 64) :
    (x >>> t).toNat % 2 = 1
```

Combined into the target by this sketch:

```lean
by
  have h43 : 43 < 64 := by omega
  have hk64 : k < 64 := Nat.lt_of_le_of_lt hk_le h43
  have hparity :
      (chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1 := by
    rcases Nat.le_total chunkX.ctz.toNat chunkZ.ctz.toNat with hx | hz
    · have hkX : k = chunkX.ctz.toNat := hk.trans (Nat.min_eq_left hx)
      exact Or.inl (u64_odd_of_shift_ctz chunkX k hkX hk64)
    · have hkZ : k = chunkZ.ctz.toNat := hk.trans (Nat.min_eq_right hz)
      exact Or.inr (u64_odd_of_shift_ctz chunkZ k hkZ hk64)
  exact And.intro hk64 hparity
```

| Child | Status | Findings |
|---|---|---|
| `u64_odd_of_shift_ctz` | formal_statement | `nodes/u64_odd_of_shift_ctz/findings.md` |

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=approved --node_id=reducedChunk_one_odd --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier --action=replan --node_id=reducedChunk_one_odd --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

