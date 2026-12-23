# Mathematical Context Briefing for Subgoal: `johnSeedTheorem_of_low5_forward_coset`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ))
```

## 2. Active Target Goal
- **Node ID**: `johnSeedTheorem_of_low5_forward_coset`
- **Target Lean Declaration**:
```lean
theorem johnSeedTheorem_of_low5_forward_coset (f : u64 → u64) (flip4 : Bool)
    (hf_low : ∀ w : u64, ∀ j : Nat, j < 5 →
      ((f w).getLsbD j ^^ (decide (j = 4) && flip4)) = w.getLsbD j)
    (hc : ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = f w)
    (hu : ∃ u1 u2 : BitVec 57,
      ∀ a o : u64,
        ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2) :
    JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ))
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ))`
- **Parent Blueprint**: If `nodes/decoration_seed_whitebox_proof/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ)) :=
by
  intro chunkX chunkZ
  
  
  
  have h_xor_mask_mod :
      ∀ (w : u64) (k : Nat), k + 5 ≤ 64 →
        2 ^ k ∣ chunkX.toNat → 2 ^ k ∣ chunkZ.toNat →
        (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat %
          2 ^ (k + 5) = w.toNat % 2 ^ (k + 5) := by
    intro w k hk hx hz
    have hodd_or_one : ∀ x : u64, Odd (x ||| 1).toNat := fun x => by
      simp [Nat.odd_iff, BitVec.toNat_or]
    have hstrip : ∀ (x a : u64) {n : Nat},
        n + 1 ≤ 64 → 2 ^ n ∣ x.toNat → Odd a.toNat →
        (x * a).setWidth (n + 1) = x.setWidth (n + 1) := by
      intro x a n hn hx' ha'
      rcases hx' with ⟨q, hq⟩
      rcases ha' with ⟨m, hm⟩
      have hsplit : 2 ^ n * q * (2 * m + 1) = 2 ^ n * q + 2 ^ (n + 1) * (q * m) := by
        rw [Nat.pow_succ]; ring
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul]
      calc (x.toNat * a.toNat % 2 ^ 64) % 2 ^ (n + 1)
          = (x.toNat * a.toNat) % 2 ^ (n + 1) :=
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)
        _ = (2 ^ n * q * (2 * m + 1)) % 2 ^ (n + 1) := by rw [hq, hm]
        _ = (2 ^ n * q + 2 ^ (n + 1) * (q * m)) % 2 ^ (n + 1) := by rw [hsplit]
        _ = (2 ^ n * q) % 2 ^ (n + 1) := Nat.add_mul_mod_self_left _ _ _
        _ = x.toNat % 2 ^ (n + 1) := by rw [← hq]
    have hdvd16 : ∀ {x : u64}, 2 ^ k ∣ x.toNat → 2 ^ (k + 4) ∣ ((16 : u64) * x).toNat := by
      intro x hx'
      rw [BitVec.toNat_mul]
      rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : k + 4 ≤ 64))]
      rw [Nat.add_comm, Nat.pow_add]
      exact Nat.mul_dvd_mul (by decide) hx'
    let s0 := xSetSeed w
    let x1 := (nextLongJ s0).1
    let s1 := (nextLongJ s0).2
    let x2 := (nextLongJ s1).1
    let a : u64 := x1 ||| 1
    let b : u64 := x2 ||| 1
    have hD : decorationSeed w chunkX chunkZ = ((16 : u64) * chunkX * a + (16 : u64) * chunkZ * b) ^^^ w := rfl
    have htrunc :
        ((16 : u64) * chunkX * a + (16 : u64) * chunkZ * b).setWidth (k + 5) =
          ((16 : u64) * chunkX + (16 : u64) * chunkZ).setWidth (k + 5) := by
      rw [BitVec.setWidth_add _ _ hk, BitVec.setWidth_add _ _ hk,
        hstrip _ a hk (hdvd16 hx) (hodd_or_one x1),
        hstrip _ b hk (hdvd16 hz) (hodd_or_one x2)]
    have hsw :
        (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).setWidth (k + 5) =
          w.setWidth (k + 5) := by
      rw [BitVec.setWidth_xor, hD, BitVec.setWidth_xor, htrunc,
        BitVec.xor_comm (((16 : u64) * chunkX + (16 : u64) * chunkZ).setWidth (k + 5)),
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simpa only [BitVec.toNat_setWidth] using congrArg BitVec.toNat hsw

  by_cases heven : chunkX.getLsbD 0 = false ∧ chunkZ.getLsbD 0 = false
  · 
    have hx2 : 2 ^ 1 ∣ chunkX.toNat := by
      have h0 := heven.1
      rw [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_false_iff_not] at h0
      omega
    have hz2 : 2 ^ 1 ∣ chunkZ.toNat := by
      have h0 := heven.2
      rw [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_false_iff_not] at h0
      omega
    let cand6 : u64 → Nat → u64 := fun o g =>
      ((o ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)) &&& 63#64) ||| (BitVec.ofNat 64 g <<< 6)
    have hcand6_world : ∀ w : u64, cand6 (decorationSeed w chunkX chunkZ) (w.toNat / 64) = w := by
      intro w
      have hl : (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat % 64 =
          w.toNat % 64 := h_xor_mask_mod w 1 (by omega) hx2 hz2
      have hw := w.isLt
      dsimp only [cand6]
      generalize decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ) = X at hl ⊢
      apply BitVec.eq_of_toNat_eq
      have hlo : X.toNat &&& 63 = X.toNat % 2 ^ 6 := Nat.and_two_pow_sub_one_eq_mod _ 6
      have hhi : (w.toNat / 64 % 2 ^ 64) <<< 6 % 2 ^ 64 = 2 ^ 6 * (w.toNat / 64) := by
        rw [Nat.shiftLeft_eq]
        omega
      simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        hlo, hhi]
      rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
      omega
    have hmask6 : ∀ j : Nat, j < 6 →
        ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
          (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)) := by
      intro j hj
      obtain ⟨x, hx'⟩ := hx2
      obtain ⟨z, hz'⟩ := hz2
      simp only [Nat.pow_one] at hx' hz'
      have hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 64 = 32 * ((x + z) % 2) := by
        simp only [BitVec.toNat_add, BitVec.toNat_mul, hx', hz']
        norm_num
        omega
      have hbit : ∀ (v : u64) (k : Nat), k < 6 → v.getLsbD k = (v.toNat % 64).testBit k := by
        intro v k hk
        have h1 : (v.toNat % 2 ^ 6).testBit k = v.getLsbD k := by
          rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
          simp [hk]
        simpa only [show (2 ^ 6 : Nat) = 64 by norm_num] using h1.symm
      have hcx : chunkX.getLsbD 1 = decide (x % 2 = 1) := by
        rw [← BitVec.testBit_toNat, hx', Nat.testBit_eq_decide_div_mod_eq,
          show (2 * x) / 2 ^ 1 = x by omega]
      have hcz : chunkZ.getLsbD 1 = decide (z % 2 = 1) := by
        rw [← BitVec.testBit_toNat, hz', Nat.testBit_eq_decide_div_mod_eq,
          show (2 * z) / 2 ^ 1 = z by omega]
      have hc : (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) = decide ((x + z) % 2 = 1) := by
        rw [hcx, hcz]
        rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one z with h2 | h2 <;>
        simp [h1, h2, Nat.add_mod]
      rw [hbit _ j hj, hm, hc]
      rcases Nat.mod_two_eq_zero_or_one (x + z) with h | h <;>
      · rw [h]
        interval_cases j <;> decide
    have hcand6_bit : ∀ (o : u64) (g j : Nat), j < 64 →
        (cand6 o g).getLsbD j =
          if j < 6 then (o.getLsbD j ^^ (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)))
          else g.testBit (j - 6) := by
      intro o g j hj
      dsimp only [cand6]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      by_cases h : j < 6
      · have h63 : Nat.testBit 63 j = true := by interval_cases j <;> rfl
        rw [hmask6 j h]
        simp [h63, h, hj]
      · have h63 : Nat.testBit 63 j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h63, h, hj, show j - 6 < 64 by omega]
    have hdw58 : digitWidth [2 ^ 58] = 58 := by
      simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
    let sel6 : Fin 64 → Fin (64 + digitWidth [2 ^ 58]) := fun j =>
      if j.val < 6 then Fin.castAdd _ ⟨j.val, by omega⟩
      else Fin.natAdd 64 ⟨j.val - 6, by rw [hdw58]; omega⟩
    let wiring6 : LUTCircuit (64 + digitWidth [2 ^ 58]) 64 :=
      Cslib.Circuits.Circuit.wiring _ sel6
    have hwiring6_eval : ∀ (o : u64) (g : Fin [2 ^ 58].prod) (j : Nat) (hj : j < 64),
        wiring6.eval affineLUTInterp (inputWires [2 ^ 58] o g) ⟨j, hj⟩ =
          if j < 6 then o.getLsbD j else g.val.testBit (j - 6) := by
      intro o g j hj
      dsimp only [wiring6]
      rw [Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      by_cases h : j < 6
      · simp only [sel6, h, ↓reduceIte]
        exact Fin.append_left _ _ _
      · simp only [sel6, h, ↓reduceIte]
        rw [inputWires_natAdd, digitBits_singleton]
    have hfast : ConcreteUFast u64 65536 (2 ^ 58) 64 (fun o (g : Fin (2 ^ 58)) => cand6 o g.val) := by
      have hidx : ∀ j (hj : j < 64), ((⟨j, hj⟩ : Fin 64) = 5) ↔ j = 5 := by
        intro j hj; simp [Fin.ext_iff]
      by_cases hc : (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) = true
      · refine ⟨[2 ^ 58], by simp, ⟨(notInto (5 : Fin 64)).comp wiring6⟩, ?_, fun o g => ?_⟩
        · show ((notInto (5 : Fin 64)).comp wiring6).program.cost affineLUTCost ≤ 65536
          rw [Cslib.Circuits.Circuit.cost_comp]
          dsimp only [wiring6]
          rw [Cslib.Circuits.Circuit.cost_wiring]
          decide
        · apply BitVec.eq_of_getLsbD_eq
          intro j hj
          simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
          rw [hcand6_bit _ _ j hj, Fin.val_cast, hc,
            Cslib.Circuits.Circuit.eval_comp, eval_notInto, Function.update_apply]
          simp only [hidx j hj]
          by_cases hj5 : j = 5
          · subst hj5
            have h5 : (5 : Fin 64) = ⟨5, by norm_num⟩ := rfl
            rw [h5, hwiring6_eval]
            simp
          · simp only [hj5, ↓reduceIte, hwiring6_eval]
            by_cases h : j < 6 <;> simp [h]
      · refine ⟨[2 ^ 58], by simp, ⟨wiring6⟩, ?_, fun o g => ?_⟩
        · show wiring6.program.cost affineLUTCost ≤ 65536
          dsimp only [wiring6]
          rw [Cslib.Circuits.Circuit.cost_wiring]
          omega
        · apply BitVec.eq_of_getLsbD_eq
          intro j hj
          simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
          simp only [Bool.not_eq_true] at hc
          rw [hcand6_bit _ _ j hj, Fin.val_cast, hc, hwiring6_eval]
          simp
    refine ⟨fun N decode => ConcreteUFast u64 65536 N 64 decode, rfl,
      2 ^ 58, by norm_num, by rw [Nat.cast_pow, Nat.cast_ofNat], ?_⟩
    exact ⟨{
      reconstruct := fun o g => cand6 o g.val
      witness := fun w => ⟨w.toNat / 64, by have := w.isLt; omega⟩
      complete := fun w => hcand6_world w
    }, hfast⟩

  · 
    have hodd : chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true := by
      cases hx : chunkX.getLsbD 0 <;> cases hz : chunkZ.getLsbD 0 <;> simp_all
    
    have hmask5 : ∀ j : Nat, j < 5 →
        ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
          (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)) := by
      intro j hj
      have hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
          16 * ((chunkX.toNat + chunkZ.toNat) % 2) := by
        simp only [BitVec.toNat_add, BitVec.toNat_mul]
        norm_num
        omega
      have hbit : ∀ (v : u64) (k : Nat), k < 5 → v.getLsbD k = (v.toNat % 32).testBit k := by
        intro v k hk
        rw [show (32 : Nat) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
        simp [hk]
      have hc : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) =
          decide ((chunkX.toNat + chunkZ.toNat) % 2 = 1) := by
        rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one chunkX.toNat with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one chunkZ.toNat with h2 | h2 <;>
        simp [h1, h2, Nat.add_mod]
      rw [hbit _ j hj, hm, hc]
      rcases Nat.mod_two_eq_zero_or_one (chunkX.toNat + chunkZ.toNat) with h | h <;>
      · rw [h]
        interval_cases j <;> decide
    have hf_low : ∀ w : u64, ∀ j : Nat, j < 5 →
        ((decorationObs chunkX chunkZ w).getLsbD j ^^
          (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0))) = w.getLsbD j := by
      intro w j hj
      have hl : (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat % 32 =
          w.toNat % 32 := h_xor_mask_mod w 0 (by omega) (Nat.one_dvd _) (Nat.one_dvd _)
      have hbit : ∀ (v : u64), v.getLsbD j = (v.toNat % 32).testBit j := by
        intro v
        rw [show (32 : Nat) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
        simp [hj]
      dsimp only [decorationObs]
      rw [← hmask5 j hj, ← BitVec.getLsbD_xor, hbit, hl, ← hbit]

    
    have htriple := decorationSeed_triple_collision_bound chunkX chunkZ hodd
    have hu : ∃ u1 u2 : BitVec 57,
        ∀ a o : u64,
          ((rrefCoset a u1 u2).filter (fun x => decorationObs chunkX chunkZ x = o)).card ≤ 2 := by
      let f : u64 → u64 := decorationObs chunkX chunkZ
      have hmem_bvUniv : ∀ {n : Nat} (x : BitVec n), x ∈ bvUniv n := by
        intro n x
        simp only [bvUniv, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x.toFin, by simp⟩
      have hcard_bvUniv : ∀ n : Nat, (bvUniv n).card = 2 ^ n := by
        intro n
        rw [bvUniv, Finset.card_image_of_injective _ (fun a b h => by
          simpa using congrArg BitVec.toFin h)]
        simp
      have hD1_bits : ∀ (u1 : BitVec 57),
          (rrefD1 u1).getLsbD 5 = true ∧ (rrefD1 u1).getLsbD 6 = false ∧
          (∀ j : Nat, j < 57 → (rrefD1 u1).getLsbD (j + 7) = u1.getLsbD j) := by
        intro u1
        have htb : ∀ k : Nat, (1 + 4 * u1.toNat).testBit k =
            if k < 2 then (1 : Nat).testBit k else u1.toNat.testBit (k - 2) := by
          intro k
          rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
          exact Nat.testBit_two_pow_mul_add u1.toNat (by norm_num : 1 < 2 ^ 2) k
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [htb]
        · rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [htb]
          decide
        · rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [show j + 7 < 64 by omega, show ¬(j + 7 < 5) by omega,
            show j + 7 - 5 = j + 2 by omega, show j + 2 < 64 by omega,
            htb, show ¬(j + 2 < 2) by omega, BitVec.testBit_toNat]
      have hD2_bits : ∀ (u2 : BitVec 57),
          (rrefD2 u2).getLsbD 5 = false ∧ (rrefD2 u2).getLsbD 6 = true ∧
          (∀ j : Nat, j < 57 → (rrefD2 u2).getLsbD (j + 7) = u2.getLsbD j) := by
        intro u2
        have htb : ∀ k : Nat, (2 + 4 * u2.toNat).testBit k =
            if k < 2 then (2 : Nat).testBit k else u2.toNat.testBit (k - 2) := by
          intro k
          rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
          exact Nat.testBit_two_pow_mul_add u2.toNat (by norm_num : 2 < 2 ^ 2) k
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [htb]
        · rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [htb]
          decide
        · rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
          simp [show j + 7 < 64 by omega, show ¬(j + 7 < 5) by omega,
            show j + 7 - 5 = j + 2 by omega, show j + 2 < 64 by omega,
            htb, show ¬(j + 2 < 2) by omega, BitVec.testBit_toNat]
      have hD1_inj : ∀ {u1 u1' : BitVec 57}, rrefD1 u1 = rrefD1 u1' → u1 = u1' := by
        intro u1 u1' h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [← (hD1_bits u1).2.2 j hj, ← (hD1_bits u1').2.2 j hj, h]
      have hD2_inj : ∀ {u2 u2' : BitVec 57}, rrefD2 u2 = rrefD2 u2' → u2 = u2' := by
        intro u2 u2' h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [← (hD2_bits u2).2.2 j hj, ← (hD2_bits u2').2.2 j hj, h]
      have hxor_cancel : ∀ (a u v : u64), (a ^^^ u) ^^^ (a ^^^ v) = u ^^^ v := by
        intro a u v
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [BitVec.getLsbD_xor]
        cases a.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl
      have hxor_self_cancel : ∀ (a u : u64), a ^^^ (a ^^^ u) = u := by
        intro a u
        simpa using hxor_cancel a 0 u
      have hcoset_form : ∀ (a : u64) (u1 u2 : BitVec 57) (x : u64),
          x ∈ rrefCoset a u1 u2 →
          ∃ v : u64, (v = 0 ∨ v = rrefD1 u1 ∨ v = rrefD2 u2 ∨ v = rrefD1 u1 ^^^ rrefD2 u2) ∧ x = a ^^^ v := by
        intro a u1 u2 x hx
        simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, Or.inl rfl, by simp⟩
        · exact ⟨rrefD1 u1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨rrefD2 u2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨rrefD1 u1 ^^^ rrefD2 u2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      have hsubspace_xor : ∀ (d1 d2 u v : u64),
          (u = 0 ∨ u = d1 ∨ u = d2 ∨ u = d1 ^^^ d2) →
          (v = 0 ∨ v = d1 ∨ v = d2 ∨ v = d1 ^^^ d2) →
          u ^^^ v = 0 ∨ u ^^^ v = d1 ∨ u ^^^ v = d2 ∨ u ^^^ v = d1 ^^^ d2 := by
        intro d1 d2 u v hu hv
        have hd12 : d1 ^^^ (d1 ^^^ d2) = d2 := by simpa using hxor_cancel d1 0 d2
        have hd21 : d2 ^^^ (d1 ^^^ d2) = d1 := by rw [BitVec.xor_comm d1 d2]; simpa using hxor_cancel d2 0 d1
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · left; simp
        · right; left; simp
        · right; right; left; simp
        · right; right; right; simp
        · right; left; simp
        · left; simp
        · right; right; right; rfl
        · right; right; left; exact hd12
        · right; right; left; simp
        · right; right; right; exact BitVec.xor_comm _ _
        · left; simp
        · right; left; exact hd21
        · right; right; right; simp
        · right; right; left; rw [BitVec.xor_comm]; exact hd12
        · right; left; rw [BitVec.xor_comm]; exact hd21
        · left; simp
      have hcoset_xor : ∀ (a : u64) (u1 u2 : BitVec 57) (x y : u64),
          x ∈ rrefCoset a u1 u2 → y ∈ rrefCoset a u1 u2 →
          x ^^^ y = 0 ∨ x ^^^ y = rrefD1 u1 ∨ x ^^^ y = rrefD2 u2 ∨ x ^^^ y = rrefD1 u1 ^^^ rrefD2 u2 := by
        intro a u1 u2 x y hx hy
        obtain ⟨vx, hvx, rfl⟩ := hcoset_form a u1 u2 x hx
        obtain ⟨vy, hvy, rfl⟩ := hcoset_form a u1 u2 y hy
        rw [hxor_cancel]
        exact hsubspace_xor (rrefD1 u1) (rrefD2 u2) vx vy hvx hvy
      have htag_eq_D1 : ∀ (a : u64) (u1 u2 : BitVec 57) (x y : u64),
          x ∈ rrefCoset a u1 u2 → y ∈ rrefCoset a u1 u2 →
          (x ^^^ y).getLsbD 5 = true → (x ^^^ y).getLsbD 6 = false →
          x ^^^ y = rrefD1 u1 := by
        intro a u1 u2 x y hx hy h5 h6
        have ⟨h15, h16, _⟩ := hD1_bits u1
        have ⟨h25, h26, _⟩ := hD2_bits u2
        rcases hcoset_xor a u1 u2 x y hx hy with hz | hz | hz | hz
        · rw [hz] at h5; simp at h5
        · exact hz
        · rw [hz, h25] at h5; cases h5
        · rw [hz, BitVec.getLsbD_xor, h16, h26] at h6; cases h6
      have htag_eq_D2 : ∀ (a : u64) (u1 u2 : BitVec 57) (x y : u64),
          x ∈ rrefCoset a u1 u2 → y ∈ rrefCoset a u1 u2 →
          (x ^^^ y).getLsbD 5 = false → (x ^^^ y).getLsbD 6 = true →
          x ^^^ y = rrefD2 u2 := by
        intro a u1 u2 x y hx hy h5 h6
        have ⟨h15, h16, _⟩ := hD1_bits u1
        have ⟨h25, h26, _⟩ := hD2_bits u2
        rcases hcoset_xor a u1 u2 x y hx hy with hz | hz | hz | hz
        · rw [hz] at h6; simp at h6
        · rw [hz, h15] at h5; cases h5
        · exact hz
        · rw [hz, BitVec.getLsbD_xor, h15, h25] at h5; cases h5
      have hcard_pair_le : ∀ (t : Finset u64) (x y : u64), t ⊆ ({x, y} : Finset u64) → t.card ≤ 2 := by
        intro t x y hsub
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {y}).trans (by simp))
      have hexists_pair_D1 : ∀ (t : Finset u64) (a : u64) (u1 u2 : BitVec 57),
          t ⊆ rrefCoset a u1 u2 → t.card = 3 →
          ∃ x ∈ t, ∃ y ∈ t, (x ^^^ y).getLsbD 5 = true ∧ (x ^^^ y).getLsbD 6 = false := by
        intro t a u1 u2 hsub hcard
        let e0 := a
        let e1 := a ^^^ rrefD1 u1
        let e2 := a ^^^ rrefD2 u2
        let e3 := a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)
        have hpair : (e0 ∈ t ∧ e1 ∈ t) ∨ (e2 ∈ t ∧ e3 ∈ t) := by
          by_contra h
          simp only [not_or, not_and] at h
          have hsub2 : ∃ p q : u64, t ⊆ ({p, q} : Finset u64) := by
            by_cases h0 : e0 ∈ t
            · have h1 : e1 ∉ t := h.1 h0
              by_cases h2 : e2 ∈ t
              · have h3 : e3 ∉ t := h.2 h2
                refine ⟨e0, e2, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h1 | exact absurd hx h3
              · refine ⟨e0, e3, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h1 | exact absurd hx h2
            · by_cases h2 : e2 ∈ t
              · have h3 : e3 ∉ t := h.2 h2
                refine ⟨e1, e2, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h3
              · refine ⟨e1, e3, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h2
          rcases hsub2 with ⟨p, q, hpq⟩
          have := hcard_pair_le t p q hpq
          omega
        have ⟨h15, h16, _⟩ := hD1_bits u1
        have ⟨h25, h26, _⟩ := hD2_bits u2
        rcases hpair with ⟨h0, h1⟩ | ⟨h2, h3⟩
        · exact ⟨e0, h0, e1, h1, by rw [show e0 ^^^ e1 = rrefD1 u1 from hxor_self_cancel _ _]; exact h15,
            by rw [show e0 ^^^ e1 = rrefD1 u1 from hxor_self_cancel _ _]; exact h16⟩
        · have he23 : e2 ^^^ e3 = rrefD1 u1 := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            simp only [e2, e3, BitVec.getLsbD_xor]
            cases a.getLsbD i <;> cases (rrefD1 u1).getLsbD i <;> cases (rrefD2 u2).getLsbD i <;> rfl
          exact ⟨e2, h2, e3, h3, by rw [he23]; exact h15, by rw [he23]; exact h16⟩
      have hexists_pair_D2 : ∀ (t : Finset u64) (a : u64) (u1 u2 : BitVec 57),
          t ⊆ rrefCoset a u1 u2 → t.card = 3 →
          ∃ x ∈ t, ∃ y ∈ t, (x ^^^ y).getLsbD 5 = false ∧ (x ^^^ y).getLsbD 6 = true := by
        intro t a u1 u2 hsub hcard
        let e0 := a
        let e1 := a ^^^ rrefD1 u1
        let e2 := a ^^^ rrefD2 u2
        let e3 := a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)
        have hpair : (e0 ∈ t ∧ e2 ∈ t) ∨ (e1 ∈ t ∧ e3 ∈ t) := by
          by_contra h
          simp only [not_or, not_and] at h
          have hsub2 : ∃ p q : u64, t ⊆ ({p, q} : Finset u64) := by
            by_cases h0 : e0 ∈ t
            · have h2 : e2 ∉ t := h.1 h0
              by_cases h1 : e1 ∈ t
              · have h3 : e3 ∉ t := h.2 h1
                refine ⟨e0, e1, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h2 | exact absurd hx h3
              · refine ⟨e0, e3, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h2 | exact absurd hx h1
            · by_cases h1 : e1 ∈ t
              · have h3 : e3 ∉ t := h.2 h1
                refine ⟨e2, e1, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h3
              · refine ⟨e2, e3, fun x hx => ?_⟩
                have := hsub hx
                simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h1
          rcases hsub2 with ⟨p, q, hpq⟩
          have := hcard_pair_le t p q hpq
          omega
        have ⟨h15, h16, _⟩ := hD1_bits u1
        have ⟨h25, h26, _⟩ := hD2_bits u2
        rcases hpair with ⟨h0, h2⟩ | ⟨h1, h3⟩
        · exact ⟨e0, h0, e2, h2, by rw [show e0 ^^^ e2 = rrefD2 u2 from hxor_self_cancel _ _]; exact h25,
            by rw [show e0 ^^^ e2 = rrefD2 u2 from hxor_self_cancel _ _]; exact h26⟩
        · have he13 : e1 ^^^ e3 = rrefD2 u2 := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            simp only [e1, e3, BitVec.getLsbD_xor]
            cases a.getLsbD i <;> cases (rrefD1 u1).getLsbD i <;> cases (rrefD2 u2).getLsbD i <;> rfl
          exact ⟨e1, h1, e3, h3, by rw [he13]; exact h25, by rw [he13]; exact h26⟩
      have huniq : ∀ {t : Finset u64} {a a' : u64} {p p' : BitVec 57 × BitVec 57},
          t ⊆ rrefCoset a p.1 p.2 → t ⊆ rrefCoset a' p'.1 p'.2 → t.card = 3 → p = p' := by
        intro t a a' p p' hsub hsub' hcard
        obtain ⟨x, hx, y, hy, h5, h6⟩ := hexists_pair_D1 t a p.1 p.2 hsub hcard
        have hu1 : p.1 = p'.1 := hD1_inj ((htag_eq_D1 a p.1 p.2 x y (hsub hx) (hsub hy) h5 h6).symm.trans
          (htag_eq_D1 a' p'.1 p'.2 x y (hsub' hx) (hsub' hy) h5 h6))
        obtain ⟨x', hx', y', hy', h5', h6'⟩ := hexists_pair_D2 t a p.1 p.2 hsub hcard
        have hu2 : p.2 = p'.2 := hD2_inj ((htag_eq_D2 a p.1 p.2 x' y' (hsub hx') (hsub hy') h5' h6').symm.trans
          (htag_eq_D2 a' p'.1 p'.2 x' y' (hsub' hx') (hsub' hy') h5' h6'))
        exact Prod.ext hu1 hu2

      have hpigeon :
          ∀ (U : Finset (BitVec 57 × BitVec 57)) (T : Finset (Finset u64))
            (P : BitVec 57 × BitVec 57 → Prop),
            T.card < U.card →
            (∀ p, P p → ∃ t ∈ T, t.card = 3 ∧ ∃ a : u64, t ⊆ rrefCoset a p.1 p.2) →
            ∃ p ∈ U, ¬ P p := by
        intro U T P hT_lt hbad_wit
        classical
        let Bad : Finset (BitVec 57 × BitVec 57) := U.filter P
        let pick : BitVec 57 × BitVec 57 → Finset u64 := fun p =>
          if hp : P p then (hbad_wit p hp).choose else ∅
        have hBad_le : Bad.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro p hp
            have hpP : P p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
            exact Finset.mem_coe.mpr (by simpa only [pick, hpP, ↓reduceDIte] using (hbad_wit p hpP).choose_spec.1)
          · intro p hp q hq heq
            have hpP : P p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
            have hqP : P q := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
            have hspecp := (hbad_wit p hpP).choose_spec
            have hspecq := (hbad_wit q hqP).choose_spec
            simp only [pick, hpP, hqP, ↓reduceDIte] at heq
            rcases hspecp.2.2 with ⟨a, ha⟩
            rcases hspecq.2.2 with ⟨a', ha'⟩
            rw [← heq] at ha'
            exact huniq ha ha' hspecp.2.1
        have hBad_lt : Bad.card < U.card := lt_of_le_of_lt hBad_le hT_lt
        obtain ⟨p, hpU, hpNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
        exact ⟨p, hpU, fun hpP => hpNotBad (Finset.mem_filter.mpr ⟨hpU, hpP⟩)⟩
      let U : Finset (BitVec 57 × BitVec 57) := bvUniv 57 ×ˢ bvUniv 57
      have hU_card : U.card = 2 ^ 114 := by
        dsimp only [U]
        rw [Finset.card_product, hcard_bvUniv]
        norm_num
      let T : Finset (Finset u64) :=
        (bvUniv 64).biUnion (fun o => ((bvUniv 64).filter (fun w => f w = o)).powersetCard 3)
      have hT_lt : T.card < U.card := by
        have hle : T.card ≤ ∑ o ∈ bvUniv 64,
            ((bvUniv 64).filter (fun w => f w = o)).card.choose 3 := by
          dsimp only [T]
          refine (Finset.card_biUnion_le).trans ?_
          exact Finset.sum_le_sum fun o _ => (Finset.card_powersetCard 3 _).le
        rw [hU_card]
        exact lt_of_le_of_lt hle htriple
      have hbad_wit : ∀ p : BitVec 57 × BitVec 57,
          (∃ a o : u64, 3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card) →
          ∃ t ∈ T, t.card = 3 ∧ ∃ a : u64, t ⊆ rrefCoset a p.1 p.2 := by
        rintro p ⟨a, o, hge⟩
        obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hge
        refine ⟨t, ?_, htcard, a, fun x hx => (Finset.mem_filter.mp (htsub hx)).1⟩
        dsimp only [T]
        rw [Finset.mem_biUnion]
        refine ⟨o, hmem_bvUniv o, ?_⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_filter.mpr ⟨hmem_bvUniv x, (Finset.mem_filter.mp (htsub hx)).2⟩, htcard⟩
      obtain ⟨p, _, hpNotBad⟩ := hpigeon U T
        (fun p => ∃ a o : u64, 3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card)
        hT_lt hbad_wit
      refine ⟨p.1, p.2, fun a o => ?_⟩
      change ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card ≤ 2
      by_contra hgt
      exact hpNotBad ⟨a, o, by omega⟩

    
    have hc := decorationSeed_forward_circuit chunkX chunkZ
    exact johnSeedTheorem_of_low5_forward_coset
      (decorationObs chunkX chunkZ)
      (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)
      hf_low hc hu
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/johnSeedTheorem_of_low5_forward_coset/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/johnSeedTheorem_of_low5_forward_coset/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Complete bedrock blueprint written to scratch/blueprint.md decomposing johnSeedTheorem_of_low5_forward_coset into three independent, completely constructive subgoals (cosetDecode_complete, exists_cosetPrep_circuit <= 400 gates, exists_cosetSelect_circuit <= 1000 gates) plus direct Cslib circuit composition glue achieving total gate cost <= 63400 <= 65536 and N = 2^58.
```

## 7. Established Findings
- **Your own**: `nodes/johnSeedTheorem_of_low5_forward_coset/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/johnSeedTheorem_of_low5_forward_coset/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=submit --node_id=johnSeedTheorem_of_low5_forward_coset --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop/nodes/johnSeedTheorem_of_low5_forward_coset/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=johnSeedTheorem_of_low5_forward_coset --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

