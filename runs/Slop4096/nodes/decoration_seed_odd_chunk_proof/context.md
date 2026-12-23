# Mathematical Context Briefing for Subgoal: `decoration_seed_odd_chunk_proof`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `decoration_seed_odd_chunk_proof`
- **Target Lean Declaration**:
```lean
theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 3. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/decoration_seed_odd_chunk_proof/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem odd_even_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = false) :
    High59Unranker chunkX chunkZ 4094
theorem even_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = false) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4094
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

Combined into the target by this sketch:

```lean
by
  
  
  have hpow2_dvd : ∀ {x : u64} {k : Nat},
      (∀ j < k, x.getLsbD j = false) → 2 ^ k ∣ x.toNat := by
    intro x k h
    induction k with
    | zero => exact Nat.one_dvd x.toNat
    | succ k ih =>
      have h_factor : 2 ^ k * (x.toNat / 2 ^ k) = x.toNat :=
        Nat.mul_div_cancel' (ih (fun j hj => h j (by omega)))
      have h_even : 2 ∣ x.toNat / 2 ^ k := by
        have h_bit_zero : x.getLsbD k = false := h k (by omega)
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
          decide_eq_false_iff_not] at h_bit_zero
        omega
      rw [Nat.pow_succ, ← h_factor]
      exact Nat.mul_dvd_mul_left (2 ^ k) h_even
  have hlow_false : ∀ {x : u64} {k : Nat},
      2 ^ k ∣ x.toNat → ∀ j < k, x.getLsbD j = false := by
    intro x k hdvd
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      have hdvd_k : 2 ^ k ∣ x.toNat :=
        dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) hdvd
      intro j hj
      by_cases hjk : j < k
      · exact ih hdvd_k j hjk
      · have hjeq : j = k := by omega
        rw [hjeq]
        have h_even : 2 ∣ x.toNat / 2 ^ k := by
          obtain ⟨q, hq⟩ := hdvd
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hdiv : x.toNat / 2 ^ k = 2 * q := by
            rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
          exact ⟨q, hdiv⟩
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        omega
  have hmod_pow2_eq : ∀ {w : Nat} {x y : BitVec w} {k : Nat},
      (∀ j < k, x.getLsbD j = y.getLsbD j) → x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
    intro w x y k h
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hlow : x.toNat % 2 ^ k = y.toNat % 2 ^ k := ih (fun j hj => h j (by omega))
      have hbit : (x.toNat / 2 ^ k) % 2 = (y.toNat / 2 ^ k) % 2 := by
        have hk := h k (by omega)
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at hk
        omega
      have hsplit : ∀ n : Nat,
          n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := fun n => by
        have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
        have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2 :=
          (Nat.div_add_mod (n / 2 ^ k) 2).symm
        have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ (k + 1) := by
          have hlt1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
          have hlt2 : (n / 2 ^ k) % 2 ≤ 1 := by omega
          have hmul : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k := by
            simpa using Nat.mul_le_mul_left (2 ^ k) hlt2
          rw [Nat.pow_succ]
          omega
        have hdecomp : n = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) +
            2 ^ (k + 1) * ((n / 2 ^ k) / 2) := by
          rw [Nat.pow_succ]
          calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := h1
            _ = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [← h2]
            _ = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) + 2 ^ k * 2 * ((n / 2 ^ k) / 2) := by ring
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hsplit x.toNat, hsplit y.toNat, hlow, hbit]
  have hbv_eq : ∀ {w : Nat} {x y : BitVec w},
      (∀ j < w, x.getLsbD j = y.getLsbD j) → x = y := by
    intro w x y h
    apply BitVec.eq_of_toNat_eq
    have hmod := hmod_pow2_eq h
    rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod

  
  have hmask_spec : ∀ chunkX chunkZ : u64,
      let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
      (∀ j < 4, mask.getLsbD j = false) ∧
      mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) ∧
      (chunkX.getLsbD 0 = false → 2 ∣ chunkX.toNat) ∧
      (chunkZ.getLsbD 0 = false → 2 ∣ chunkZ.toNat) := by
    intro chunkX chunkZ
    dsimp only
    have h16 : (16 : u64).toNat = 16 := rfl
    have hmod32 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
        (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
      have h1 : ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 =
          (16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 32 :=
        Nat.mod_mod_of_dvd _ (by decide)
      rw [h1, Nat.add_mod,
        Nat.mod_mod_of_dvd (16 * chunkX.toNat) (by decide : 32 ∣ 2 ^ 64),
        Nat.mod_mod_of_dvd (16 * chunkZ.toNat) (by decide : 32 ∣ 2 ^ 64),
        ← Nat.add_mod]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hdvd16 : 2 ^ 4 ∣ ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat :=
        Nat.dvd_of_mod_eq_zero (by omega)
      exact hlow_false hdvd16
    · have hdiv16 : (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat / 16) % 2 =
          (chunkX.toNat % 2 + chunkZ.toNat % 2) % 2 := by
        have hdiv : (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32) / 16 =
            (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat / 16) % 2 := by omega
        omega
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 4 : Nat) = 16 by decide,
        Nat.pow_zero, Nat.div_one, hdiv16]
      have hx2 : chunkX.toNat % 2 = 0 ∨ chunkX.toNat % 2 = 1 := by omega
      have hz2 : chunkZ.toNat % 2 = 0 ∨ chunkZ.toNat % 2 = 1 := by omega
      rcases hx2 with hx | hx <;> rcases hz2 with hz | hz <;> simp [hx, hz]
    · intro hx
      simpa using hpow2_dvd (x := chunkX) (k := 1) (fun j hj => by
        have : j = 0 := by omega
        rw [this]; exact hx)
    · intro hz
      simpa using hpow2_dvd (x := chunkZ) (k := 1) (fun j hj => by
        have : j = 0 := by omega
        rw [this]; exact hz)

  
  have hlift : ∀ (chunkX chunkZ : u64),
      (∀ j < 4, ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j = false) →
      High59Unranker chunkX chunkZ
        (if ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 then 4094 else 4096) →
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
    intro chunkX chunkZ hmask hunrank
    obtain ⟨rs, cHigh, hpos, hle, hcost, hsurj⟩ := hunrank
    let low5 : LUTCircuit (64 + digitWidth rs) 5 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 5 =>
        Fin.castAdd (digitWidth rs) ⟨i.val, by omega⟩
    let base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh
    let c64 : LUTCircuit (64 + digitWidth rs) 64 :=
      if ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 then
        (xorConstInto true (4 : Fin 64)).comp base64
      else base64
    have hcost64 : c64.program.cost affineLUTCost ≤ 4096 := by
      dsimp only [c64, base64, low5]
      cases hb4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4
      · simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hcost
        rw [ite_eq_right (fun h => Bool.false_ne_true h),
          Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_wiring, Nat.zero_add]
        exact hcost
      · simp only [hb4, ↓reduceIte] at hcost
        rw [ite_eq_left rfl,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
          Cslib.Circuits.Circuit.cost_wiring, cost_xorConstInto, Nat.zero_add]
        omega
    let spec : AffineLUTSpec u64 rs 64 := ⟨c64⟩
    have hex : ∀ world : u64, ∃ g : Fin rs.prod,
        spec.eval (decorationObs chunkX chunkZ world) g = world := by
      intro world
      obtain ⟨g, hg⟩ := hsurj world
      refine ⟨g, ?_⟩
      have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0)
        (Nat.one_dvd _) (Nat.one_dvd _)
      apply hbv_eq
      intro j hj
      simp only [spec, AffineLUTSpec.eval, decorationObs, getLsbD_bvOfFn, hj, ↓reduceDIte]
      have hbase : ∀ (i : Nat) (hi : i < 64),
          base64.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩ =
            if hi5 : i < 5 then (decorationSeed world chunkX chunkZ).getLsbD i
            else cHigh.eval affineLUTInterp
              (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i - 5, by omega⟩ := by
        intro i hi
        dsimp only [base64, low5]
        rw [Cslib.Circuits.Circuit.eval_append]
        by_cases hi5 : i < 5
        · simp only [hi5, ↓reduceDIte]
          rw [append_val_lt _ _ i hi hi5, Cslib.Circuits.Circuit.eval_wiring,
            Function.comp_apply, inputWires_castAdd]
          rfl
        · simp only [hi5, ↓reduceDIte]
          exact append_val_ge _ _ i hi (by omega)
      by_cases hj5 : j < 5
      · have hbit :
            (decorationSeed world chunkX chunkZ ^^^
              ((16 : u64) * chunkX + (16 : u64) * chunkZ)).getLsbD j =
            world.getLsbD j := by
          have h' := congrArg (fun v => v.getLsbD j) hlow
          simpa [BitVec.getLsbD_setWidth, hj5] using h'
        by_cases hj4 : j = 4
        · subst hj4
          dsimp only [c64]
          cases hb4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4
          · simp only [Bool.false_eq_true, ↓reduceIte, hbase 4 hj, hj5, ↓reduceDIte]
            rw [← hbit, BitVec.getLsbD_xor, hb4, Bool.xor_false]
          · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto]
            change (Function.update _ (4 : Fin 64) _) (4 : Fin 64) = _
            rw [Function.update_self]
            have h4 := hbase 4 hj
            simp only [hj5, ↓reduceDIte] at h4
            change (true ^^ base64.eval affineLUTInterp
              (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨4, hj⟩) = world.getLsbD 4
            rw [h4, ← hbit, BitVec.getLsbD_xor, hb4, Bool.xor_comm]
        · have hne4 : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => by
            have := congrArg Fin.val h; exact hj4 this
          have hmj : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j = false :=
            hmask j (by omega)
          dsimp only [c64]
          cases hb4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4
          · simp only [Bool.false_eq_true, ↓reduceIte, hbase j hj, hj5, ↓reduceDIte]
            rw [← hbit, BitVec.getLsbD_xor, hmj, Bool.xor_false]
          · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
              Function.update_of_ne hne4, hbase j hj, hj5, ↓reduceDIte]
            rw [← hbit, BitVec.getLsbD_xor, hmj, Bool.xor_false]
      · have hne4 : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => by
          have hv : j = 4 := congrArg Fin.val h
          omega
        have hhigh : cHigh.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨j - 5, by omega⟩ =
            world.getLsbD j := by
          have h' := congrArg (fun v => v.getLsbD (j - 5)) hg
          simp only [getLsbD_bvOfFn, show j - 5 < 59 by omega, ↓reduceDIte,
            BitVec.getLsbD_extractLsb', decide_true, Bool.true_and] at h'
          rwa [show 5 + (j - 5) = j by omega] at h'
        dsimp only [c64]
        cases hb4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4
        · simp only [Bool.false_eq_true, ↓reduceIte, hbase j hj, hj5, ↓reduceDIte, hhigh]
        · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
            Function.update_of_ne hne4, hbase j hj, hj5, ↓reduceDIte, hhigh]
    refine ⟨fun N decode => ConcreteUFast u64 4096 N 64 decode, rfl, rs.prod, hpos, ?_, ?_⟩
    · have hcast : (rs.prod : ℝ) ≤ ((2 ^ 58 : Nat) : ℝ) := Nat.cast_le.mpr hle
      have hpow : ((2 ^ 58 : Nat) : ℝ) = (2 : ℝ) ^ (58 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hcast.trans_eq hpow
    · let R : GuessInversion (decorationObs chunkX chunkZ) (Fin rs.prod) :=
        { reconstruct := spec.eval
          witness := fun w => Classical.choose (hex w)
          complete := fun w => Classical.choose_spec (hex w) }
      exact ⟨R, rs, rfl, spec, hcost64, fun o g => rfl⟩

  
  have heven_even : ∀ (chunkX chunkZ : u64),
      2 ∣ chunkX.toNat → 2 ∣ chunkZ.toNat → High59Unranker chunkX chunkZ 4096 := by
    intro chunkX chunkZ hx hz
    have hwidth : digitWidth [2 ^ 58] = 58 := by
      simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
    let wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58]) := fun i =>
      if i.val = 0 then Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)
      else Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩
    let cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59 :=
      (xorConstInto (((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 5) (0 : Fin 59)).comp
        (Cslib.Circuits.Circuit.wiring _ wireEvenHigh)
    refine ⟨[2 ^ 58], cHigh, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · dsimp only [cHigh]
      rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring, cost_xorConstInto]
      omega
    · intro world
      have hlt : world.toNat / 64 < [2 ^ 58].prod := by
        have hw := world.isLt
        simp only [List.prod_singleton]
        omega
      refine ⟨⟨world.toNat / 64, hlt⟩, ?_⟩
      have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 1)
        (by simpa using hx) (by simpa using hz)
      apply hbv_eq
      intro i hi
      simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, BitVec.getLsbD_extractLsb', decide_true,
        Bool.true_and, cHigh, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
        Cslib.Circuits.Circuit.eval_wiring]
      by_cases hi0 : i = 0
      · subst hi0
        change (Function.update _ (0 : Fin 59) _) (0 : Fin 59) = _
        rw [Function.update_self]
        have hw0 : wireEvenHigh (0 : Fin 59) = Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64) :=
          rfl
        rw [Function.comp_apply, hw0, inputWires_castAdd]
        have hbit5 := congrArg (fun v => v.getLsbD 5) hlow
        simp only [BitVec.getLsbD_setWidth, show (5 : Nat) < 1 + 5 by omega, decide_true,
          Bool.true_and, BitVec.getLsbD_xor] at hbit5
        change ((((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 5) ^^
          (decorationSeed world chunkX chunkZ).getLsbD 5) = world.getLsbD (5 + 0)
        rw [Bool.xor_comm, show 5 + 0 = 5 by omega]
        exact hbit5
      · have hne0 : (⟨i, hi⟩ : Fin 59) ≠ (0 : Fin 59) := fun h => hi0 (congrArg Fin.val h)
        rw [Function.update_of_ne hne0]
        simp only [Function.comp_apply, wireEvenHigh, hi0, ↓reduceIte, inputWires_natAdd,
          digitBits_singleton]
        change (world.toNat / 2 ^ 6).testBit (i - 1) = world.getLsbD (5 + i)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          ← BitVec.testBit_toNat, show 6 + (i - 1) = 5 + i by omega]

  
  intro chunkX chunkZ
  obtain ⟨hmask, hbit4, hdivX, hdivZ⟩ := hmask_spec chunkX chunkZ
  cases hx0 : chunkX.getLsbD 0 <;> cases hz0 : chunkZ.getLsbD 0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact heven_even chunkX chunkZ (hdivX hx0) (hdivZ hz0)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact even_odd_high59_unranker chunkX chunkZ hx0 hz0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact odd_even_high59_unranker chunkX chunkZ hx0 hz0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact odd_odd_high59_unranker chunkX chunkZ hx0 hz0
```

| Child | Status | Findings |
|---|---|---|
| `odd_even_high59_unranker` | formal_statement | `nodes/odd_even_high59_unranker/findings.md` |
| `even_odd_high59_unranker` | formal_statement | `nodes/even_odd_high59_unranker/findings.md` |
| `odd_odd_high59_unranker` | formal_statement | `nodes/odd_odd_high59_unranker/findings.md` |

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=approved --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=replan --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

