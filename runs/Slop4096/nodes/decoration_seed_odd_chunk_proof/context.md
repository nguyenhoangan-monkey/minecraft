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
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

Combined into the target by this sketch:

```lean
by
  -- [s1] Low-bit characterization of `mask = 16 * chunkX + 16 * chunkZ`.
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
    have hdiv2 : ∀ {x : u64}, x.getLsbD 0 = false → 2 ∣ x.toNat := by
      intro x hx
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at hx
      omega
    refine ⟨?_, ?_, hdiv2, hdiv2⟩
    · have hlow4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).setWidth 4 = 0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth]
        change ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 2 ^ 4 = 0
        omega
      intro j hj
      have h := congrArg (fun v => v.getLsbD j) hlow4
      simpa [BitVec.getLsbD_setWidth, hj] using h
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

  -- [s2] Exact 59-bit-to-64-bit LUTCircuit lifting reduction.
  have hlift : ∀ (chunkX chunkZ : u64),
      let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
      (∀ j < 4, mask.getLsbD j = false) →
      High59Unranker chunkX chunkZ (if mask.getLsbD 4 then 4094 else 4096) →
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
    intro chunkX chunkZ mask hmask hunrank
    obtain ⟨rs, cHigh, hpos, hle, hcost, hsurj⟩ := hunrank
    let low5 : LUTCircuit (64 + digitWidth rs) 5 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 5 =>
        Fin.castAdd (digitWidth rs) ⟨i.val, by omega⟩
    let base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh
    let c64 : LUTCircuit (64 + digitWidth rs) 64 :=
      if mask.getLsbD 4 then (xorConstInto true (4 : Fin 64)).comp base64 else base64
    have hcost64 : c64.program.cost affineLUTCost ≤ 4096 := by
      dsimp only [c64, base64, low5]
      cases hb4 : mask.getLsbD 4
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
      have hc64 : ∀ (i : Nat) (hi : i < 64),
          c64.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩ =
            ((if i = 4 then mask.getLsbD 4 else false) ^^
              base64.eval affineLUTInterp
                (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩) := by
        intro i hi
        dsimp only [c64]
        cases hb4 : mask.getLsbD 4
        · simp only [Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_xor]
        · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto]
          by_cases hi4 : i = 4
          · subst hi4
            simp only
            change (Function.update _ (4 : Fin 64) _) (4 : Fin 64) = _
            rw [Function.update_self]
            rfl
          · have hne4 : (⟨i, hi⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => hi4 (congrArg Fin.val h)
            simp only [Function.update_of_ne hne4, ite_eq_right hi4, Bool.false_xor]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [spec, AffineLUTSpec.eval, decorationObs, getLsbD_bvOfFn, hj, ↓reduceDIte]
      rw [hc64 j hj, hbase j hj]
      by_cases hj5 : j < 5
      · simp only [hj5, ↓reduceDIte]
        have hbit : (decorationSeed world chunkX chunkZ ^^^ mask).getLsbD j = world.getLsbD j := by
          have h' := congrArg (fun v => v.getLsbD j) hlow
          simpa [mask, BitVec.getLsbD_setWidth, hj5] using h'
        have hmj : (if j = 4 then mask.getLsbD 4 else false) = mask.getLsbD j := by
          by_cases hj4 : j = 4
          · simp [hj4]
          · simp [hj4, hmask j (by omega)]
        rw [hmj, ← hbit, BitVec.getLsbD_xor, Bool.xor_comm]
      · have hj4 : j ≠ 4 := by omega
        simp only [hj5, hj4, ↓reduceDIte, ↓reduceIte, Bool.false_xor]
        have h' := congrArg (fun v => v.getLsbD (j - 5)) hg
        simp only [getLsbD_bvOfFn, show j - 5 < 59 by omega, ↓reduceDIte,
          BitVec.getLsbD_extractLsb', decide_true, Bool.true_and] at h'
        rwa [show 5 + (j - 5) = j by omega] at h'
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

  -- [s3] Complete 2-gate unranker for the even-even quadrant.
  have heven_even : ∀ (chunkX chunkZ : u64),
      2 ∣ chunkX.toNat → 2 ∣ chunkZ.toNat → High59Unranker chunkX chunkZ 4096 := by
    intro chunkX chunkZ hx hz
    let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
    have hwidth : digitWidth [2 ^ 58] = 58 := by
      simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
    let wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58]) := fun i =>
      if i.val = 0 then Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)
      else Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩
    let cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59 :=
      (xorConstInto (mask.getLsbD 5) (0 : Fin 59)).comp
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
      apply BitVec.eq_of_getLsbD_eq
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
        change (mask.getLsbD 5 ^^ (decorationSeed world chunkX chunkZ).getLsbD 5) =
          world.getLsbD (5 + 0)
        rw [Bool.xor_comm, show 5 + 0 = 5 by omega]
        exact hbit5
      · have hne0 : (⟨i, hi⟩ : Fin 59) ≠ (0 : Fin 59) := fun h => hi0 (congrArg Fin.val h)
        rw [Function.update_of_ne hne0]
        simp only [Function.comp_apply, wireEvenHigh, hi0, ↓reduceIte, inputWires_natAdd,
          digitBits_singleton]
        change (world.toNat / 2 ^ 6).testBit (i - 1) = world.getLsbD (5 + i)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          ← BitVec.testBit_toNat, show 6 + (i - 1) = 5 + i by omega]

  -- [s5] Four-way parity quadrant split discharging even-even inline and delegating the 2 odd regimes.
  intro chunkX chunkZ
  obtain ⟨hmask, hbit4, hdivX, hdivZ⟩ := hmask_spec chunkX chunkZ
  cases hx0 : chunkX.getLsbD 0 <;> cases hz0 : chunkZ.getLsbD 0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact heven_even chunkX chunkZ (hdivX hx0) (hdivZ hz0)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact odd_odd_high59_unranker chunkX chunkZ hx0 hz0
```

| Child | Status | Findings |
|---|---|---|
| `mixed_parity_high59_unranker` | formal_statement | `nodes/mixed_parity_high59_unranker/findings.md` |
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

