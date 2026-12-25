# Mathematical Context Briefing for Subgoal: `obsTable11_cert_triple_and_sep6`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `obsTable11_cert_triple_and_sep6`
- **Target Lean Declaration**:
```lean
theorem obsTable11_cert_triple_and_sep6 : ∀ i p : Fin 64,
    orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 sep6Obs11.toList &&&
    ~~~(orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 obsTable11.toList) = 0#64
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1)`
- **Parent Blueprint**: If `nodes/decorationObs_1_1_props/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ :=
    concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext
      rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationObs_1_1_props
  obtain ⟨hmr_pow, hsupp⟩ := mixed_radix_bounds rs
  obtain ⟨hinj, hne, hcap, hsum, hmixle, hobsSub⟩ :=
    circuit_basic_and_obs_lt_five hobs hsize hinv
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hmix_le : (S_mix c).card ≤ 3 :=
    hmixle.trans ((Finset.card_le_univ (G_mix c)).trans (by rw [Fintype.card_fin]; exact hsize))
  have hguess_le : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hcap.trans hprod_le)
  have hcases : (S_guess c).card = 56 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 58 := by
    omega
  rcases hcases with h56 | h57 | h58
  · exact regime_card56_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h56
  · exact regime_card57_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h57
  · have hw58 : digitWidth rs = 58 := hmr_pow 58 (by rw [h58] at hcap; omega)
    exact regime_card58_impossible hobs hw58 hsize hinv hinj hne hsum hmixle hobsSub h58

theorem decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1) :=
by
  
  have hb00 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 0 (by decide) r)) =
      obsTable11[obsBatchIdx11 0 (by decide) r] := by
    decide +kernel
  have hb16 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 16 (by decide) r)) =
      obsTable11[obsBatchIdx11 16 (by decide) r] := by
    decide +kernel
  have hb32 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 32 (by decide) r)) =
      obsTable11[obsBatchIdx11 32 (by decide) r] := by
    decide +kernel
  have hb48 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 48 (by decide) r)) =
      obsTable11[obsBatchIdx11 48 (by decide) r] := by
    decide +kernel
  have hT : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = obsTable11[r] := by
    intro r
    by_cases h16 : r.val < 16
    · have hr : r = obsBatchIdx11 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx11])
      rw [hr]
      exact hb00 ⟨r.val, h16⟩
    · by_cases h32 : r.val < 32
      · have hr : r = obsBatchIdx11 16 (by decide) ⟨r.val - 16, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx11]; omega)
        rw [hr]
        exact hb16 ⟨r.val - 16, by omega⟩
      · by_cases h48 : r.val < 48
        · have hr : r = obsBatchIdx11 32 (by decide) ⟨r.val - 32, by omega⟩ :=
            Fin.ext (by simp [obsBatchIdx11]; omega)
          rw [hr]
          exact hb32 ⟨r.val - 32, by omega⟩
        · have hr : r = obsBatchIdx11 48 (by decide) ⟨r.val - 48, by omega⟩ :=
            Fin.ext (by simp [obsBatchIdx11]; omega)
          rw [hr]
          exact hb48 ⟨r.val - 48, by omega⟩
  have hS : ∀ t : Fin 6, decorationObs 1 1 (sep6 t) = sep6Obs11[t] := by
    decide +kernel
  
  have ones_bit : ∀ q : Fin 64, (BitVec.allOnes 64).getLsbD q.val = true := by
    intro q
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true q.isLt
  have not_bit : ∀ (v : u64) (q : Fin 64), (~~~v).getLsbD q.val = true → v.getLsbD q.val = false := by
    intro v q h
    rw [BitVec.getLsbD_not, decide_eq_true q.isLt, Bool.true_and] at h
    simpa using h
  have xor3 : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c) := by
    decide
  
  have T_len : obsTable11.toList.length = 64 := Vector.length_toList
  have T_get : ∀ k : Fin 64, obsTable11.toList[k.val]? = some obsTable11[k] := by
    intro k
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact k.isLt),
      Vector.getElem_toList]
    rfl
  have S_get : ∀ t : Fin 6, sep6Obs11.toList[t.val]? = some sep6Obs11[t] := by
    intro t
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact t.isLt),
      Vector.getElem_toList]
    rfl
  
  have om_sound : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (i r : ℕ) (xs : List u64),
      (orMaskList11 p f r xs).getLsbD i = true →
      ∃ (k : ℕ) (x : u64), xs[k]? = some x ∧ p (r + k) x = true ∧
        (f (r + k) x).getLsbD i = true := by
    intro p f i r xs h
    induction xs generalizing r with
    | nil => simp [orMaskList11] at h
    | cons x xs ih =>
      cases hp : p r x
      · simp only [orMaskList11, hp, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) h
        refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hp'
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hf'
      · simp only [orMaskList11, hp, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at h
        rcases h with hx | hrest
        · exact ⟨0, x, by simp, by simpa using hp, by simpa using hx⟩
        · obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) hrest
          refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
          · rw [show r + (k + 1) = r + 1 + k by omega]
            exact hp'
          · rw [show r + (k + 1) = r + 1 + k by omega]
            exact hf'
  
  have om_complete : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (i : ℕ) (xs : List u64)
      (r k : ℕ) (x : u64), xs[k]? = some x → p (r + k) x = true →
      (f (r + k) x).getLsbD i = true → (orMaskList11 p f r xs).getLsbD i = true := by
    intro p f i xs
    induction xs with
    | nil =>
      intro r k x hget
      simp at hget
    | cons y ys ih =>
      intro r k x hget hp hf
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [Nat.add_zero] at hp hf
        simp [orMaskList11, hp, hf]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        have htail := ih (r + 1) k x hget
          (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hp)
          (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hf)
        cases hpy : p r y <;> simp [orMaskList11, hpy, htail]
  
  have T_sound : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (q : ℕ),
      (orMaskList11 p f 0 obsTable11.toList).getLsbD q = true →
      ∃ r : Fin 64, p r.val obsTable11[r] = true ∧ (f r.val obsTable11[r]).getLsbD q = true := by
    intro p f q hi
    obtain ⟨k, x, hget, hp, hf⟩ := om_sound p f q 0 obsTable11.toList hi
    have hk64 : k < 64 := by
      by_contra hge
      have hnone : obsTable11.toList[k]? = none :=
        List.getElem?_eq_none (by rw [T_len]; omega)
      rw [hnone] at hget
      cases hget
    have hx : x = obsTable11[(⟨k, hk64⟩ : Fin 64)] :=
      Option.some.inj (hget.symm.trans (T_get ⟨k, hk64⟩))
    subst hx
    exact ⟨⟨k, hk64⟩, by simpa using hp, by simpa using hf⟩
  have T_ones : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64),
      orMaskList11 p f 0 obsTable11.toList = BitVec.allOnes 64 → ∀ q : Fin 64,
      ∃ r : Fin 64, p r.val obsTable11[r] = true ∧
        (f r.val obsTable11[r]).getLsbD q.val = true := by
    intro p f h q
    apply T_sound
    rw [h]
    exact ones_bit q
  
  have cP : ∀ (hi : Bool) (i : Fin 64) (bi bj : Bool),
      orMaskList11 (fun r x => (decide (32 ≤ r) == hi) && (x.getLsbD i.val == bi))
        (fun _ x => if bj then x else ~~~x) 0 obsTable11.toList |||
        BitVec.twoPow 64 i.val = BitVec.allOnes 64 := by
    decide +kernel
  have cN : ∀ (b : Bool) (l : Fin 64),
      orMaskList11 (fun r x => x.getLsbD l.val ^^ b ^^ decide (32 ≤ r)) (fun _ x => ~~~x)
        0 obsTable11.toList = BitVec.allOnes 64 := by
    decide +kernel
  have cT1 := obsTable11_cert_triple_not_imp_hi
  have cT2 := obsTable11_cert_triple_and_xor
  have cT3 := obsTable11_cert_triple_and_sep6
  
  have vhi_bit : ∀ k : Fin 64, obsVHi11.getLsbD k.val = decide (32 ≤ k.val) := by
    decide +kernel
  have cC1 : ∀ j : Fin 64,
      obsRowCombAux11 dualRows11[j] 0 obsTable11.toList 0#64 = BitVec.twoPow 64 j.val := by
    decide +kernel
  have cC2 : ∀ j : Fin 64,
      gf2InnerProduct dualRows11[j] (BitVec.allOnes 64) = onesMask11.getLsbD j.val := by
    decide +kernel
  have cC3 : ∀ j : Fin 64, gf2InnerProduct dualRows11[j] obsVHi11 = vHiMask11.getLsbD j.val := by
    decide +kernel
  have dot_ite : ∀ (m a : u64) (b : Bool),
      gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := by
    intro m a b
    cases b
    · simp [gf2Dot_zero_right]
    · simp
  
  
  have swap_step : ∀ A B C D E c1 chi h : Bool,
      (A ^^ (c1 && B) ^^ (chi && C)) = false → (E ^^ c1 ^^ (chi && h)) = false →
      ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
    decide
  
  have swap_list : ∀ (mask : u64) (c1 chi : Bool),
      (∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
      ∀ (d : u64) (r : ℕ) (xs : List u64) (acc : u64),
        r + xs.length = 64 → xs = obsTable11.toList.drop r →
        (gf2InnerProduct mask acc ^^ (c1 && gf2DotAux r d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux r d obsVHi11)) = false →
        (gf2InnerProduct mask (obsRowCombAux11 d r xs acc) ^^
          (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux 64 d obsVHi11)) = false := by
    intro mask c1 chi hrow d r xs
    induction xs generalizing r with
    | nil =>
      intro acc hlen _ hacc
      have hr : r = 64 := hlen
      subst hr
      exact hacc
    | cons x xs ih =>
      intro acc hlen hdrop hacc
      have hr : r < 64 := by
        rw [List.length_cons] at hlen
        omega
      have hx : x = obsTable11[(⟨r, hr⟩ : Fin 64)] := by
        have h0 : (x :: xs)[0]? = some x := rfl
        have hdrop0 : (obsTable11.toList.drop r)[0]? = obsTable11.toList[r]? := by
          rw [List.getElem?_drop, Nat.add_zero]
        rw [hdrop] at h0
        exact Option.some.inj (h0.symm.trans (hdrop0.trans (T_get ⟨r, hr⟩)))
      have hdrop' : xs = obsTable11.toList.drop (r + 1) := by
        have := congrArg List.tail hdrop
        rw [List.tail_drop] at this
        exact this
      have e2 : gf2DotAux (r + 1) d (BitVec.allOnes 64) =
          (gf2DotAux r d (BitVec.allOnes 64) ^^ (d.getLsbD r && true)) := by
        show (gf2DotAux r d (BitVec.allOnes 64) ^^
            (d.getLsbD r && (BitVec.allOnes 64).getLsbD r)) = _
        rw [BitVec.getLsbD_allOnes, decide_eq_true hr]
      have e3 : gf2DotAux (r + 1) d obsVHi11 =
          (gf2DotAux r d obsVHi11 ^^ (d.getLsbD r && decide (32 ≤ r))) := by
        show (gf2DotAux r d obsVHi11 ^^ (d.getLsbD r && obsVHi11.getLsbD r)) = _
        rw [vhi_bit ⟨r, hr⟩]
      have hacc' :
          (gf2InnerProduct mask (acc ^^^ if d.getLsbD r then x else 0#64) ^^
            (c1 && gf2DotAux (r + 1) d (BitVec.allOnes 64)) ^^
            (chi && gf2DotAux (r + 1) d obsVHi11)) = false := by
        rw [e2, e3, gf2Dot_xor_right, dot_ite, hx]
        exact swap_step _ _ _ _ _ _ _ _ hacc (hrow ⟨r, hr⟩)
      have hlen' : r + 1 + xs.length = 64 := by
        rw [List.length_cons] at hlen
        omega
      exact ih (r + 1) (acc ^^^ if d.getLsbD r then x else 0#64) hlen' hdrop' hacc'
  
  have key : ∀ (mask : u64) (c1 chi : Bool),
      (∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
      ∀ j : Fin 64, mask.getLsbD j.val =
        ((c1 && onesMask11.getLsbD j.val) ^^ (chi && vHiMask11.getLsbD j.val)) := by
    intro mask c1 chi hrow j
    have hs := swap_list mask c1 chi hrow dualRows11[j] 0 obsTable11.toList 0#64
      (by rw [Nat.zero_add, T_len]) List.drop_zero.symm
      (by simp only [gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false])
    have hC2 : gf2DotAux 64 dualRows11[j] (BitVec.allOnes 64) = onesMask11.getLsbD j.val :=
      cC2 j
    have hC3 : gf2DotAux 64 dualRows11[j] obsVHi11 = vHiMask11.getLsbD j.val := cC3 j
    rw [cC1 j, hC2, hC3, gf2Dot_unit_right mask j] at hs
    exact xor3 _ _ _ hs
  
  have wt : ∀ (v : u64) (t : Finset (Fin 64)), t.card = 7 → (∀ x ∈ t, v.getLsbD x.val = true) →
      7 ≤ (Finset.univ.filter (fun i : Fin 64 => v.getLsbD i.val = true)).card := by
    intro v t hcard h
    exact hcard ▸ Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hx⟩
  have hOnes : ∀ x ∈ ({2, 5, 6, 7, 9, 11, 14} : Finset (Fin 64)),
      onesMask11.getLsbD x.val = true := by
    decide +kernel
  have hVHi : ∀ x ∈ ({0, 2, 4, 5, 6, 7, 9} : Finset (Fin 64)),
      vHiMask11.getLsbD x.val = true := by
    decide +kernel
  have hBoth : ∀ x ∈ ({0, 4, 10, 13, 15, 19, 20} : Finset (Fin 64)),
      (onesMask11.getLsbD x.val ^^ vHiMask11.getLsbD x.val) = true := by
    decide +kernel
  
  have F12 : ∀ (hi : Bool) (i j : Fin 64) (bi bj : Bool), i ≠ j →
      ∃ r : Fin 64, decide (32 ≤ r.val) = hi ∧
        (obsTable11[r]).getLsbD i.val = bi ∧ (obsTable11[r]).getLsbD j.val = bj := by
    intro hi i j bi bj hij
    have h1 := congrArg (fun v => v.getLsbD j.val) (cP hi i bi bj)
    have htw : (BitVec.twoPow 64 i.val).getLsbD j.val = false := by
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [BitVec.getLsbD_twoPow]
      simp [hv]
    simp only [BitVec.getLsbD_or, htw, Bool.or_false, ones_bit j] at h1
    obtain ⟨r, hp, hf⟩ := T_sound _ _ _ h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨r, hp.1, hp.2, ?_⟩
    cases bj
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf
      exact not_bit _ _ hf
    · simp only [↓reduceIte] at hf
      exact hf
  
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro w j hj
    have h := decorationSeed_xor_mask_setWidth w 1 1 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
    have hm : (16 * 1 + 16 * 1 : u64) = 32#64 := by decide +kernel
    rw [hm] at h
    have hb := congrArg (fun v => v.getLsbD j) h
    have hj5 : j < 0 + 5 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
      Bool.true_and] at hb
    have h32 : ∀ j : Fin 5, (32#64 : u64).getLsbD j.val = false := by decide +kernel
    rw [h32 ⟨j, hj⟩, Bool.xor_false] at hb
    exact hb
  · 
    intro mask c1 chi hcard h
    have hrow : ∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false := by
      intro r
      have := h r
      rw [hT r] at this
      exact this
    have hk := key mask c1 chi hrow
    cases c1 <;> cases chi
    · refine ⟨?_, rfl, rfl⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [hk ⟨i, hi⟩]
      simp
    · exfalso
      have h7 := wt mask {0, 2, 4, 5, 6, 7, 9} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hVHi x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
    · exfalso
      have h7 := wt mask {2, 5, 6, 7, 9, 11, 14} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hOnes x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
    · exfalso
      have h7 := wt mask {0, 4, 10, 13, 15, 19, 20} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hBoth x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
  · 
    intro i j bi bj hij
    obtain ⟨r, h0, h1, h2⟩ := F12 false i j bi bj hij
    have hr : r.val < 32 := by
      have := of_decide_eq_false h0
      omega
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 1 (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (decorationObs 1 1 (BitVec.ofNat 64 r.val)).getLsbD j.val = bj
    rw [show BitVec.ofNat 64 r.val = seed64 r by simp [seed64, hr], hT]
    exact ⟨h1, h2⟩
  · 
    intro i j bi bj hij
    obtain ⟨r, h0, h1, h2⟩ := F12 true i j bi bj hij
    have hr : 32 ≤ r.val := of_decide_eq_true h0
    refine ⟨⟨r.val - 32, by omega⟩, ?_⟩
    show (decorationObs 1 1 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD i.val
        = bi ∧
      (decorationObs 1 1 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD j.val = bj
    rw [show BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r by
      simp [seed64, show ¬ r.val < 32 by omega], hT]
    exact ⟨h1, h2⟩
  · 
    intro b l i
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cN b l) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hp, not_bit _ _ hf⟩
  · 
    intro c d i
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cT1 c d) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hp, not_bit _ _ hf⟩
  · 
    intro i p q hpq
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cT2 p q hpq) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hf, bne_iff_ne.mp hp⟩
  · 
    intro i p q
    cases hm : (orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
        0 obsTable11.toList).getLsbD q.val with
    | true =>
      left
      obtain ⟨r, hp, hf⟩ := T_sound _ _ _ hm
      simp only [Bool.and_eq_true] at hp
      refine ⟨r, ?_⟩
      rw [hT r]
      exact ⟨hp.1, hp.2, hf⟩
    | false =>
      right
      intro t
      rw [hS t]
      rintro ⟨h1, h2, h3⟩
      have hc := om_complete (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
        q.val sep6Obs11.toList 0 t.val sep6Obs11[t] (S_get t)
        (show (sep6Obs11[t].getLsbD i.val && sep6Obs11[t].getLsbD p.val) = true by rw [h1, h2]; rfl)
        h3
      have h3' := congrArg (fun v => v.getLsbD q.val) (cT3 i p)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hc, hm] at h3'
      simp at h3'
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/obsTable11_cert_triple_and_sep6/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/obsTable11_cert_triple_and_sep6/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Closed literal-table certificate, verified true on all 4096 (i,p) pairs by scratch/check_sep6.py against the parent scaffold's tables; prove it as a standalone top-level theorem by decide +kernel (already closed this way in the parent's probe_children.lean), never inside a have. Fallbacks in blueprint s1: set_option maxHeartbeats 0 in, then batching i into four 16-blocks.
```

## 7. Established Findings
- **Your own**: `nodes/obsTable11_cert_triple_and_sep6/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/obsTable11_cert_triple_and_sep6/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) : False
theorem card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
    (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
    (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
    (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val)
    (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
    (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
    (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
    (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
    (h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
    False
theorem card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) :
    c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    ∃ J : Finset (Fin D), J.card = 56 ∧
      (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
theorem gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, U w j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
    (isXor : Bool) (f f' : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f w = U w j))
    (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f' w = U w j))
    (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
    (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
    ∃ α : Fin D, α ∉ K ∧
      ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val)))
theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
      (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
       ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val)))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=submit --node_id=obsTable11_cert_triple_and_sep6 --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/obsTable11_cert_triple_and_sep6/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=obsTable11_cert_triple_and_sep6 --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

