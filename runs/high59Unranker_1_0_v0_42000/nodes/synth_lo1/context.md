# Mathematical Context Briefing for Subgoal: `synth_lo1`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000
```

## 2. Active Target Goal
- **Node ID**: `synth_lo1`
- **Target Lean Declaration**:
```lean
theorem synth_lo1 {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1300
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600`
- **Parent Blueprint**: If `nodes/synth_lo3/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000 :=
by
  intro htri
  
  have hbridge : ∀ {n m : ℕ} (d : Gf2Circuit n m), ∃ c : LUTCircuit n m,
      c.eval affineLUTInterp = d.eval gf2Interp ∧ c.program.cost affineLUTCost ≤ d.size := by
    intro n m d
    have heval : ∀ {g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool),
        (gf2ToLUTProgram p).eval affineLUTInterp x = p.eval gf2Interp x := by
      intro g p x
      induction p with
      | empty => rfl
      | gate p line ih =>
        obtain ⟨op, wires⟩ := line
        simp only [gf2ToLUTProgram]
        rw [Program.eval.eq_2, Program.eval.eq_2, ih]
        rfl
    have hcost : ∀ {g : ℕ} (p : Program gf2Sig n g),
        (gf2ToLUTProgram p).cost affineLUTCost = g := by
      intro g p
      induction p with
      | empty => rfl
      | gate p line ih =>
        obtain ⟨op, wires⟩ := line
        simp only [gf2ToLUTProgram]
        rw [Program.cost_gate, ih]
        rfl
    refine ⟨⟨gf2ToLUTProgram d.program, d.outputs⟩, ?_, (hcost d.program).le⟩
    funext x
    simp only [Circuit.eval, Program.trace, heval]
  
  have hdecode : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      obsOf (inputWires [2 ^ 57, 2] o g) = o ∧
        cosetOf (inputWires [2 ^ 57, 2] o g) = guessCoset g ∧
        selOf (inputWires [2 ^ 57, 2] o g) = guessSel g := by
    intro o g
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [obsOf, BitVec.getLsbD_ofFnLE, hi, dite_true]
      exact inputWires_castAdd [2 ^ 57, 2] o g ⟨i, hi⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [cosetOf, BitVec.getLsbD_ofFnLE, hi, dite_true]
      exact inputWires_guessCoset o g _
    · exact inputWires_guessSel o g _
  
  
  have hrep : ∀ (c : BitVec 57) (i : ℕ), i < 59 → (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
    intro c i hi
    simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show ¬ 25 ≤ i by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp
        · simp; decide
      · have h3 : Nat.testBit 3 (i - 23) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]
  
  have hlow5 : ∀ (o : u64) (x : BitVec 59) (i : ℕ), i < 5 →
      (worldOf o x).getLsbD i = (o.getLsbD i ^^ decide (i = 4)) := by
    have h16bits : ∀ i, i < 5 → Nat.testBit 16 i = decide (i = 4) := by decide
    intro o x i hi
    simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_xor, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, h16bits i hi, hi,
      show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.false_or]
  
  have hcand : ∀ (o : u64) (c : BitVec 57) (δ : BitVec 2),
      worldOf o (candidate c δ) = worldOf o (cosetRep c) ^^^ v0World δ := by
    intro o c δ
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [worldOf, candidate, v0World, v0Target, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · simp [h5, show i < 28 by omega, show i < 58 by omega]
    · by_cases h28 : i < 28
      · simp [h5, h28, show i < 58 by omega, show i - 5 < 59 by omega,
          show i - 5 < 23 by omega, show i - 5 < 53 by omega]
      · by_cases h58 : i < 58
        · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
            show i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
            show i - 5 < 64 by omega, show i - 28 < 59 by omega, show i - 28 < 64 by omega]
        · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
            show ¬ i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
            show i - 5 - 53 = i - 58 by omega, show i - 5 < 64 by omega,
            show i - 28 < 59 by omega, show i - 28 < 64 by omega, show i - 58 < 59 by omega,
            show i - 58 < 64 by omega]
  
  have hpin : ∀ (o : u64) (c : BitVec 57),
      (worldOf o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
    have hk28 : kSilver.getLsbD 28 = true := by decide
    have hk29 : kSilver.getLsbD 29 = true := by decide
    intro o c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [worldOf, cosetRep, hk28]
    · simp [worldOf, cosetRep, hk29]
  
  have hJrun : ∀ lo hi : u64, (nextLongJ.run (lo, hi)).1 =
      ((((xoroOut lo hi) >>> 32).truncate 32).signExtend 64 <<< 32) +
        (((xoroOut (rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21))
          (rotl (hi ^^^ lo) 28)) >>> 32).truncate 32).signExtend 64 :=
    fun _ _ => rfl
  
  have hdec : ∀ w : u64,
      decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w := by
    intro w
    have hmult : ∀ s0 : u64 × u64, (do
            let a := (← nextLongJ) ||| 1
            let b := (← nextLongJ) ||| 1
            return (a, b)).run' s0 =
          ((nextLongJ.run s0).1 ||| 1, (nextLongJ.run (nextLongJ.run s0).2).1 ||| 1) :=
      fun _ => rfl
    unfold decorationSeed
    rw [hmult]
    simp
  have h16 : ∀ y : u64, (16 : u64) * y = y <<< 4 := by
    intro y
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    rfl
  
  have hfast : ∀ (o : u64) (c : BitVec 57) (t : Bool), fastTwoOfFour o c t = twoOfFour o c t := by
    have hpick : ∀ (p : BitVec 2 → Bool) (t : Bool), pick p t = pick3 (p 1) (p 2) (p 3) t := by
      intro p t
      unfold pick3 pick
      rw [List.filter_congr (q := fun δ => if δ = 1 then p 1 else if δ = 2 then p 2 else p 3)]
      intro δ hδ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl <;> simp
    
    have hJbits : ∀ r1 r2 : u64,
        (((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
            ((r2 >>> 32).truncate 32).signExtend 64) ||| 1).extractLsb' 1 59 =
          (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++
            r2.extractLsb' 33 31 := by
      intro r1 r2
      have hor : ∀ J : u64, (J ||| 1).extractLsb' 1 59 = J.extractLsb' 1 59 := by
        intro J
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [BitVec.getLsbD_or, hi]
      rw [hor]
      apply BitVec.eq_of_toNat_eq
      have h1 := r1.isLt
      have h2 := r2.isLt
      have h63 : (r2.getLsbD 63).toNat = r2.toNat / 2 ^ 63 % 2 := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (r2.toNat / 2 ^ 63) with h | h <;> rw [h] <;> rfl
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofBool,
        h63, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      split_ifs <;> simp_all <;> omega
    
    have hsplit : ∀ (B o : u64) (x : BitVec 59), B.getLsbD 0 = true →
        (B <<< 4 ^^^ worldOf o x == o) = (B.extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59) := by
      intro B o x hB0
      have hW : ∀ i, i < 64 → (worldOf o x).getLsbD i =
          if i < 5 then (o.getLsbD i ^^ decide (i = 4)) else x.getLsbD (i - 5) := by
        intro i hi
        by_cases h5 : i < 5
        · simp only [h5, ↓reduceIte]
          exact hlow5 o x i h5
        · simp only [h5, ↓reduceIte]
          simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth, hi, h5, show i - 5 < 64 by omega, decide_true,
            decide_false, Bool.true_and, Bool.not_false, Bool.false_and, Bool.or_false]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have hb := congrArg (fun v : u64 => v.getLsbD (5 + j)) h
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW (5 + j) (by omega),
          show ¬ 5 + j < 5 by omega, show 5 + j < 64 by omega, show ¬ 5 + j < 4 by omega,
          show 5 + j - 4 = 1 + j by omega, show 5 + j - 5 = j by omega, decide_true,
          decide_false, Bool.not_false, Bool.true_and, ite_false] at hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
        rw [← hb]
        generalize B.getLsbD (1 + j) = a
        generalize x.getLsbD j = b
        cases a <;> cases b <;> rfl
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW i hi, hi, decide_true,
          Bool.true_and]
        by_cases h4 : i < 4
        · simp [h4, show i < 5 by omega, show i ≠ 4 by omega]
        · by_cases h5 : i < 5
          · have hi4 : i = 4 := by omega
            subst hi4
            rw [show B.getLsbD (4 - 4) = true from hB0]
            simp
          · have hb := congrArg (fun v : BitVec 59 => v.getLsbD (i - 5)) h
            simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, show i - 5 < 59 by omega,
              decide_true, Bool.true_and, show 1 + (i - 5) = i - 4 by omega,
              show 5 + (i - 5) = i by omega] at hb
            simp only [h4, h5, decide_false, Bool.not_false, Bool.true_and, ite_false, hb]
            generalize x.getLsbD (i - 5) = a
            generalize o.getLsbD i = b
            cases a <;> cases b <;> rfl
    
    have hcons : ∀ (o : u64) (x : BitVec 59), consistent o x =
        (multHi59 (mix64 (worldOf o x ^^^ kSilver)) (mix64 ((worldOf o x ^^^ kSilver) + kGolden))
          == x ^^^ o.extractLsb' 5 59) := by
      intro o x
      rw [consistent, hdec, h16]
      change (((nextLongJ.run (mix64 (worldOf o x ^^^ kSilver),
          mix64 ((worldOf o x ^^^ kSilver) + kGolden))).1 ||| 1) <<< 4 ^^^ worldOf o x == o) = _
      rw [hJrun, hsplit _ o x (by simp), hJbits]
      rfl
    
    have hmatch : ∀ (o : u64) (c : BitVec 57) (δ : BitVec 2),
        matchBit o c δ = consistent o (candidate c δ) := by
      intro o c δ
      rw [hcons, hcand, BitVec.xor_assoc (worldOf o (cosetRep c)) (v0World δ) kSilver,
        BitVec.xor_comm (v0World δ) kSilver, ← BitVec.xor_assoc]
      rfl
    intro o c t
    unfold fastTwoOfFour twoOfFour
    rw [hpick]
    simp only [hmatch]
  
  have hsynth : Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000 := by
    
    have hin : ∀ k : Fin nIn, (fun x : Fin nIn → Bool => x k) ∈ inputs nIn ∪ constBits nIn :=
      fun k => Or.inl ⟨k, rfl⟩
    have htrue : (fun _ : Fin nIn → Bool => true) ∈ inputs nIn ∪ constBits nIn :=
      Or.inr (Or.inr rfl)
    have hwb : ∀ {w : ℕ} (W : (Fin nIn → Bool) → BitVec w) (S : Set ((Fin nIn → Bool) → Bool)),
        (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
      rintro w W S h _ ⟨i, rfl⟩
      exact h i
    
    have hobs : ∀ (i : ℕ) (hi : i < 64),
        (fun x => (obsOf x).getLsbD i) = fun x => x (Fin.castAdd _ ⟨i, hi⟩) := by
      intro i hi
      funext x
      simp [obsOf, hi]
    have hcos : ∀ (j : ℕ) (hj : j < 57),
        (fun x => (cosetOf x).getLsbD j) = fun x => x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
          (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm ⟨j, hj⟩))) := by
      intro j hj
      funext x
      simp [cosetOf, hj]
    have hR : ∀ i : Fin 59,
        (fun x => (cosetRep (cosetOf x)).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
      intro i
      have hfun : (fun x => (cosetRep (cosetOf x)).getLsbD i) = fun x =>
          if (i : ℕ) < 23 then (cosetOf x).getLsbD i
          else if (i : ℕ) < 25 then true else (cosetOf x).getLsbD (i - 2) := by
        funext x
        exact hrep _ _ i.isLt
      rw [hfun]
      by_cases h23 : (i : ℕ) < 23
      · simp only [h23, ite_true]
        rw [hcos i (by omega)]
        exact hin _
      · by_cases h25 : (i : ℕ) < 25
        · simp only [h23, h25, ite_true, ite_false]
          exact htrue
        · simp only [h23, h25, ite_false]
          rw [hcos (i - 2) (by omega)]
          exact hin _
    have hE : ∀ j : Fin 59,
        (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) ∈ inputs nIn ∪ constBits nIn := by
      intro j
      have hfun : (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) =
          fun x => (obsOf x).getLsbD (5 + j) := by
        funext x
        simp [j.isLt]
      rw [hfun, hobs (5 + j) (by omega)]
      exact hin _
    
    have hraw : ∀ i : Fin 64, (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
      intro i
      by_cases h5 : (i : ℕ) < 5
      · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
            ((obsOf x).setWidth 5).setWidth 64).getLsbD i) = fun x => (obsOf x).getLsbD i := by
          funext x
          simp [h5]
        rw [hfun, hobs i i.isLt]
        exact hin _
      · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
            ((obsOf x).setWidth 5).setWidth 64).getLsbD i) =
              fun x => (cosetRep (cosetOf x)).getLsbD (⟨i - 5, by omega⟩ : Fin 59) := by
          funext x
          simp [BitVec.getLsbD_setWidth, h5, show (i : ℕ) - 5 < 59 by omega]
        rw [hfun]
        exact hR _
    
    have step : ∀ {S S' T : Set ((Fin nIn → Bool) → Bool)} {a b : ℕ},
        Synthesis gf2Interp (inputs nIn) S a → Synthesis gf2Interp S' T b →
        S' ⊆ inputs nIn ∪ S → Synthesis gf2Interp (inputs nIn) (S ∪ T) (a + b) :=
      fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
    
    have c0 : Synthesis gf2Interp (inputs nIn) (constBits nIn) 2 := by
      have h1 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const false)
        (fun i => i.elim0) (fun i => i.elim0)
      have h2 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const true)
        (fun i => i.elim0) (fun i => i.elim0)
      refine (Synthesis.union h1 h2).mono subset_rfl ?_ le_rfl
      rintro f (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    
    have hX0 : Synthesis gf2Interp
        (wordBits (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64) ∪ constBits nIn)
        (wordBits fun x => x0Of (obsOf x) (cosetOf x)) 64 := by
      refine (synth_xorConstWord (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64) (kSilver ^^^ 16#64)).mono subset_rfl ?_ le_rfl
      have hword : ∀ (Y o : u64),
          ((Y <<< 5) ||| ((o ^^^ 16).setWidth 5).setWidth 64) ^^^ kSilver =
            ((Y <<< 5) ||| (o.setWidth 5).setWidth 64) ^^^ (kSilver ^^^ 16#64) := by
        intro Y o
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, hi, decide_true,
          Bool.true_and]
        by_cases h5 : i < 5
        · simp only [h5, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
            Bool.true_and]
          generalize o.getLsbD i = a
          generalize kSilver.getLsbD i = b
          generalize Nat.testBit 16 i = c
          cases a <;> cases b <;> cases c <;> rfl
        · have h16 : Nat.testBit 16 i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [h5, h16]
      rintro _ ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      funext x
      simp only [x0Of, worldOf]
      rw [hword]
    have c1 := step c0 hX0 (Set.union_subset (hwb _ _ hraw) Set.subset_union_right)
    
    have c2 := step c1 (synth_lo3 fun x => x0Of (obsOf x) (cosetOf x))
      (Set.union_subset (fun f hf => Or.inr (Or.inr hf)) (fun f hf => Or.inr (Or.inl hf)))
    have c3 := step c2 (synth_hi3 (fun x => x0Of (obsOf x) (cosetOf x))
        (fun x => hpin (obsOf x) (cosetOf x)))
      (Set.union_subset (fun f hf => Or.inr (Or.inl (Or.inr hf)))
        (fun f hf => Or.inr (Or.inl (Or.inl hf))))
    
    have c4 := step c3 (synth_xorWord (fun x => cosetRep (cosetOf x))
        (fun x => (obsOf x).extractLsb' 5 59)) (fun f hf => by
      have hRE : f ∈ inputs nIn ∪ constBits nIn :=
        hf.elim (fun h => hwb _ _ hR h) (fun h => hwb _ _ hE h)
      simp only [Set.mem_union] at hRE ⊢
      rcases hRE with h | h <;> simp only [h, or_true, true_or])
    
    have hT : ∀ δ : BitVec 2, Synthesis gf2Interp
        (wordBits (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) ∪ constBits nIn)
        (wordBits fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) 59 := by
      intro δ
      refine (synth_xorConstWord
        (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) (v0Target δ)).mono
          subset_rfl ?_ le_rfl
      rintro _ ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      funext x
      simp only [candidate, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm,
        Bool.xor_left_comm]
    
    have c5 := step c4 (hT 1) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    have c6 := step c5 (hT 2) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    have c7 := step c6 (hT 3) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    
    have hM : ∀ δ : BitVec 2, Synthesis gf2Interp
        (wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ)) ∪
          wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ∪
          wordBits (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) ∪
          constBits nIn)
        {fun x => matchBit (obsOf x) (cosetOf x) δ} 2150 := fun δ =>
      synth_matchBit (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ))
        (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden))
        (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59)
    have c8 := step c7 (hM 1) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    have c9 := step c8 (hM 2) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    have c10 := step c9 (hM 3) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    
    have c11 := step c10 (synth_pickOut cosetOf (fun x => matchBit (obsOf x) (cosetOf x) 1)
        (fun x => matchBit (obsOf x) (cosetOf x) 2) (fun x => matchBit (obsOf x) (cosetOf x) 3)
        selOf) (by
          have hC : wordBits cosetOf ⊆ inputs nIn ∪ constBits nIn :=
            hwb _ _ fun i => by rw [hcos i i.isLt]; exact hin _
          intro f hf
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
          rcases hf with ((rfl | rfl | rfl | rfl) | hf) | hf
          · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨_, rfl⟩
          · rcases hC hf with h | h
            · exact Or.inl h
            · simp only [Set.mem_union, h, or_true, true_or]
          · simp only [Set.mem_union, hf, or_true, true_or])
    
    exact c11.mono subset_rfl (fun f hf => Or.inr hf) (by norm_num)
  
  obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
    (f := fun (j : Fin 59) (x : Fin nIn → Bool) =>
      (fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)).getLsbD j) hsynth
  obtain ⟨c, hc, hcost⟩ := hbridge d
  have hspec : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      BitVec.ofFnLE (c.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
        twoOfFour o (guessCoset g) (guessSel g) := by
    intro o g
    obtain ⟨hO, hC, hS⟩ := hdecode o g
    rw [hc, hd]
    simp only [hO, hC, hS, hfast]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  
  
  have hsurj : ∀ T : BitVec 59, ∃ (c : BitVec 57) (δ : BitVec 2), candidate c δ = T := by
    intro T
    refine ⟨(((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)).setWidth 23).setWidth 57 |||
        (((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)) >>> 25).setWidth 57 <<< 23)),
      T.extractLsb' 23 2 ^^^ 3#2, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [candidate, BitVec.getLsbD_xor, hrep _ i hi]
    by_cases h23 : i < 23
    · simp only [h23, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, show i < 57 by omega, decide_true,
        Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      generalize T.getLsbD i = a
      generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
      cases a <;> cases b <;> rfl
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp [v0Target]
        · simp [v0Target]
      · simp only [h23, h25, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
          show i - 2 < 57 by omega, show ¬ i - 2 < 23 by omega, show i - 2 - 23 < 57 by omega,
          show 25 + (i - 2 - 23) = i by omega, decide_true, decide_false, Bool.true_and,
          Bool.not_false, Bool.false_and, Bool.false_or]
        generalize T.getLsbD i = a
        generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
        cases a <;> cases b <;> rfl
  
  have hworld : ∀ w : u64, worldOf (decorationSeed w 1 0) (w.extractLsb' 5 59) = w := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h5 : i < 5
    · rw [hlow5 _ _ i h5, hdec, h16]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h4 : i < 4
      · simp [h4, show i ≠ 4 by omega]
      · have hi4 : i = 4 := by omega
        subst hi4
        simp
    · simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb', hi, h5, show i - 5 < 64 by omega, show i - 5 < 59 by omega,
        show 5 + (i - 5) = i by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
        Bool.false_and, Bool.or_false]
  
  have hpc : ∀ (p : BitVec 2 → Bool) (δ : BitVec 2), p δ = true →
      (([0, 1, 2, 3] : List (BitVec 2)).filter p).length ≤ 2 → ∃ t : Bool, pick p t = δ := by
    intro p δ hδ hlen
    have h4 : ∀ δ : BitVec 2, δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by decide
    simp only [pick, Bool.exists_bool]
    rcases h4 δ with rfl | rfl | rfl | rfl <;>
    cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    simp_all [List.filter]
  
  have hguess : ∀ (c : BitVec 57) (t : Bool),
      ∃ g : Fin [2 ^ 57, 2].prod, guessCoset g = c ∧ guessSel g = t := by
    intro c t
    have hc := c.isLt
    refine ⟨⟨2 * c.toNat + t.toNat, ?_⟩, ?_, ?_⟩
    · cases t <;> simp [List.prod] <;> omega
    · apply BitVec.eq_of_toNat_eq
      cases t <;> simp [guessCoset] <;> omega
    · cases t <;> simp [guessSel]
  refine ⟨[2 ^ 57, 2], c, by simp [List.prod], by simp [List.prod], hcost.trans hsize,
    fun w => ?_⟩
  obtain ⟨c', δ, hcδ⟩ := hsurj (w.extractLsb' 5 59)
  have hδ : consistent (decorationSeed w 1 0) (candidate c' δ) = true := by
    rw [consistent, hcδ, hworld]
    exact beq_self_eq_true _
  obtain ⟨t, ht⟩ := hpc _ δ hδ (htri _ c')
  obtain ⟨g, hg1, hg2⟩ := hguess c' t
  exact ⟨g, by rw [hspec, hg1, hg2, twoOfFour, ht, hcδ]⟩

theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600 :=
by
  
  have mul_append_split : ∀ {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)),
      (H ++ Lo) * K =
        (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++
          ((0#m ++ Lo) * K).extractLsb' 0 s := by
    intro m s H Lo K
    apply BitVec.eq_of_toNat_eq
    have hl := Lo.isLt
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    simp only [BitVec.toNat_mul, BitVec.toNat_append, BitVec.toNat_add, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ hpos),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    set h := H.toNat
    set l := Lo.toNat
    set k := K.toNat
    have hdm := Nat.div_add_mod (l * k) (2 ^ s)
    set q := l * k / 2 ^ s
    set r := l * k % 2 ^ s
    have hr : r < 2 ^ s := Nat.mod_lt _ hpos
    have hpow : 2 ^ (m + s) = 2 ^ s * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have ha : l * k % (2 ^ s * 2 ^ m) % 2 ^ s = r := Nat.mod_mul_right_mod _ _ _
    have hb : l * k % (2 ^ s * 2 ^ m) / 2 ^ s = q % 2 ^ m := Nat.mod_mul_right_div_self _ _ _
    rw [ha, hb]
    have hd : (h * 2 ^ s + l) * k = r + 2 ^ s * (q + h * k) := by
      rw [add_mul, ← hdm]; ring
    rw [hd, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hc : (q % 2 ^ m + h * (k % 2 ^ m) % 2 ^ m) % 2 ^ m = (q + h * k) % 2 ^ m := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod]
    rw [Nat.mod_mod, hc]
    ring
  
  have xorShr30_v0World_split : ∀ (x0 : u64) (δ : BitVec 2),
      ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
        ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
          (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58 := by
    intro x0 δ
    have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
    have hx : ∀ j, 64 ≤ j → x0.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge x0 j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h58 : i < 58
    · simp only [h58, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h28 : i < 28
      · simp [h28, show 30 + i < 58 by omega, show 30 + i < 64 by omega,
          hδ (30 + i - 28) (by omega)]
      · by_cases h30 : i < 30
        · by_cases h29 : i = 28
          · subst h29
            simp
            cases δ[0] <;> cases x0[58] <;> rfl
          · have : i = 29 := by omega
            subst this
            simp
            cases δ[1] <;> cases x0[59] <;> rfl
        · by_cases h34 : 30 + i < 64
          · simp [h28, show ¬ 30 + i < 58 by omega, h34, h58,
              show i - 28 < 64 by omega, show 30 + i - 28 < 64 by omega,
              show 30 + i - 58 < 64 by omega, hδ (i - 28) (by omega),
              hδ (30 + i - 28) (by omega), hδ (30 + i - 58) (by omega)]
          · simp [h28, h34, h58, show i - 28 < 64 by omega, hδ (i - 28) (by omega)]
    · simp only [h58, decide_false, Bool.false_and, ↓reduceIte]
      simp [show ¬ 30 + i < 64 by omega, show ¬ i < 28 by omega, hδ (i - 28) (by omega),
        hx (30 + i) (by omega),
        show i - 28 < 64 by omega, show i - 58 < 64 by omega, show i - 58 < 6 by omega,
        show 58 + (i - 58) = i by omega]
  
  have xorShr27_append_split : ∀ (bTop : BitVec 6) (bLow : u64),
      (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
        (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
          (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31 := by
    intro bTop bLow
    have hT : ∀ j, 6 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h31 : i < 31
    · simp [h31, show i < 58 by omega, show 27 + i < 58 by omega, show 27 + i < 64 by omega]
    · by_cases h37 : i < 37
      · simp [h31, h37, show i < 58 by omega, show ¬ 27 + i < 58 by omega,
          show 27 + i < 64 by omega, show i - 31 < 6 by omega,
          show 27 + i - 58 = i - 31 by omega, show 27 + i - 58 < 6 by omega,
          show 31 + (i - 31) = i by omega]
      · by_cases h58 : i < 58
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
            show i - 31 < 27 by omega, show i - 31 < 33 by omega, hT (27 + i - 58) (by omega)]
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show ¬ i - 31 - 6 < 21 by omega, show ¬ i - 31 < 27 by omega,
            show i - 31 - 6 - 21 = i - 58 by omega, show i - 58 < 6 by omega,
            show i - 31 < 33 by omega, show i - 58 < 64 by omega, hT (27 + i - 58) (by omega)]
  
  have hC6 : ∀ (x0 : u64) (δ : BitVec 2),
      mix64 (x0 ^^^ v0World δ) =
        (let a0 : u64 := x0 ^^^ (x0 >>> 30)
         let bLow : u64 := (0#6 ++ a0.extractLsb' 0 58) * kMix1
         let P2 : u64 := (0#33 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31) * kMix2
         let bTop : BitVec 6 :=
           bLow.extractLsb' 58 6 + (a0.extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
         let cTop : BitVec 33 :=
           bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)
         let d : u64 := (P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31
         d ^^^ (d >>> 31)) := by
    intro x0 δ
    simp only [mix64]
    rw [xorShr30_v0World_split x0 δ, mul_append_split (m := 6) (s := 58) _ _ kMix1,
      xorShr27_append_split, mul_append_split (m := 33) (s := 31) _ _ kMix2]
  
  have hK1 : shiftSum (1#64) 0 [11, 16, 18, 24, 29, 32, 43, 46] -
      shiftSum (1#64) 3 [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] = kMix1 := by decide
  have hK2 : shiftSum (1#64) 9 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] -
      shiftSum (1#64) 0 [2, 4, 20, 24, 32, 34, 38, 54] = kMix2 := by decide
  
  obtain ⟨A0, hA0⟩ : ∃ A0 : (Fin n → Bool) → u64, A0 = fun x => X0 x ^^^ (X0 x >>> 30) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : (Fin n → Bool) → u64,
      M1 = fun x => (0#6 ++ (A0 x).extractLsb' 0 58 : u64) := ⟨_, rfl⟩
  obtain ⟨BLow, hBLow⟩ : ∃ B : (Fin n → Bool) → u64, B = fun x => M1 x * kMix1 := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ C : (Fin n → Bool) → u64, C = fun x => BLow x ^^^ (BLow x >>> 27) :=
    ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : (Fin n → Bool) → u64,
      M = fun x => (0#33 ++ (CB x).extractLsb' 0 31 : u64) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : (Fin n → Bool) → u64, P = fun x => M2 x * kMix2 := ⟨_, rfl⟩
  
  have hbit : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (F : (Fin n → Bool) → Bool) (j : ℕ),
      (∀ x, F x = (W x).getLsbD j) → F ∈ wordBits W ∪ constBits n := by
    intro w W F j hF
    have hF' : F = fun x => (W x).getLsbD j := funext hF
    subst hF'
    by_cases hj : j < w
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · refine Or.inr (Or.inl ?_)
      funext x
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hfalse : ∀ F : (Fin n → Bool) → Bool, (∀ x, F x = false) → F ∈ constBits n :=
    fun F hF => Or.inl (funext hF)
  have hwb : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (S : Set ((Fin n → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i
  
  have step : ∀ {S S' T : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) S a → Synthesis gf2Interp S' T b →
      S' ⊆ (wordBits X0 ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  
  have hsh30 : wordBits (fun x => X0 x >>> 30) ⊆ wordBits X0 ∪ constBits n :=
    hwb _ _ fun i => hbit X0 _ (30 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset Set.subset_union_left hsh30) subset_rfl le_rfl
  
  have hM1src : wordBits M1 ⊆ wordBits A0 ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 58
      · exact hbit A0 _ i fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m1 := synth_mulConst M1 kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
    [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] hK1
  rw [← hBLow] at m1
  have c2 := step c1 m1 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM1src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  
  have hsh27 : wordBits (fun x => BLow x >>> 27) ⊆ wordBits BLow ∪ constBits n :=
    hwb _ _ fun i => hbit BLow _ (27 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := step c2 x3 (fun f hf => by
    rcases hf with hf | hf
    · simp only [Set.mem_union, hf, true_or, or_true]
    · rcases hsh27 hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true])
  
  have hM2src : wordBits M2 ⊆ wordBits CB ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 31
      · exact hbit CB _ i fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m2 := synth_mulConst M2 kMix2 9 0 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63]
    [2, 4, 20, 24, 32, 34, 38, 54] hK2
  rw [← hP2] at m2
  have c4 := step c3 m2 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM2src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  
  have c5 := step c4 (synth_lo1 A0 BLow P2 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c6 := step c5 (synth_lo1 A0 BLow P2 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c7 := step c6 (synth_lo1 A0 BLow P2 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  
  refine c7.mono subset_rfl ?_ (by norm_num [shiftSumCost])
  subst hP2 hM2 hCB hBLow hM1 hA0
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · refine Or.inl (Or.inl (Or.inr ⟨i, ?_⟩))
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 1)).symm
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 2)).symm
  · refine Or.inr ⟨i, ?_⟩
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 3)).symm
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/synth_lo1/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/synth_lo1/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Blueprint written: the target body is a 7-step straight-line word program (xorConst 6, mulConst w=6 via 1-2^3 = 36, adc 30, xor 6, mulConst w=33 via the verified chain hK4 = 918, adc 165, xorshift 64; total 1225 <= 1300), assembled with Synthesis.comp from existing nodes synth_xorConstWord, synth_xorWord (proved) and synth_mulConst, synth_adc (live, verbatim statements). Constant equations hK3/hK4, bit-source tables and costs are numerically verified in scratch/check_lo1.py; no new lemma is introduced.
```

## 7. Established Findings
- **Your own**: `nodes/synth_lo1/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/synth_lo1/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w)
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w)
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/high59Unranker_1_0_v0_42000 --action=submit --node_id=synth_lo1 --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/high59Unranker_1_0_v0_42000/nodes/synth_lo1/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/high59Unranker_1_0_v0_42000 --action=replan --node_id=synth_lo1 --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

