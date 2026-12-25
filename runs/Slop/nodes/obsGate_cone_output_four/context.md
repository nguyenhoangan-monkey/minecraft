# Mathematical Context Briefing for Subgoal: `obsGate_cone_output_four`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `obsGate_cone_output_four`
- **Target Lean Declaration**:
```lean
theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0))`
- **Parent Blueprint**: If `nodes/obsOnly_gate_bounds/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  have hufast : ConcreteUFast u64 3 N 64 R.reconstruct :=
    circuitDecoder_bitVec_iff.mp hdec
  have hgf2 : Gf2Fast u64 3 N 64 R.reconstruct :=
    concreteUFast_to_gf2Fast 3 N 64 R.reconstruct hufast
  obtain ⟨rs, hrs, c, hsize, heval⟩ := hgf2
  have hpos : 0 < rs.prod := by
    have hlt := (R.witness 0).isLt
    omega
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 0) rs c := by
    intro w
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps (decorationObs 1 0) := decorationSeed_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hsplit⟩ :=
    obsOnly_gate_bounds (decorationObs 1 0) hobs rs hpos hprod_le c hsize hinv
  rcases hsplit with ⟨hcard58, hreg⟩ | ⟨hobsSet, hguessCard, hmixCard, hGmix, hGconst, hGobs, hGguess⟩
  · have hrs58 : rs.prod = 2 ^ 58 := by
      rw [hcard58] at hcap
      omega
    obtain ⟨hw58, hbij⟩ := digitBits_pow_two_bijective rs 58 hrs58
    exact mixed_regime_card58_impossible (decorationObs 1 0) hobs rs hrs58 hw58 hbij
      c hsize hinv hinj hnonconst hcard58 hreg
  · have hsize3 : c.size = 3 := by
      have hle_univ : (G_mix c).card ≤ (Finset.univ : Finset (Fin c.size)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [hGmix, Finset.card_univ, Fintype.card_fin] at hle_univ
      omega
    have hSguess_input : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
        c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
      intro k hk
      have hmem := (Finset.mem_filter.mp hk).2
      cases hok : c.outputs k with
      | gate r =>
        exfalso
        have hr : r ∈ G_guess c := by
          rw [G_guess, Finset.mem_filter]
          rw [hok] at hmem
          exact ⟨Finset.mem_univ r, hmem⟩
        have hempty : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
        rw [hempty] at hr
        exact Finset.notMem_empty r hr
      | input idx =>
        have hwg : wireUsesGuess c (Cslib.Circuits.Wire.input idx) := by
          rw [← hok]; exact hmem.2
        obtain ⟨i, hi, hge⟩ := hwg
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
        subst hi
        refine ⟨⟨i.val - 64, by omega⟩, ?_⟩
        congr 1
        apply Fin.ext
        simp [Fin.natAdd]
        omega
    have hJcard : (guessInIndices c).card = 57 := by
      rw [← hguessCard]
      symm
      refine Finset.card_bij
        (fun k hk => (hSguess_input k hk).choose) ?_ ?_ ?_
      · intro k hk
        rw [guessInIndices, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, k, (hSguess_input k hk).choose_spec⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (hSguess_input k₁ hk₁).choose_spec
        have h2 := (hSguess_input k₂ hk₂).choose_spec
        apply hinj
        rw [h1, h2, heq]
      · intro j hj
        rw [guessInIndices, Finset.mem_filter] at hj
        obtain ⟨_, k, hk⟩ := hj
        have hkS : k ∈ S_guess c := by
          rw [S_guess, Finset.mem_filter]
          refine ⟨Finset.mem_univ k, ?_, ?_⟩
          · rintro ⟨i, hi, hlt⟩
            rw [hk, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
            subst hi
            simp [Fin.natAdd] at hlt
          · refine ⟨Fin.natAdd 64 j, ?_, ?_⟩
            · rw [hk, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton]
            · simp [Fin.natAdd]
        refine ⟨k, hkS, ?_⟩
        have hspec := (hSguess_input k hkS).choose_spec
        have heq := hk.symm.trans hspec
        have hval := congrArg Fin.val (Cslib.Circuits.Wire.input.inj heq)
        simp [Fin.natAdd] at hval
        exact Fin.ext hval.symm
    have hsurj : Function.Surjective
        (fun g : Fin rs.prod => fun j : guessInIndices c => digitBits rs g j.val) := by
      intro f
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
        match c.outputs k with
        | Cslib.Circuits.Wire.input idx =>
            if hge : 64 ≤ idx.val then
              let j : Fin (digitWidth rs) := ⟨idx.val - 64, by omega⟩
              if hj : j ∈ guessInIndices c then f ⟨j, hj⟩ else false
            else false
        | Cslib.Circuits.Wire.gate _ => false
      obtain ⟨g, hg⟩ := hinv w
      refine ⟨g, funext fun ⟨j, hj⟩ => ?_⟩
      have hj' := hj
      rw [guessInIndices, Finset.mem_filter] at hj'
      obtain ⟨_, k, hk⟩ := hj'
      have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
      have hlhs : c.eval gf2Interp (inputWires rs (decorationObs 1 0 w) g) k =
          digitBits rs g j := by
        simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply, hk,
          Cslib.Circuits.Program.trace_input, inputWires_natAdd]
      have hrhs : w.getLsbD k.val = f ⟨j, hj⟩ := by
        simp only [w, BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, hk]
        simp [Fin.natAdd, hj]
      rw [hlhs, hrhs] at hbit
      exact hbit
    have hforce := digitBits_allOnes_forcing rs 57 (guessInIndices c) hpos
      (by simpa using hprod_le) hJcard hsurj
    exact mixed_regime_card57_impossible (decorationObs 1 0) hobs rs hpos hprod_le c
      hsize3 hinv hinj hobsSet hguessCard hmixCard hGmix hGconst hGobs hGguess hforce

theorem obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0)) :=
by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic obs rs c hinv
  have hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4 :=
    fun k i hk hi => obsInput_output_lt_four obs hobs rs c hinv k i hk hi
  obtain ⟨hsum, hmix, hT, hobsT, hTgate, hG⟩ := output_class_card_bounds c hinj hne hlow
  
  have hS58 : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hcap.trans hle)
  refine ⟨hinj, hne, hcap, ?_⟩
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hTdef
  
  have hlowObs : ∀ k ∈ S_obs c, k ∉ T → k.val < 4 := by
    intro k hk hkT
    by_contra h
    exact hkT (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  by_cases hA : 3 ≤ (G_const c).card + (G_obs c).card
  · 
    exfalso
    have hT1 : T.card ≤ 1 :=
      obsGates_three_high_card_le_one obs hobs rs c hsize hinv hinj hlow hA
    omega
  · 
    
    have hC1 : ∀ k ∈ T, k.val = 4 ∧ 1 ≤ (G_const c).card := by
      intro k hk
      obtain ⟨r, hr, hout⟩ := hTgate k hk
      have hk4 : 4 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hsub : (G_const c ∪ G_obs c).filter (fun s => s < r) ⊆
          (G_const c ∪ G_obs c).erase r := by
        intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hs.1⟩
      have hrmem : r ∈ G_const c ∪ G_obs c := Finset.mem_union_right _ hr
      have hcard1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrmem] at hcard1
      have hunion := Finset.card_union_le (G_const c) (G_obs c)
      have hpos' := Finset.card_pos.mpr ⟨r, hrmem⟩
      obtain ⟨hk4', s, hs, _⟩ :=
        obsGate_cone_output_four obs hobs rs c hinv k hk4 r hout hr (by omega)
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases hTne : T.Nonempty
    · 
      obtain ⟨k₀, hk₀⟩ := hTne
      have hnc : 1 ≤ (G_const c).card := (hC1 k₀ hk₀).2
      have hT1 : T.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by rw [(hC1 a ha).1, (hC1 b hb).1])
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      have hsub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := by
        intro k hk
        by_cases hkT : k ∈ T
        · have h4 := (hC1 k hkT).1
          have : k = 4 := Fin.ext h4
          simp [this]
        · have h4 := hlowObs k hk hkT
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
      have hSobs5 : (S_obs c).card = 5 := by
        have := Finset.card_le_card hsub
        omega
      left
      refine ⟨by omega, Or.inl ⟨?_, by omega, by omega, by omega, by omega, by omega⟩⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · 
      rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hTcard : T.card = 0 := by rw [hTne]; rfl
      have hsub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
        intro k hk
        have hkT : k ∉ T := by rw [hTne]; exact Finset.notMem_empty k
        have h4 := hlowObs k hk hkT
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have hcard4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
      by_cases h58 : (S_guess c).card = 58
      · left
        exact ⟨h58, Or.inr ⟨hsub, by omega⟩⟩
      · right
        have hSobs4 : (S_obs c).card = 4 := by
          have := Finset.card_le_card hsub
          omega
        refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega, by omega, by omega,
          by omega, by omega, by omega⟩
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/obsGate_cone_output_four/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
        (b = true → ∃ s ∈ G_const c, s < r) ∧
        ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
    (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            (x (Fin.castAdd D i) && Y x)) ∨
    (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l)))
```

Combined into the target by this sketch:

```lean
by
  
  have hdot0 : ∀ v : u64, gf2InnerProduct (0#64) v = false := by
    intro v
    suffices ∀ n, gf2DotAux n (0#64) v = false from this 64
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [gf2DotAux, ih]
  have hdotxor : ∀ u w v : u64,
      gf2InnerProduct (u ^^^ w) v = (gf2InnerProduct u v ^^ gf2InnerProduct w v) := by
    intro u w v
    suffices ∀ n, gf2DotAux n (u ^^^ w) v = (gf2DotAux n u v ^^ gf2DotAux n w v) from this 64
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
      exact (by decide : ∀ a b c d e : Bool,
        Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
          Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _
  have hdotunit : ∀ (v : u64) (idx : Fin 64),
      gf2InnerProduct (BitVec.twoPow 64 idx.val) v = v.getLsbD idx.val := by
    intro v idx
    suffices ∀ n ≤ 64, gf2DotAux n (BitVec.twoPow 64 idx.val) v =
        if idx.val < n then v.getLsbD idx.val else false by
      exact (this 64 (Nat.le_refl 64)).trans (ite_eq_left idx.isLt)
    intro n
    induction n with
    | zero => intro _; simp [gf2DotAux]
    | succ n ih =>
      intro hn
      have hbit : (BitVec.twoPow 64 idx.val).getLsbD n = decide (idx.val = n) := by
        simp [show n < 64 by omega]
        exact eq_comm
      simp only [gf2DotAux, ih (by omega), hbit]
      by_cases h' : idx.val = n
      · rw [h']; simp
      · simp [h', show idx.val < n + 1 ↔ idx.val < n by omega]
  
  have hSd : ∀ (s : Fin 64) (j : ℕ), 5 ≤ j → j < 64 →
      (seed64 s).getLsbD j = decide (32 ≤ s.val) := by
    intro s j hj5 hj64
    have h32 : (32 : ℕ) ≤ 2 ^ j :=
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj5
    unfold seed64
    split_ifs with h
    · have ht : s.val.testBit j = false := Nat.testBit_lt_two_pow (by omega)
      simp [BitVec.getLsbD_ofNat, ht]
      omega
    · have hs := s.isLt
      have ht : (s.val - 32).testBit j = false := Nat.testBit_lt_two_pow (by omega)
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, ht]
      have h32s : 32 ≤ s.val := by omega
      simp [hj64, h32s]
  
  obtain ⟨mask, hmask_nil, hmask_cons⟩ : ∃ mask : List (Fin 64) → u64, mask [] = 0#64 ∧
      ∀ (i : Fin 64) (L : List (Fin 64)), mask (i :: L) = BitVec.twoPow 64 i.val ^^^ mask L :=
    ⟨fun L => L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64, rfl, fun _ _ => rfl⟩
  
  have hM1 : ∀ (L : List (Fin 64)) (b : Bool) (v : u64),
      (gf2InnerProduct (mask L) v ^^ b) = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := by
    intro L b v
    induction L with
    | nil => rw [hmask_nil, hdot0]; simp
    | cons i L ih => rw [hmask_cons, hdotxor, hdotunit, Bool.xor_assoc, ih, List.foldr_cons]
  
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
  
  have hE2 : ∀ (i : Fin 64) (Y : u64 → Bool),
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD k.val := by
    intro i Y h
    obtain ⟨r₀, hr₀⟩ := hobs.not_one_B1_16 i
    have h16 : (16 : ℕ) ≤ 2 ^ k.val :=
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) hk
    have ht : r₀.val.testBit k.val = false := Nat.testBit_lt_two_pow (by omega)
    have hbit : (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₀.val).getLsbD k.val = true := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, ht]
      simp [k.isLt]
    have hW := h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₀.val)
    rw [hr₀, hbit, Bool.false_and] at hW
    exact Bool.false_ne_true hW
  
  have hE3 : ∀ (i j l : Fin 64),
      ¬ ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
        = w.getLsbD k.val := by
    intro i j l h
    by_cases h5 : 5 ≤ k.val
    · obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_hi l i
      have hw := h (seed64 s)
      rw [hs2, hSd s k.val h5 k.isLt, Bool.false_and, Bool.false_xor] at hw
      rw [hw] at hs1
      simp at hs1
    · have hk4 : k.val = 4 := by omega
      obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_w4 l i
      have hw := h (seed64 s)
      rw [hs2, hk4, Bool.false_and, Bool.false_xor] at hw
      rw [hw] at hs1
      simp at hs1
  
  obtain ⟨gw, hgw⟩ : ∃ gw : u64 → Fin rs.prod, ∀ w : u64,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w :=
    ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩
  have hH : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
      (Cslib.Circuits.Wire.gate r) = w.getLsbD k.val := by
    intro w
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hgw w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    rw [← hbit, ← hout]
    rfl
  have hraw : ∀ o : u64, RawBits.toBits o = o := fun _ => rfl
  have hIN : ∀ (w : u64) (i : Fin 64),
      inputWires rs (obs w) (gw w) (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val := by
    intro w i
    rw [inputWires_castAdd, hraw]
  rcases obsGate_small_cone_shapes c r hr hsmall with ⟨L, b, hL, hb, hf⟩ | ⟨i, Y, hf⟩ |
      ⟨i, j, l, hf⟩
  · obtain ⟨hk4, hbt⟩ := hE1 L hL b (fun w => by
      rw [← hH w, hf]
      simp only [hIN])
    exact ⟨hk4, hb hbt⟩
  · exact absurd (fun w => by rw [← hH w, hf, hIN]) (hE2 i (fun w => Y (inputWires rs (obs w) (gw w))))
  · exact absurd (fun w => by rw [← hH w, hf, hIN, hIN, hIN]) (hE3 i j l)
```

| Child | Status | Findings |
|---|---|---|
| `obsGate_small_cone_shapes` | formal_statement | `nodes/obsGate_small_cone_shapes/findings.md` |

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem circuitInverts_basic (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod
theorem obsInput_output_lt_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (i : Fin (64 + digitWidth rs))
    (hk : c.outputs k = Cslib.Circuits.Wire.input i) (hi : i.val < 64) : k.val < 4
theorem output_class_card_bounds {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
      i.val < 64 → k.val < 4) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
    (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size
theorem concreteUFast_to_gf2Fast (maxGates N k : ℕ) (f : u64 → Fin N → BitVec k) :
    ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f
theorem decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)
theorem digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hsurj : Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j.val)) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false
theorem digitBits_pow_two_bijective (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M ∧ Function.Bijective (digitBits rs)
theorem card57_gate0_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then ((obs w).getLsbD i.val ^^ U w j)
       else ((obs w).getLsbD i.val && U w j))) :
    ∃ i₀ : Fin 64, ∃ α₀ : Fin D, α₀ ∉ J ∧
      ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)
theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
      (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
theorem card57_obs_eq_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    (∀ (i p : Fin 64), 4 ≤ p.val →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
    (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val)
theorem card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False
theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False
theorem card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False
theorem wire_class_facts {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
        ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
        ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
    ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
        (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
    (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
        (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
        (S_mix c).card + R.card ≤ (G_mix c).card)
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=approved --node_id=obsGate_cone_output_four --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=obsGate_cone_output_four --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

