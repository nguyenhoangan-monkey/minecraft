# Mathematical Context Briefing for Subgoal: `gate_step_extra_wire`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `gate_step_extra_wire`
- **Target Lean Declaration**:
```lean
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
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ}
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
    (hcard56 : (S_guess c).card = 56) : False`
- **Parent Blueprint**: If `nodes/regime_card56_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
    (hcard56 : (S_guess c).card = 56) : False :=
by
  classical
  
  obtain ⟨hsz, hGmix, hSobs, hgates, J, hJcard, hJS, hSJ⟩ :=
    card56_structure c hsize hinj hsum hmixle hobsSub hcard56
  
  choose G hG using hinv
  have T1 : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hG w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  
  have hdigit : ∀ (k : Fin 64) (j : Fin (digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) →
      ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val := by
    intro k j hk w
    rw [← T1 w k, hk, Cslib.Circuits.Program.trace_input, inputWires_natAdd]
  
  have hgm : ∀ k, k ∈ S_guess c → k ∉ S_mix c := fun k hk hk' =>
    (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have hgo : ∀ k, k ∈ S_guess c → k ∉ S_obs c := fun k hk hk' =>
    (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have hmo : ∀ k, k ∈ S_mix c → k ∉ S_obs c := fun k hk hk' =>
    (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have hge5 : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    intro k hk
    rw [hSobs] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
    simp at hk
    omega
  choose out houtMix hout using hgates
  have hout_inj : ∀ r r' : Fin c.size, out r = out r' → r = r' := by
    intro r r' h
    have h' := (hout r).symm.trans ((congrArg c.outputs h).trans (hout r'))
    exact Cslib.Circuits.Wire.gate.inj h'
  obtain ⟨r0, hr0⟩ : ∃ r : Fin c.size, r.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r : Fin c.size, r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : Fin c.size, r.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hGmixAll : ∀ r : Fin c.size, r ∈ G_mix c := by
    intro r
    rw [hGmix]
    exact Finset.mem_univ r
  have hab : out r0 ≠ out r1 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hae : out r0 ≠ out r2 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hbe : out r1 ≠ out r2 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hout5 : ∀ r, 5 ≤ (out r).val := fun r => hge5 _ (hmo _ (houtMix r))
  have houtS : ∀ r, out r ∉ S_guess c := fun r h => hgm _ h (houtMix r)
  have hSg5 : ∀ k ∈ S_guess c, 5 ≤ k.val := fun k hk => hge5 k (hgo k hk)
  
  have hJsem : ∀ j ∈ J, ∃ k ∈ S_guess c, ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := hJS j hj
    exact ⟨k, hk, hdigit k j hkj⟩
  have hcov : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val := by
    intro k hk
    obtain ⟨j, -, hkj⟩ := hSJ k hk
    exact ⟨j, hdigit k j hkj⟩
  
  have SF1 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro k hk r
    have hr : r.val < 2 ^ k.val :=
      lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]
  have SF2 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro k hk r
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]
    simp [k.isLt]
  have SF3 : ∀ k t : Fin 64, k ≠ t → (BitVec.twoPow 64 t.val).getLsbD k.val = false := by
    intro k t hkt
    have hval : t.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hkt)
    rw [BitVec.getLsbD_twoPow]
    simp [hval]
  
  have bitCert : ∀ k t : Fin 64, 5 ≤ k.val → k ≠ t →
      (∀ r : Fin 32, (BitVec.ofNat 64 r.val).getLsbD k.val = false) ∧
      (BitVec.twoPow 64 t.val).getLsbD k.val = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = ε) :=
    fun k t hk hkt => ⟨SF1 k hk, SF3 k t hkt, true, SF2 k hk⟩
  have certJ : ∀ t : Fin 64, t ∉ S_guess c → ∀ j ∈ J, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, digitBits rs (G w) j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, digitBits rs (G w) j = (s w ^^ (obs w).getLsbD i.val)) := by
    intro t ht j hj
    obtain ⟨k, hk, hkj⟩ := hJsem j hj
    have hkt : k ≠ t := fun h => ht (h ▸ hk)
    obtain ⟨p1, p2, p3⟩ := bitCert k t (hSg5 k hk) hkt
    exact ⟨fun w => w.getLsbD k.val, p1, p2, p3, Or.inl hkj⟩
  
  have conv : ∀ (r : Fin c.size) (Gs : Finset (Fin 64)),
      (∀ q : Fin c.size, q.val < r.val → out q ∈ Gs) → ∀ f : u64 → Bool,
      (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) →
      ∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val := by
    rintro r Gs hGs f ⟨q, hq, hfq⟩
    exact ⟨out q, hGs q hq, hfq⟩
  have step : ∀ (r : Fin c.size) (Gs : Finset (Fin 64)) (K : Finset (Fin (digitWidth rs))),
      (∀ q : Fin c.size, q.val < r.val → out q ∈ Gs) →
      (∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ out r) →
      (∀ j ∈ K, ∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 (out r).val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, digitBits rs (G w) j = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, digitBits rs (G w) j = (s w ^^ (obs w).getLsbD i.val))) →
      ∃ α : Fin (digitWidth rs), α ∉ K ∧
        ((∃ i : Fin 64, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ (obs w).getLsbD i.val)) ∨
         (∃ g ∈ Gs, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ w.getLsbD g.val))) := by
    intro r Gs K hq hGs hK
    obtain ⟨isXor, f, f', hval, hf, hf', hobsUse⟩ :=
      mixed_gate_semantics G hG out hout r (hGmixAll r)
    exact gate_step_extra_wire hobs (fun w j => digitBits rs (G w) j) K Gs (out r) (hout5 r)
      hGs hK isXor f f'
      (hf.imp_right (Or.imp_left (conv r Gs hq f)))
      (hf'.imp_right (Or.imp_left (conv r Gs hq f')))
      (hobsUse.imp (Or.imp_right (conv r Gs hq f)) (Or.imp_right (conv r Gs hq f'))) hval
  
  obtain ⟨α0, hα0, h0'⟩ := step r0 ∅ J (fun q hq => absurd hq (by omega)) (by simp)
    (certJ (out r0) (houtS r0))
  obtain ⟨i0, h0⟩ : ∃ i0 : Fin 64, ∀ w : u64,
      digitBits rs (G w) α0 = (w.getLsbD (out r0).val ^^ (obs w).getLsbD i0.val) := by
    rcases h0' with h | ⟨g, hg, -⟩
    · exact h
    · simp at hg
  
  have hq1 : ∀ q : Fin c.size, q.val < r1.val → out q ∈ ({out r0} : Finset (Fin 64)) := by
    intro q hq
    have : q = r0 := Fin.ext (by omega)
    simp [this]
  have hGs1 : ∀ g ∈ ({out r0} : Finset (Fin 64)), 5 ≤ g.val ∧ g ≠ out r1 := by
    intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    exact ⟨hout5 r0, hab⟩
  obtain ⟨α1, hα1, h1'⟩ := step r1 {out r0} (insert α0 J) hq1 hGs1 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨p1, p2, p3⟩ := bitCert (out r0) (out r1) (hout5 r0) hab
      exact ⟨fun w => w.getLsbD (out r0).val, p1, p2, p3, Or.inr ⟨i0, h0⟩⟩
    · exact certJ (out r1) (houtS r1) j hj)
  have h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD (out r1).val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 =
        (w.getLsbD (out r1).val ^^ w.getLsbD (out r0).val)) := by
    rcases h1' with h | ⟨g, hg, hgw⟩
    · exact Or.inl h
    · rw [Finset.mem_singleton] at hg
      subst hg
      exact Or.inr hgw
  
  have hq2 : ∀ q : Fin c.size, q.val < r2.val →
      out q ∈ ({out r0, out r1} : Finset (Fin 64)) := by
    intro q hq
    rcases (by omega : q.val = 0 ∨ q.val = 1) with h | h
    · have : q = r0 := Fin.ext (by omega)
      simp [this]
    · have : q = r1 := Fin.ext (by omega)
      simp [this]
  have hGs2 : ∀ g ∈ ({out r0, out r1} : Finset (Fin 64)), 5 ≤ g.val ∧ g ≠ out r2 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨hout5 r0, hae⟩
    · rw [Finset.mem_singleton] at hg
      subst hg
      exact ⟨hout5 r1, hbe⟩
  obtain ⟨α2, hα2, h2'⟩ := step r2 {out r0, out r1} (insert α1 (insert α0 J)) hq2 hGs2 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rcases h1 with ⟨i1, hi1⟩ | hba
      · obtain ⟨p1, p2, p3⟩ := bitCert (out r1) (out r2) (hout5 r1) hbe
        exact ⟨fun w => w.getLsbD (out r1).val, p1, p2, p3, Or.inr ⟨i1, hi1⟩⟩
      · refine ⟨fun w => (w.getLsbD (out r1).val ^^ w.getLsbD (out r0).val), ?_, ?_,
          ⟨false, ?_⟩, Or.inl hba⟩
        · intro r
          simp only [SF1 _ (hout5 r1) r, SF1 _ (hout5 r0) r, Bool.xor_false]
        · simp only [SF3 _ _ hbe, SF3 _ _ hae, Bool.xor_false]
        · intro r
          simp only [SF2 _ (hout5 r1) r, SF2 _ (hout5 r0) r, Bool.xor_self]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨p1, p2, p3⟩ := bitCert (out r0) (out r2) (hout5 r0) hae
        exact ⟨fun w => w.getLsbD (out r0).val, p1, p2, p3, Or.inr ⟨i0, h0⟩⟩
      · exact certJ (out r2) (houtS r2) j hj)
  have h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD (out r2).val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 =
        (w.getLsbD (out r2).val ^^ w.getLsbD (out r0).val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 =
        (w.getLsbD (out r2).val ^^ w.getLsbD (out r1).val)) := by
    rcases h2' with h | ⟨g, hg, hgw⟩
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Or.inr (Or.inl hgw)
      · rw [Finset.mem_singleton] at hg
        subst hg
        exact Or.inr (Or.inr hgw)
  
  exact card56_final_count hobs hprod hsupp G (S_guess c) hcard56 hSg5 J hJcard hJsem hcov
    (out r0) (out r1) (out r2) (hout5 r0) (hout5 r1) (hout5 r2) hab hae hbe
    (houtS r0) (houtS r1) (houtS r2) α0 α1 α2 hα0 hα1 hα2 i0 h0 h1 h2
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/gate_step_extra_wire/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/gate_step_extra_wire/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Blueprint splits the step into two independent exclusion lemmas, gse_known_and_false (AND with a t-known argument is never w_t; witnesses 2^t or a pair_pattern_hi upper seed) and gse_known_xor_false (XOR of two t-known wires is never w_t; witnesses 2^t or a pair_pattern_lo lower seed), plus ELEM glue: obs bits, earlier outputs and K-digits are t-known, so by hobsUse (swap via boolBin commutativity) the gate is an XOR with a fresh digit alpha not in K equal to w_t xor the other argument.
```

## 7. Established Findings
- **Your own**: `nodes/gate_step_extra_wire/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/gate_step_extra_wire/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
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
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=submit --node_id=gate_step_extra_wire --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/gate_step_extra_wire/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=gate_step_extra_wire --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

