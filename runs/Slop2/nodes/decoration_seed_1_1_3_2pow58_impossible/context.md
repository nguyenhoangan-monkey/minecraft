# Mathematical Context Briefing for Subgoal: `decoration_seed_1_1_3_2pow58_impossible`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `decoration_seed_1_1_3_2pow58_impossible`
- **Target Lean Declaration**:
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

> [!IMPORTANT]
> **Why you were called: this decomposition was approved before, and the branch under it has been re-planning itself since without closing anything — 6.0 planning attempts on its worst child branch, where a healthy branch is 1.** Work already exists below it. Retiring it now orphans that work, so default to `--action=approved` unless the split is actually wrong. Slowness is not wrongness; a hard problem taking a long time is the system working.

## 3. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
Human approved the 5-node root decomposition directly.
```

## 8. Plan of Record
- `nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem decorationSeed_1_1_empirical_props : DecObsProps11 (decorationObs 1 1)
theorem obs_only_regime_bounds {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    ((S_guess c).card = 58 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 56)
theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h58 : (S_guess c).card = 58) : False
theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) : False
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False
```

Combined into the target by this sketch:

```lean
by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationSeed_1_1_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hobsSub, hcase⟩ :=
    obs_only_regime_bounds hobs hprod_le hsize hinv
  rcases hcase with h58 | h57 | h56
  · exact regime_card58_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h58
  · exact regime_card57_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h57
  · exact regime_card56_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h56
```

| Child | Status | Findings |
|---|---|---|
| `decorationSeed_1_1_empirical_props` | processing | `nodes/decorationSeed_1_1_empirical_props/findings.md` |
| `obs_only_regime_bounds` | formal_statement | `nodes/obs_only_regime_bounds/findings.md` |
| `regime_card58_impossible` | formal_statement | `nodes/regime_card58_impossible/findings.md` |
| `regime_card57_impossible` | formal_sketched | `nodes/regime_card57_impossible/findings.md` |
| `regime_card56_impossible` | formal_proved | `nodes/regime_card56_impossible/findings.md` |

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False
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
theorem card57_obs4_mix3_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4) (h57 : (S_guess c).card = 57) (hmix3 : (S_mix c).card = 3)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneConst_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc1 : (G_const c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneGuess_nonOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hnoOut : ∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneGuess_output_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hout : ∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r)
    (hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) : False
theorem digitBits_allOnes_forcing_k (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + k)) (hcard : J.card = M) :
    digitWidth rs ≤ M + k ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        (Finset.univ.filter (fun e : Fin (digitWidth rs) =>
          e ∉ J ∧ digitBits rs g e = true)).card < k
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
theorem card57_allMix_gate0Out_D58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {r_b : Fin c.size} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (hr0 : 0 < c.size)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨0, hr0⟩)
    (hrb : 1 ≤ r_b.val) (hb_out : c.outputs b = Cslib.Circuits.Wire.gate r_b)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hα₀_val : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) :
    False
theorem card57_allMix_out12_inJ_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ m₀ : Fin 64} {isXor₀ : Bool}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (hm₀ : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a) (hm₀b : m₀ ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hforceJ : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False
theorem card57_allMix_out12_outJ_D58_and_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      ((obs w).getLsbD i₀.val && W.digit w α₀)) :
    False
theorem card57_oneObs_circuit_extract {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1) :
    (guessInIndices c).card = 57 ∧
    ∃ (a b : Fin 64) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool)
      (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool),
      5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
      (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) ∧
      (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, f w = W.digit w j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, g w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, g w = W.digit w j))
theorem oneObs_r0_extra_wire_and_forcing {obs : u64 → u64} {rs : List ℕ}
    (hobs : DecObsProps11 obs) (g_wit : u64 → Fin rs.prod)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 57) {a : Fin 64} (ha : 5 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, digitBits rs (g_wit w) j = w.getLsbD m.val)
    (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool) (α₀ : Fin (digitWidth rs))
    (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hval₀ : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (digitBits rs (g_wit w) α₀) (Y₀ w))
    (hforce1 : ∀ J' : Finset (Fin (digitWidth rs)), J'.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J', digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J' → digitBits rs g e = false) :
    α₀ ∉ J ∧ digitWidth rs ≤ 58 ∧
      ∀ w : u64, digitBits rs (g_wit w) α₀ = (w.getLsbD a.val ^^ Y₀ w)
theorem oneObs_r1_and_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (isXor_o : Bool) (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w && g w)) : False
theorem oneObs_r1_xor_obsAnd_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, g w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
      (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=approved --node_id=decoration_seed_1_1_3_2pow58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=decoration_seed_1_1_3_2pow58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

