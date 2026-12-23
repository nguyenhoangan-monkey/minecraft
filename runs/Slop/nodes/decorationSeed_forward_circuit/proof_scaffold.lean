-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
set_option maxHeartbeats 4000000
def bvUniv (n : Nat) : Finset (BitVec n) :=
  (Finset.univ : Finset (Fin (2 ^ n))).image BitVec.ofFin

def rrefD1 (u1 : BitVec 57) : u64 :=
  (BitVec.ofNat 64 (1 + 4 * u1.toNat)) <<< 5

def rrefD2 (u2 : BitVec 57) : u64 :=
  (BitVec.ofNat 64 (2 + 4 * u2.toNat)) <<< 5

def rrefCoset (a : u64) (u1 u2 : BitVec 57) : Finset u64 :=
  {a, a ^^^ rrefD1 u1, a ^^^ rrefD2 u2, a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)}
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem decorationSeed_forward_circuit (chunkX chunkZ : u64) :
    ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) =
          decorationSeed w chunkX chunkZ :=
by
  -- Local definitions for bit-vector synthesis and gate-cost budgets
  let bvBits {n w : Nat} (v : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
    Set.range fun i : Fin w => fun x => (v x).getLsbD i.val
  let constF (n : Nat) : (Fin n → Bool) → Bool := fun _ => false
  let constT (n : Nat) : (Fin n → Bool) → Bool := fun _ => true
  let addCost (w : Nat) : Nat := if w = 0 then 0 else if w = 1 then 1 else 5 * w - 6
  let mulLoopCost (w k : Nat) : Nat :=
    ∑ i ∈ Finset.range k, addCost (w - 3 * i)
  let mulConstCost (w : Nat) : Nat :=
    addCost (w - 1) + 2 * addCost (w - 2) + mulLoopCost w ((w + 2) / 3)

  have haddCost_mono : ∀ {a b : Nat}, a ≤ b → addCost a ≤ addCost b := by
    intro a b hab
    dsimp only [addCost]
    split_ifs <;> omega

  have haddCost32 : addCost 32 = 154 := rfl
  have haddCost60 : addCost 60 = 294 := rfl
  have haddCost64 : addCost 64 = 314 := rfl
  have hmulConstCost64 : mulConstCost 64 = 4362 := by
    dsimp only [mulConstCost, mulLoopCost, addCost]
    decide
  have hmulConstCost60 : mulConstCost 60 = 3887 := by
    dsimp only [mulConstCost, mulLoopCost, addCost]
    decide

  -- Elementary 1-gate GF(2) synthesis primitives
  have hsyn_const : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)} (b : Bool),
      Cslib.Circuits.Synthesis gf2Interp s {fun _ => b} 1 := by
    intro n s b
    have h := Cslib.Circuits.Synthesis.gate (I := gf2Interp) (s := s)
      (Gf2Op.const b) Fin.elim0 (fun i => i.elim0)
    simpa [gf2Interp] using h

  have hsyn_xor : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
    intro n s f g hf hg
    simpa [gf2Interp] using
      Cslib.Circuits.Synthesis.binary (I := gf2Interp)
        (Cslib.Circuits.Synthesis.of_mem hf) (Cslib.Circuits.Synthesis.of_mem hg) Gf2Op.xor

  have hsyn_and : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s {fun x => f x && g x} 1 := by
    intro n s f g hf hg
    simpa [gf2Interp] using
      Cslib.Circuits.Synthesis.binary (I := gf2Interp)
        (Cslib.Circuits.Synthesis.of_mem hf) (Cslib.Circuits.Synthesis.of_mem hg) Gf2Op.and

  have hsyn_xorVec : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {u v : (Fin n → Bool) → BitVec w},
      bvBits u ⊆ s → bvBits v ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => u x ^^^ v x) w := by
    intro n w s u v hu hv
    have hfam := Cslib.Circuits.Synthesis.family (I := gf2Interp) (s := s)
      (fun i : Fin w => fun x => (u x ^^^ v x).getLsbD i.val) (fun _ => 1) fun i => by
        have heq : (fun x => (u x ^^^ v x).getLsbD i.val) =
            fun x => (u x).getLsbD i.val ^^ (v x).getLsbD i.val := by
          funext x; exact BitVec.getLsbD_xor
        rw [heq]
        exact hsyn_xor (hu ⟨i, rfl⟩) (hv ⟨i, rfl⟩)
    simpa [bvBits] using hfam

  -- Zero-cost wiring inclusions for BitVec operations
  have hbvBits_const : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)},
      constF n ∈ s → constT n ∈ s → ∀ c : BitVec w,
      bvBits (fun _ => c) ⊆ s := by
    rintro n w s hF hT c _ ⟨i, rfl⟩
    dsimp only
    cases hc : c.getLsbD i.val
    · exact (show (fun _ : Fin n → Bool => c.getLsbD i.val) = constF n by
        funext _; exact hc) ▸ hF
    · exact (show (fun _ : Fin n → Bool => c.getLsbD i.val) = constT n by
        funext _; exact hc) ▸ hT

  have hbvBits_zero : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)},
      constF n ∈ s → bvBits (fun _ => (0 : BitVec w)) ⊆ s := by
    rintro n w s hF _ ⟨i, rfl⟩
    dsimp only
    exact (show (fun _ : Fin n → Bool => (0 : BitVec w).getLsbD i.val) = constF n by
      funext _; exact BitVec.getLsbD_zero) ▸ hF

  have hbvBits_ushiftRight : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w},
      bvBits v ⊆ s → constF n ∈ s → ∀ r : Nat,
      bvBits (fun x => v x >>> r) ⊆ s := by
    rintro n w s v hv hF r _ ⟨i, rfl⟩
    dsimp only
    by_cases hlt : r + i.val < w
    · have heq : (fun x => (v x >>> r).getLsbD i.val) = fun x => (v x).getLsbD (r + i.val) := by
        funext x; exact BitVec.getLsbD_ushiftRight (v x) r i.val
      rw [heq]
      exact hv ⟨⟨r + i.val, hlt⟩, rfl⟩
    · have heq : (fun x => (v x >>> r).getLsbD i.val) = constF n := by
        funext x
        rw [BitVec.getLsbD_ushiftRight]
        exact BitVec.getLsbD_of_ge (v x) (r + i.val) (by omega)
      rw [heq]
      exact hF

  have hbvBits_shiftLeft : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w},
      bvBits v ⊆ s → constF n ∈ s → ∀ r : Nat,
      bvBits (fun x => v x <<< r) ⊆ s := by
    rintro n w s v hv hF r _ ⟨i, rfl⟩
    dsimp only
    by_cases hlt : i.val < r
    · have heq : (fun x => (v x <<< r).getLsbD i.val) = constF n := by
        funext x
        rw [BitVec.getLsbD_shiftLeft]
        simp only [i.isLt, decide_true, hlt, Bool.not_true, Bool.and_false, Bool.false_and, constF]
      rw [heq]
      exact hF
    · have heq : (fun x => (v x <<< r).getLsbD i.val) = fun x => (v x).getLsbD (i.val - r) := by
        funext x
        rw [BitVec.getLsbD_shiftLeft]
        simp only [i.isLt, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true,
          Bool.true_and]
      rw [heq]
      exact hv ⟨⟨i.val - r, by omega⟩, rfl⟩

  have hbvBits_rotl : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → u64},
      bvBits v ⊆ s → ∀ r : Nat, 0 < r → r < 64 →
      bvBits (fun x => rotl (v x) r) ⊆ s := by
    rintro n s v hv r hr1 hr2 _ ⟨i, rfl⟩
    dsimp only
    by_cases hlt : i.val < r
    · have heq : (fun x => (rotl (v x) r).getLsbD i.val) =
          fun x => (v x).getLsbD (64 - r + i.val) := by
        funext x
        rw [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        simp only [i.isLt, decide_true, hlt, Bool.not_true, Bool.and_false, Bool.false_and,
          Bool.false_or]
      rw [heq]
      exact hv ⟨⟨64 - r + i.val, by omega⟩, rfl⟩
    · have heq : (fun x => (rotl (v x) r).getLsbD i.val) =
          fun x => (v x).getLsbD (i.val - r) := by
        funext x
        have hge : (v x).getLsbD (64 - r + i.val) = false :=
          BitVec.getLsbD_of_ge (v x) (64 - r + i.val) (by omega)
        rw [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hge]
        simp only [i.isLt, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true,
          Bool.true_and, Bool.or_false]
      rw [heq]
      exact hv ⟨⟨i.val - r, by omega⟩, rfl⟩

  have hbvBits_truncate : ∀ {n w m : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w},
      bvBits v ⊆ s → m ≤ w → bvBits (fun x => (v x).truncate m) ⊆ s := by
    rintro n w m s v hv hm _ ⟨i, rfl⟩
    dsimp only
    have heq : (fun x => ((v x).truncate m).getLsbD i.val) = fun x => (v x).getLsbD i.val := by
      funext x
      rw [BitVec.truncate, BitVec.getLsbD_setWidth]
      simp only [i.isLt, decide_true, Bool.true_and]
    rw [heq]
    exact hv ⟨⟨i.val, by omega⟩, rfl⟩

  have hbvBits_extractLsb' : ∀ {n w sh r : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w},
      bvBits v ⊆ s → sh + r ≤ w → bvBits (fun x => (v x).extractLsb' sh r) ⊆ s := by
    rintro n w sh r s v hv hshr _ ⟨i, rfl⟩
    dsimp only
    have heq : (fun x => ((v x).extractLsb' sh r).getLsbD i.val) =
        fun x => (v x).getLsbD (sh + i.val) := by
      funext x
      rw [BitVec.getLsbD_extractLsb']
      simp only [i.isLt, decide_true, Bool.true_and]
    rw [heq]
    exact hv ⟨⟨sh + i.val, by omega⟩, rfl⟩

  have hbvBits_append : ∀ {n w₁ w₂ : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {hi : (Fin n → Bool) → BitVec w₁} {lo : (Fin n → Bool) → BitVec w₂},
      bvBits hi ⊆ s → bvBits lo ⊆ s →
      bvBits (fun x => hi x ++ lo x) ⊆ s := by
    rintro n w₁ w₂ s hi lo hhi hlo _ ⟨i, rfl⟩
    dsimp only
    by_cases hlt : i.val < w₂
    · have heq : (fun x => (hi x ++ lo x).getLsbD i.val) = fun x => (lo x).getLsbD i.val := by
        funext x
        rw [BitVec.getLsbD_append]
        simp only [hlt, ↓reduceIte]
      rw [heq]
      exact hlo ⟨⟨i.val, hlt⟩, rfl⟩
    · have heq : (fun x => (hi x ++ lo x).getLsbD i.val) =
          fun x => (hi x).getLsbD (i.val - w₂) := by
        funext x
        rw [BitVec.getLsbD_append]
        simp only [hlt, ↓reduceIte]
      rw [heq]
      exact hhi ⟨⟨i.val - w₂, by omega⟩, rfl⟩

  have hbvBits_cast : ∀ {n w₁ w₂ : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w₁} (h : w₁ = w₂),
      bvBits v ⊆ s → bvBits (fun x => (v x).cast h) ⊆ s := by
    rintro n w₁ w₂ s v rfl hv
    exact hv

  have hbvBits_orOne : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → u64},
      bvBits v ⊆ s → constT n ∈ s →
      bvBits (fun x => v x ||| 1) ⊆ s := by
    rintro n s v hv hT _ ⟨i, rfl⟩
    dsimp only
    by_cases h0 : i.val = 0
    · have heq : (fun x => (v x ||| 1).getLsbD i.val) = constT n := by
        funext x
        rw [h0, BitVec.getLsbD_or]
        simp only [constT, show (1 : u64).getLsbD 0 = true from rfl, Bool.or_true]
      rw [heq]
      exact hT
    · have heq : (fun x => (v x ||| 1).getLsbD i.val) = fun x => (v x).getLsbD i.val := by
        funext x
        rw [BitVec.getLsbD_or]
        have h1 : ((1 : u64).getLsbD i.val) = false := by
          rw [show (1 : u64) = BitVec.ofNat 64 1 from rfl, BitVec.getLsbD_ofNat]
          have : Nat.testBit 1 i.val = false := by
            cases k : i.val with
            | zero => exact absurd k h0
            | succ m =>
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp only [this, Bool.and_false]
        rw [h1, Bool.or_false]
      rw [heq]
      exact hv ⟨i, rfl⟩

  -- [s1] Ripple-carry adder at cost addCost w
  have hsyn_fullAdder : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {a b c : (Fin n → Bool) → Bool},
      a ∈ s → b ∈ s → c ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        ({fun x => a x ^^ (b x ^^ c x)} ∪ {fun x => (a x).atLeastTwo (b x) (c x)}) 5 := by
    intro n s a b c ha hb hc
    let t : (Fin n → Bool) → Bool := fun x => a x ^^ c x
    let p : (Fin n → Bool) → Bool := fun x => b x ^^ c x
    let sumF : (Fin n → Bool) → Bool := fun x => t x ^^ b x
    let andF : (Fin n → Bool) → Bool := fun x => t x && p x
    let cout : (Fin n → Bool) → Bool := fun x => c x ^^ andF x
    have hsum_eq : sumF = fun x => a x ^^ (b x ^^ c x) := by
      funext x; dsimp only [sumF, t]; cases a x <;> cases b x <;> cases c x <;> rfl
    have hcout_eq : cout = fun x => (a x).atLeastTwo (b x) (c x) := by
      funext x; dsimp only [cout, andF, t, p]; cases a x <;> cases b x <;> cases c x <;> rfl
    have h1 : Cslib.Circuits.Synthesis gf2Interp s {t} 1 := hsyn_xor ha hc
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ {t}) {p} 1 :=
      hsyn_xor (Set.mem_union_left _ hb) (Set.mem_union_left _ hc)
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ ({t} ∪ {p})) {sumF} 1 :=
      hsyn_xor (Set.mem_union_right _ (Set.mem_union_left _ rfl)) (Set.mem_union_left _ hb)
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (({t} ∪ {p}) ∪ {sumF})) {andF} 1 :=
      hsyn_and
        (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))
        (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    have h5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ ((({t} ∪ {p}) ∪ {sumF}) ∪ {andF})) {cout} 1 :=
      hsyn_xor (Set.mem_union_left _ hc) (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    have hall := (((h1.comp h2).comp h3).comp h4).comp h5
    refine hall.mono Set.Subset.rfl ?_ (by omega)
    rw [← hsum_eq, ← hcout_eq]
    rintro f (hf | hf)
    · rw [Set.mem_singleton_iff] at hf; subst hf
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    · rw [Set.mem_singleton_iff] at hf; subst hf
      exact Set.mem_union_right _ rfl

  have hsyn_bvAdd : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {u v : (Fin n → Bool) → BitVec w},
      bvBits u ⊆ s → bvBits v ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => u x + v x) (addCost w) := by
    intro n w s u v hu hv
    match w with
    | 0 =>
      refine Cslib.Circuits.Synthesis.of_subset ?_
      rintro _ ⟨i, _⟩; exact Fin.elim0 i
    | 1 =>
      have h0 : bvBits (fun x => u x + v x) ⊆ {fun x => (u x).getLsbD 0 ^^ (v x).getLsbD 0} := by
        rintro _ ⟨i, rfl⟩
        dsimp only
        have hi0 : i.val = 0 := by omega
        rw [Set.mem_singleton_iff]
        funext x
        rw [hi0, BitVec.getLsbD_add (by omega), BitVec.carry_zero, Bool.xor_false]
      exact (hsyn_xor (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩)).mono
        Set.Subset.rfl h0 le_rfl
    | m + 2 =>
      let w' := m + 2
      let sumBit (j : Nat) : (Fin n → Bool) → Bool := fun x => (u x + v x).getLsbD j
      let carryBit (j : Nat) : (Fin n → Bool) → Bool := fun x => BitVec.carry j (u x) (v x) false
      let pref (k : Nat) : Set ((Fin n → Bool) → Bool) :=
        { f | ∃ j < k, f = sumBit j } ∪ {carryBit k}
      have hpref : ∀ k, 1 ≤ k → k < w' →
          Cslib.Circuits.Synthesis gf2Interp s (pref k) (5 * k - 3) := by
        intro k
        induction k with
        | zero => intro h1; omega
        | succ k ih =>
          intro _ hlt
          by_cases hk0 : k = 0
          · subst hk0
            have hs0 : sumBit 0 = fun x => (u x).getLsbD 0 ^^ (v x).getLsbD 0 := by
              funext x
              dsimp only [sumBit]
              rw [BitVec.getLsbD_add (by omega : 0 < w'), BitVec.carry_zero, Bool.xor_false]
            have hc1 : carryBit 1 = fun x => (u x).getLsbD 0 && (v x).getLsbD 0 := by
              funext x
              dsimp only [carryBit]
              rw [BitVec.carry_succ, BitVec.carry_zero]
              cases (u x).getLsbD 0 <;> cases (v x).getLsbD 0 <;> rfl
            have hhalf :=
              (hsyn_xor (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩)).union
                (hsyn_and (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩))
            refine hhalf.mono Set.Subset.rfl ?_ (by omega)
            rintro f (⟨j, hj, rfl⟩ | hf)
            · have hj0 : j = 0 := by omega
              subst hj0
              exact Set.mem_union_left _ (by rw [hs0]; rfl)
            · rw [Set.mem_singleton_iff] at hf; subst hf
              exact Set.mem_union_right _ (by rw [hc1]; rfl)
          · have hih := ih (by omega) (by omega)
            have hfa := hsyn_fullAdder
              (s := s ∪ pref k)
              (Set.mem_union_left _ (hu ⟨⟨k, by omega⟩, rfl⟩))
              (Set.mem_union_left _ (hv ⟨⟨k, by omega⟩, rfl⟩))
              (Set.mem_union_right _ (Set.mem_union_right _ rfl))
            have hsumk : sumBit k =
                fun x => (u x).getLsbD k ^^ ((v x).getLsbD k ^^ carryBit k x) := by
              funext x
              dsimp only [sumBit, carryBit]
              exact BitVec.getLsbD_add (by omega : k < w') (u x) (v x)
            have hck1 : carryBit (k + 1) =
                fun x => ((u x).getLsbD k).atLeastTwo ((v x).getLsbD k) (carryBit k x) := by
              funext x
              dsimp only [carryBit]
              exact BitVec.carry_succ k (u x) (v x) false
            refine (hih.comp hfa).mono Set.Subset.rfl ?_ (by omega)
            rintro f (⟨j, hj, rfl⟩ | hf)
            · by_cases hjk : j < k
              · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨j, hjk, rfl⟩)
              · have hjeq : j = k := by omega
                subst hjeq
                exact Set.mem_union_right _ (Set.mem_union_left _ (by rw [hsumk]; rfl))
            · rw [Set.mem_singleton_iff] at hf; subst hf
              exact Set.mem_union_right _ (Set.mem_union_right _ (by rw [hck1]; rfl))
      have hbody := hpref (m + 1) (by omega) (by omega)
      let topT : (Fin n → Bool) → Bool := fun x => (v x).getLsbD (m + 1) ^^ carryBit (m + 1) x
      have htop1 : Cslib.Circuits.Synthesis gf2Interp (s ∪ pref (m + 1)) {topT} 1 :=
        hsyn_xor (Set.mem_union_left _ (hv ⟨⟨m + 1, by omega⟩, rfl⟩))
          (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      have htop2 : Cslib.Circuits.Synthesis gf2Interp ((s ∪ pref (m + 1)) ∪ {topT})
          {sumBit (m + 1)} 1 := by
        have hsumtop : sumBit (m + 1) = fun x => (u x).getLsbD (m + 1) ^^ topT x := by
          funext x
          dsimp only [sumBit, topT, carryBit]
          exact BitVec.getLsbD_add (by omega : m + 1 < w') (u x) (v x)
        rw [hsumtop]
        exact hsyn_xor (Set.mem_union_left _ (Set.mem_union_left _ (hu ⟨⟨m + 1, by omega⟩, rfl⟩)))
          (Set.mem_union_right _ rfl)
      have htop := htop1.trans htop2
      have hfinal := hbody.comp htop
      refine hfinal.mono Set.Subset.rfl ?_ ?_
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i.val < m + 1
        · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨i.val, hi, rfl⟩)
        · have hieq : i.val = m + 1 := by omega
          exact Set.mem_union_right _ (by rw [hieq]; rfl)
      · dsimp only [addCost]; split_ifs <;> omega

  -- [s2] Shifted addition and radix-8 constant multiplication at cost mulConstCost w
  have hnat_add_mul_mod : ∀ (A T p q : Nat), 0 < p → 0 < q →
      (A + T * q) % (p * q) = q * ((A / q + T) % p) + A % q := by
    intro A T p q hp hq
    have hdivA : q * (A / q) + A % q = A := Nat.div_add_mod A q
    have hdivS : p * ((A / q + T) / p) + (A / q + T) % p = A / q + T := Nat.div_add_mod (A / q + T) p
    have hlt1 : (A / q + T) % p < p := Nat.mod_lt _ hp
    have hlt2 : A % q < q := Nat.mod_lt _ hq
    have hrem_lt : q * ((A / q + T) % p) + A % q < p * q := by
      calc q * ((A / q + T) % p) + A % q
          < q * ((A / q + T) % p) + q := Nat.add_lt_add_left hlt2 _
        _ = q * ((A / q + T) % p + 1) := by ring
        _ ≤ q * p := Nat.mul_le_mul_left q (by omega)
        _ = p * q := Nat.mul_comm q p
    have hdecomp : A + T * q = (q * ((A / q + T) % p) + A % q) + (p * q) * ((A / q + T) / p) := by
      calc A + T * q
          = q * (A / q + T) + A % q := by
            rw [Nat.mul_add, Nat.add_right_comm, hdivA, Nat.mul_comm T q]
        _ = q * (p * ((A / q + T) / p) + (A / q + T) % p) + A % q := by rw [hdivS]
        _ = (q * ((A / q + T) % p) + A % q) + (p * q) * ((A / q + T) / p) := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

  have hsyn_addShift : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {acc term : (Fin n → Bool) → BitVec w} (sh : Nat),
      bvBits acc ⊆ s → bvBits term ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits fun x => acc x + (term x <<< sh)) (addCost (w - sh)) := by
    intro n w s acc term sh hacc hterm
    by_cases hge : w ≤ sh
    · have heq : (fun x => acc x + (term x <<< sh)) = acc := by
        funext x
        have hzero : term x <<< sh = 0#w := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
          simp only [hi, decide_true, show i < sh by omega, Bool.not_true, Bool.and_false,
            Bool.false_and]
        rw [hzero, BitVec.add_zero]
      rw [heq]
      exact (Cslib.Circuits.Synthesis.of_subset hacc).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    · let r := w - sh
      have hr : r + sh = w := by omega
      have hsplit : ∀ (a t : BitVec w),
          a + (t <<< sh) = ((a.extractLsb' sh r + t.truncate r) ++ a.truncate sh).cast hr := by
        intro a t
        apply BitVec.eq_of_toNat_eq
        have hp : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        have hq : 0 < 2 ^ sh := Nat.pos_of_ne_zero (by positivity)
        have hpow : 2 ^ w = 2 ^ r * 2 ^ sh := by rw [← hr, Nat.pow_add]
        have ha_div_lt : a.toNat / 2 ^ sh < 2 ^ r := by
          rw [Nat.div_lt_iff_lt_mul hq, ← hpow]
          exact a.isLt
        have hlhs : (a + (t <<< sh)).toNat = (a.toNat + t.toNat * 2 ^ sh) % (2 ^ r * 2 ^ sh) := by
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.add_mod_mod, hpow]
        have hrhs : (((a.extractLsb' sh r + t.truncate r) ++ a.truncate sh).cast hr).toNat =
            2 ^ sh * ((a.toNat / 2 ^ sh + t.toNat) % 2 ^ r) + a.toNat % 2 ^ sh := by
          rw [BitVec.toNat_cast, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ sh),
            ← Nat.two_pow_add_eq_or_of_lt (by rw [BitVec.truncate, BitVec.toNat_setWidth]; exact Nat.mod_lt _ hq)]
          simp only [BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt ha_div_lt, BitVec.truncate, BitVec.toNat_setWidth,
            Nat.add_mod_mod]
        rw [hlhs, hrhs, hnat_add_mul_mod a.toNat t.toNat (2 ^ r) (2 ^ sh) hp hq]
      have hadd_hi := hsyn_bvAdd
        (u := fun x => (acc x).extractLsb' sh r)
        (v := fun x => (term x).truncate r)
        (hbvBits_extractLsb' hacc (by omega))
        (hbvBits_truncate hterm (by omega))
      refine (hadd_hi.trans (Cslib.Circuits.Synthesis.of_subset ?_)).mono
        Set.Subset.rfl Set.Subset.rfl (by dsimp only [r]; omega)
      have heqfn : (fun x => acc x + (term x <<< sh)) =
          fun x => (((acc x).extractLsb' sh r + (term x).truncate r) ++ (acc x).truncate sh).cast hr := by
        funext x; exact hsplit (acc x) (term x)
      rw [heqfn]
      exact hbvBits_cast hr (hbvBits_append
        Set.subset_union_right
        (hbvBits_truncate (hacc.trans Set.subset_union_left) (by omega)))

  have hsyn_bvMulConst : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → BitVec w},
      bvBits v ⊆ s → constF n ∈ s → ∀ c : BitVec w,
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => v x * c) (mulConstCost w) := by
    intro n w s v hv hF c
    have hmul_shift : ∀ (y : BitVec w) (k sh : Nat),
        (BitVec.ofNat w k * y) <<< sh = BitVec.ofNat w (k * 2 ^ sh) * y := by
      intro y k sh
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      calc (k % 2 ^ w * y.toNat % 2 ^ w) * 2 ^ sh % 2 ^ w
          = (k % 2 ^ w * y.toNat) * 2 ^ sh % 2 ^ w := Nat.mod_mul_mod _ _ _
        _ = (k % 2 ^ w * y.toNat % 2 ^ w) * 2 ^ sh % 2 ^ w := (Nat.mod_mul_mod _ _ _).symm
        _ = (k * y.toNat % 2 ^ w) * 2 ^ sh % 2 ^ w := by rw [Nat.mod_mul_mod]
        _ = k * y.toNat * 2 ^ sh % 2 ^ w := Nat.mod_mul_mod _ _ _
        _ = k * 2 ^ sh * y.toNat % 2 ^ w := by congr 1; ring
        _ = k * 2 ^ sh % 2 ^ w * y.toNat % 2 ^ w := (Nat.mod_mul_mod _ _ _).symm
    have hx3_eq : ∀ y : BitVec w, y + (y <<< 1) = BitVec.ofNat w 3 * y := by
      intro y
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.add_mod_mod]
      rw [Nat.mul_mod (3 % 2 ^ w), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    have hx5_eq : ∀ y : BitVec w, y + (y <<< 2) = BitVec.ofNat w 5 * y := by
      intro y
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.add_mod_mod]
      rw [Nat.mul_mod (5 % 2 ^ w), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    have hx7_eq : ∀ y : BitVec w, (BitVec.ofNat w 3 * y) + (y <<< 2) = BitVec.ofNat w 7 * y := by
      intro y
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.add_mod_mod]
      rw [Nat.add_mod (3 % 2 ^ w * y.toNat % 2 ^ w), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod (3 % 2 ^ w * y.toNat), Nat.mul_mod (3 % 2 ^ w), Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, Nat.mul_mod (7 % 2 ^ w), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring

    let x3 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 3 * v x
    let x5 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 5 * v x
    let x7 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 7 * v x

    have hpre3 : Cslib.Circuits.Synthesis gf2Interp s (bvBits x3) (addCost (w - 1)) := by
      have : x3 = fun x => v x + (v x <<< 1) := funext fun x => (hx3_eq (v x)).symm
      rw [this]; exact hsyn_addShift 1 hv hv
    have hpre5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x3) (bvBits x5) (addCost (w - 2)) := by
      have : x5 = fun x => v x + (v x <<< 2) := funext fun x => (hx5_eq (v x)).symm
      rw [this]
      exact hsyn_addShift 2 (hv.trans Set.subset_union_left) (hv.trans Set.subset_union_left)
    have hpre7 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits x3 ∪ bvBits x5))
        (bvBits x7) (addCost (w - 2)) := by
      have : x7 = fun x => x3 x + (v x <<< 2) := funext fun x => (hx7_eq (v x)).symm
      rw [this]
      exact hsyn_addShift 2
        (Set.subset_union_left.trans Set.subset_union_right)
        (hv.trans Set.subset_union_left)
    have hpre := (hpre3.comp hpre5).comp hpre7
    let tPre := (bvBits x3 ∪ bvBits x5) ∪ bvBits x7
    let s1 := s ∪ tPre

    have hdigit : ∀ {s' : Set ((Fin n → Bool) → Bool)} {acc : (Fin n → Bool) → BitVec w}
        (d j : Nat), d < 8 →
        bvBits acc ⊆ s' → bvBits v ⊆ s' → bvBits x3 ⊆ s' → bvBits x5 ⊆ s' → bvBits x7 ⊆ s' →
        Cslib.Circuits.Synthesis gf2Interp s'
          (bvBits fun x => acc x + BitVec.ofNat w (d * 2 ^ j) * v x) (addCost (w - j)) := by
      intro s' acc d j hd hacc hv' hx3' hx5' hx7'
      have hx1_eq : ∀ x, v x = BitVec.ofNat w 1 * v x := fun x => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.one_mul,
          Nat.mod_eq_of_lt (v x).isLt]
      interval_cases d
      · have : (fun x => acc x + BitVec.ofNat w (0 * 2 ^ j) * v x) = acc := by
          funext x; simp
        rw [this]
        exact (Cslib.Circuits.Synthesis.of_subset hacc).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
      · have : (fun x => acc x + BitVec.ofNat w (1 * 2 ^ j) * v x) =
            fun x => acc x + (v x <<< j) := by
          funext x; rw [← hmul_shift (v x) 1 j, ← hx1_eq x]
        rw [this]; exact hsyn_addShift j hacc hv'
      · have : (fun x => acc x + BitVec.ofNat w (2 * 2 ^ j) * v x) =
            fun x => acc x + (v x <<< (j + 1)) := by
          funext x
          rw [show 2 * 2 ^ j = 1 * 2 ^ (j + 1) by rw [Nat.pow_succ]; ring,
            ← hmul_shift (v x) 1 (j + 1), ← hx1_eq x]
        rw [this]
        exact (hsyn_addShift (j + 1) hacc hv').mono Set.Subset.rfl Set.Subset.rfl
          (haddCost_mono (by omega))
      · have : (fun x => acc x + BitVec.ofNat w (3 * 2 ^ j) * v x) =
            fun x => acc x + (x3 x <<< j) := by
          funext x; exact congrArg (acc x + ·) (hmul_shift (v x) 3 j).symm
        rw [this]; exact hsyn_addShift j hacc hx3'
      · have : (fun x => acc x + BitVec.ofNat w (4 * 2 ^ j) * v x) =
            fun x => acc x + (v x <<< (j + 2)) := by
          funext x
          rw [show 4 * 2 ^ j = 1 * 2 ^ (j + 2) by rw [Nat.pow_succ, Nat.pow_succ]; ring,
            ← hmul_shift (v x) 1 (j + 2), ← hx1_eq x]
        rw [this]
        exact (hsyn_addShift (j + 2) hacc hv').mono Set.Subset.rfl Set.Subset.rfl
          (haddCost_mono (by omega))
      · have : (fun x => acc x + BitVec.ofNat w (5 * 2 ^ j) * v x) =
            fun x => acc x + (x5 x <<< j) := by
          funext x; exact congrArg (acc x + ·) (hmul_shift (v x) 5 j).symm
        rw [this]; exact hsyn_addShift j hacc hx5'
      · have : (fun x => acc x + BitVec.ofNat w (6 * 2 ^ j) * v x) =
            fun x => acc x + (x3 x <<< (j + 1)) := by
          funext x
          rw [show 6 * 2 ^ j = 3 * 2 ^ (j + 1) by rw [Nat.pow_succ]; ring]
          exact congrArg (acc x + ·) (hmul_shift (v x) 3 (j + 1)).symm
        rw [this]
        exact (hsyn_addShift (j + 1) hacc hx3').mono Set.Subset.rfl Set.Subset.rfl
          (haddCost_mono (by omega))
      · have : (fun x => acc x + BitVec.ofNat w (7 * 2 ^ j) * v x) =
            fun x => acc x + (x7 x <<< j) := by
          funext x; exact congrArg (acc x + ·) (hmul_shift (v x) 7 j).symm
        rw [this]; exact hsyn_addShift j hacc hx7'

    let partialC (k : Nat) : BitVec w := BitVec.ofNat w (c.toNat % 2 ^ (3 * k))
    have hloop : ∀ k : Nat,
        Cslib.Circuits.Synthesis gf2Interp s1 (bvBits fun x => v x * partialC k) (mulLoopCost w k) := by
      intro k
      induction k with
      | zero =>
        have h0 : (fun x => v x * partialC 0) = fun _ => (0 : BitVec w) := by
          funext x
          have : partialC 0 = (0 : BitVec w) := by
            apply BitVec.eq_of_toNat_eq
            simp only [partialC, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, BitVec.toNat_ofNat,
              Nat.zero_mod, BitVec.toNat_zero]
          rw [this, BitVec.mul_zero]
        rw [h0, show mulLoopCost w 0 = 0 from Finset.sum_range_zero _]
        exact Cslib.Circuits.Synthesis.of_subset (hbvBits_zero (Set.mem_union_left _ hF))
      | succ k ih =>
        let d := (c.toNat / 2 ^ (3 * k)) % 8
        have hd : d < 8 := Nat.mod_lt _ (by omega)
        have hpc : partialC (k + 1) = partialC k + BitVec.ofNat w (d * 2 ^ (3 * k)) := by
          apply BitVec.eq_of_toNat_eq
          have hpow : 2 ^ (3 * (k + 1)) = 2 ^ (3 * k) * 8 := by
            rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]
          have hmod_split : c.toNat % 2 ^ (3 * (k + 1)) =
              c.toNat % 2 ^ (3 * k) + d * 2 ^ (3 * k) := by
            rw [hpow]
            have h1 := (Nat.div_add_mod (c.toNat % (2 ^ (3 * k) * 8)) (2 ^ (3 * k))).symm
            rw [Nat.mod_mul_right_div_self,
              Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ (3 * k)) 8)] at h1
            rw [h1, Nat.add_comm, Nat.mul_comm (2 ^ (3 * k))]
          simp only [partialC, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [hmod_split, Nat.add_mod]
        have hstep_eq : (fun x => v x * partialC (k + 1)) =
            fun x => v x * partialC k + BitVec.ofNat w (d * 2 ^ (3 * k)) * v x := by
          funext x
          rw [hpc, BitVec.mul_add, BitVec.mul_comm (v x) (BitVec.ofNat w (d * 2 ^ (3 * k)))]
        rw [hstep_eq, show mulLoopCost w (k + 1) = mulLoopCost w k + addCost (w - 3 * k) from
          Finset.sum_range_succ _ k]
        exact ih.trans (hdigit d (3 * k) hd
          Set.subset_union_right
          ((hv.trans Set.subset_union_left).trans Set.subset_union_left)
          (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right).trans
            Set.subset_union_left)
          (((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right).trans
            Set.subset_union_left)
          ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_left))

    have hpc_end : partialC ((w + 2) / 3) = c := by
      apply BitVec.eq_of_toNat_eq
      have hle : w ≤ 3 * ((w + 2) / 3) := by omega
      have hlt : c.toNat < 2 ^ (3 * ((w + 2) / 3)) :=
        lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by norm_num) hle)
      simp only [partialC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt c.isLt]
    have htotal := hpre.trans (hloop ((w + 2) / 3))
    rw [hpc_end] at htotal
    exact htotal.mono Set.Subset.rfl Set.Subset.rfl (by dsimp only [mulConstCost]; omega)

  -- [s3] xSetSeed synthesis at cost 18210
  have hsyn_mix64 : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {v : (Fin n → Bool) → u64},
      bvBits v ⊆ s → constF n ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => mix64 (v x)) 8916 := by
    intro n s v hv hF
    let x1 : (Fin n → Bool) → u64 := fun x => v x ^^^ (v x >>> 30)
    let x2 : (Fin n → Bool) → u64 := fun x => x1 x * kMix1
    let x3 : (Fin n → Bool) → u64 := fun x => x2 x ^^^ (x2 x >>> 27)
    let x4 : (Fin n → Bool) → u64 := fun x => x3 x * kMix2
    let x5 : (Fin n → Bool) → u64 := fun x => x4 x ^^^ (x4 x >>> 31)
    have h1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits x1) 64 :=
      hsyn_xorVec hv (hbvBits_ushiftRight hv hF 30)
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x1) (bvBits x2) (mulConstCost 64) :=
      hsyn_bvMulConst Set.subset_union_right (Set.mem_union_left _ hF) kMix1
    have h12 := h1.trans h2
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x2) (bvBits x3) 64 :=
      hsyn_xorVec Set.subset_union_right
        (hbvBits_ushiftRight Set.subset_union_right (Set.mem_union_left _ hF) 27)
    have h123 := h12.trans h3
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x3) (bvBits x4) (mulConstCost 64) :=
      hsyn_bvMulConst Set.subset_union_right (Set.mem_union_left _ hF) kMix2
    have h1234 := h123.trans h4
    have h5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x4) (bvBits x5) 64 :=
      hsyn_xorVec Set.subset_union_right
        (hbvBits_ushiftRight Set.subset_union_right (Set.mem_union_left _ hF) 31)
    have hall := h1234.trans h5
    exact hall.mono Set.Subset.rfl Set.Subset.rfl (by rw [hmulConstCost64])

  have hsyn_xSetSeed : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {w : (Fin n → Bool) → u64},
      bvBits w ⊆ s → constF n ∈ s → constT n ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (xSetSeed (w x)).1) ∪ bvBits (fun x => (xSetSeed (w x)).2)) 18210 := by
    intro n s w hw hF hT
    let sv : (Fin n → Bool) → u64 := fun x => w x ^^^ kSilver
    let lo : (Fin n → Bool) → u64 := fun x => mix64 (sv x)
    let sg : (Fin n → Bool) → u64 := fun x => sv x + kGolden
    let hi : (Fin n → Bool) → u64 := fun x => mix64 (sg x)
    have h1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits sv) 64 :=
      hsyn_xorVec hw (hbvBits_const hF hT kSilver)
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits sv) (bvBits lo) 8916 :=
      hsyn_mix64 Set.subset_union_right (Set.mem_union_left _ hF)
    have h12 := h1.comp h2
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits sv ∪ bvBits lo)) (bvBits sg) (addCost 64) :=
      hsyn_bvAdd (Set.subset_union_left.trans Set.subset_union_right)
        (hbvBits_const (Set.mem_union_left _ hF) (Set.mem_union_left _ hT) kGolden)
    have h123 := h12.comp h3
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ ((bvBits sv ∪ bvBits lo) ∪ bvBits sg))
        (bvBits hi) 8916 :=
      hsyn_mix64 (Set.subset_union_right.trans Set.subset_union_right) (Set.mem_union_left _ hF)
    have hall := h123.comp h4
    refine hall.mono Set.Subset.rfl ?_ (by rw [haddCost64])
    exact Set.union_subset
      (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
      Set.subset_union_right

  -- [s4] next64 and nextLongJ synthesis at costs 820 and 1794
  have hsyn_next64 : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {lo hi : (Fin n → Bool) → u64},
      bvBits lo ⊆ s → bvBits hi ⊆ s → constF n ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (next64 (lo x, hi x)).1) ∪
          (bvBits (fun x => (next64 (lo x, hi x)).2.1) ∪
           bvBits (fun x => (next64 (lo x, hi x)).2.2))) 820 := by
    intro n s lo hi hlo hhi hF
    let sum1 : (Fin n → Bool) → u64 := fun x => lo x + hi x
    let res : (Fin n → Bool) → u64 := fun x => rotl (sum1 x) 17 + lo x
    let hvec : (Fin n → Bool) → u64 := fun x => hi x ^^^ lo x
    let t1 : (Fin n → Bool) → u64 := fun x => rotl (lo x) 49 ^^^ hvec x
    let newLo : (Fin n → Bool) → u64 := fun x => t1 x ^^^ (hvec x <<< 21)
    let newHi : (Fin n → Bool) → u64 := fun x => rotl (hvec x) 28
    have h1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits sum1) (addCost 64) :=
      hsyn_bvAdd hlo hhi
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits sum1) (bvBits res) (addCost 64) :=
      hsyn_bvAdd
        (hbvBits_rotl Set.subset_union_right 17 (by omega) (by omega))
        (hlo.trans Set.subset_union_left)
    have h12 := h1.trans h2
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits res) (bvBits hvec) 64 :=
      hsyn_xorVec (hhi.trans Set.subset_union_left) (hlo.trans Set.subset_union_left)
    have h123 := h12.comp h3
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits res ∪ bvBits hvec)) (bvBits t1) 64 :=
      hsyn_xorVec
        (hbvBits_rotl (hlo.trans Set.subset_union_left) 49 (by omega) (by omega))
        (Set.subset_union_right.trans Set.subset_union_right)
    have h1234 := h123.comp h4
    have h5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ ((bvBits res ∪ bvBits hvec) ∪ bvBits t1))
        (bvBits newLo) 64 :=
      hsyn_xorVec
        (Set.subset_union_right.trans Set.subset_union_right)
        (hbvBits_shiftLeft
          ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
          (Set.mem_union_left _ hF) 21)
    have hall := h1234.comp h5
    refine hall.mono Set.Subset.rfl ?_ (by rw [haddCost64])
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · exact (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
    · exact Set.subset_union_right
    · exact hbvBits_rotl
        ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left)
        28 (by omega) (by omega)

  have hsign_combine : ∀ (hi32 lo32 : BitVec 32),
      (hi32.signExtend 64 <<< 32) + lo32.signExtend 64 =
        (hi32 + (if lo32.getLsbD 31 then BitVec.allOnes 32 else 0#32)) ++ lo32 := by
    intro hi32 lo32
    apply BitVec.eq_of_toNat_eq
    have hhi_lt : hi32.toNat < 2 ^ 32 := hi32.isLt
    have hlo_lt : lo32.toNat < 2 ^ 32 := lo32.isLt
    have hhi_ext : (hi32.signExtend 64 <<< 32).toNat = hi32.toNat * 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      cases hi32.msb <;> simp <;> omega
    have hlo_ext : (lo32.signExtend 64).toNat =
        lo32.toNat + if lo32.getLsbD 31 then 2 ^ 64 - 2 ^ 32 else 0 := by
      rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_getLsbD_last,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hhi_ext, hlo_ext, BitVec.toNat_append, Nat.shiftLeft_eq]
    conv_rhs => rw [Nat.mul_comm _ (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt hlo_lt]
    rw [BitVec.toNat_add]
    cases h31 : lo32.getLsbD 31
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
      rw [Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt (by omega)]
      ring
    · simp only [↓reduceIte]
      have hall1 : (BitVec.allOnes 32).toNat = 2 ^ 32 - 1 := by decide
      rw [hall1]
      omega

  have hsyn_nextLongJ : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      {lo hi : (Fin n → Bool) → u64},
      bvBits lo ⊆ s → bvBits hi ⊆ s → constF n ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (nextLongJ (lo x, hi x)).1) ∪
          (bvBits (fun x => (nextLongJ (lo x, hi x)).2.1) ∪
           bvBits (fun x => (nextLongJ (lo x, hi x)).2.2))) 1794 := by
    intro n s lo hi hlo hhi hF
    let r1 := fun x => next64 (lo x, hi x)
    let r2 := fun x => next64 (r1 x).2
    let hi32 : (Fin n → Bool) → BitVec 32 := fun x => ((r1 x).1 >>> 32).truncate 32
    let lo32 : (Fin n → Bool) → BitVec 32 := fun x => ((r2 x).1 >>> 32).truncate 32
    let signMask : (Fin n → Bool) → BitVec 32 :=
      fun x => if (lo32 x).getLsbD 31 then BitVec.allOnes 32 else 0#32
    let hiAdj : (Fin n → Bool) → BitVec 32 := fun x => hi32 x + signMask x
    have h1 := hsyn_next64 hlo hhi hF
    have h2 : Cslib.Circuits.Synthesis gf2Interp
        (s ∪ (bvBits (fun x => (r1 x).1) ∪
          (bvBits (fun x => (r1 x).2.1) ∪ bvBits (fun x => (r1 x).2.2))))
        (bvBits (fun x => (r2 x).1) ∪
          (bvBits (fun x => (r2 x).2.1) ∪ bvBits (fun x => (r2 x).2.2))) 820 :=
      hsyn_next64
        ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
        ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right)
        (Set.mem_union_left _ hF)
    have h12 := h1.comp h2
    let s12 := s ∪ ((bvBits (fun x => (r1 x).1) ∪
        (bvBits (fun x => (r1 x).2.1) ∪ bvBits (fun x => (r1 x).2.2))) ∪
      (bvBits (fun x => (r2 x).1) ∪
        (bvBits (fun x => (r2 x).2.1) ∪ bvBits (fun x => (r2 x).2.2))))
    have hr1_sub : bvBits (fun x => (r1 x).1) ⊆ s12 :=
      (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right
    have hr2_sub : bvBits (fun x => (r2 x).1) ⊆ s12 :=
      (Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right
    have hhi32_sub : bvBits hi32 ⊆ s12 :=
      hbvBits_truncate (hbvBits_ushiftRight hr1_sub (Set.mem_union_left _ hF) 32) (by omega)
    have hlo32_sub : bvBits lo32 ⊆ s12 :=
      hbvBits_truncate (hbvBits_ushiftRight hr2_sub (Set.mem_union_left _ hF) 32) (by omega)
    have hsign_sub : bvBits signMask ⊆ bvBits lo32 := by
      rintro _ ⟨i, rfl⟩
      dsimp only
      have heq : (fun x => (signMask x).getLsbD i.val) = fun x => (lo32 x).getLsbD 31 := by
        funext x
        dsimp only [signMask]
        cases (lo32 x).getLsbD 31
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
        · simp only [↓reduceIte, BitVec.getLsbD_allOnes, i.isLt, decide_true]
      rw [heq]
      exact ⟨⟨31, by omega⟩, rfl⟩
    have h3 : Cslib.Circuits.Synthesis gf2Interp s12 (bvBits hiAdj) (addCost 32) :=
      hsyn_bvAdd hhi32_sub (hsign_sub.trans hlo32_sub)
    have hall := h12.comp h3
    refine hall.mono Set.Subset.rfl ?_ (by rw [haddCost32])
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · have hout_eq : (fun x => (nextLongJ (lo x, hi x)).1) = fun x => hiAdj x ++ lo32 x := by
        funext x
        exact hsign_combine (hi32 x) (lo32 x)
      rw [hout_eq]
      refine @hbvBits_append n 32 32 _ hiAdj lo32 Set.subset_union_right ?_
      have hlo32_in : bvBits lo32 ⊆ _ := by
        have hlo32_bit : bvBits lo32 ⊆ bvBits (fun x => (r2 x).1) := by
          rintro _ ⟨i, rfl⟩
          dsimp only
          have heq : (fun x => (lo32 x).getLsbD i.val) = fun x => (r2 x).1.getLsbD (32 + i.val) := by
            funext x
            dsimp only [lo32]
            rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
            simp only [i.isLt, decide_true, Bool.true_and]
          rw [heq]
          exact ⟨⟨32 + i.val, by omega⟩, rfl⟩
        exact hlo32_bit.trans
          ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_left)
      exact hlo32_in
    · exact ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right).trans
        Set.subset_union_left
    · exact ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right).trans
        Set.subset_union_left

  -- [s5] Compose full decorationSeed circuit synthesis at cost 29932
  have hcoord_eq : ∀ (a b : u64),
      (16 : u64) * chunkX * a + (16 : u64) * chunkZ * b =
        (a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4 := by
    intro a b
    apply BitVec.eq_of_toNat_eq
    have h16 : ((16 : u64).toNat) = 16 := rfl
    have hpow64 : (2 ^ 64 : Nat) = 16 * 2 ^ 60 := by norm_num
    have hlhs : ((16 : u64) * chunkX * a + (16 : u64) * chunkZ * b).toNat =
        16 * ((chunkX.toNat * a.toNat + chunkZ.toNat * b.toNat) % 2 ^ 60) := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
        Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod,
        show 16 * chunkX.toNat * a.toNat + 16 * chunkZ.toNat * b.toNat =
          16 * (chunkX.toNat * a.toNat + chunkZ.toNat * b.toNat) by ring,
        hpow64, Nat.mul_mod_mul_left]
    have hrhs : ((a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4).toNat =
        16 * ((chunkX.toNat * a.toNat + chunkZ.toNat * b.toNat) % 2 ^ 60) := by
      rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero,
        Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 4), show (2 ^ 4 : Nat) = 16 by norm_num]
      congr 1
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate, BitVec.toNat_setWidth]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
        Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod,
        ← Nat.add_mod]
      congr 1; ring
    rw [hlhs, hrhs]

  let wFn : (Fin 64 → Bool) → u64 := fun x => bvOfFn x
  have hwFn_sub : bvBits wFn ⊆ Cslib.Circuits.inputs 64 := by
    rintro _ ⟨i, rfl⟩
    dsimp only [wFn]
    have heq : (fun x : Fin 64 → Bool => (bvOfFn x).getLsbD i.val) = fun x => x i := by
      funext x
      rw [getLsbD_bvOfFn]
      simp only [i.isLt, ↓reduceDIte]
    rw [heq]
    exact ⟨i, rfl⟩

  let s0Fn := fun x => xSetSeed (wFn x)
  let r1Fn := fun x => nextLongJ (s0Fn x)
  let r2Fn := fun x => nextLongJ (r1Fn x).2
  let aFn : (Fin 64 → Bool) → u64 := fun x => (r1Fn x).1 ||| 1
  let bFn : (Fin 64 → Bool) → u64 := fun x => (r2Fn x).1 ||| 1
  let p1Fn : (Fin 64 → Bool) → BitVec 60 := fun x => (aFn x).truncate 60 * chunkX.truncate 60
  let p2Fn : (Fin 64 → Bool) → BitVec 60 := fun x => (bFn x).truncate 60 * chunkZ.truncate 60
  let sum60Fn : (Fin 64 → Bool) → BitVec 60 := fun x => p1Fn x + p2Fn x
  let outFn : (Fin 64 → Bool) → u64 := fun x => decorationSeed (wFn x) chunkX chunkZ

  have hstep_consts : Cslib.Circuits.Synthesis gf2Interp (Cslib.Circuits.inputs 64)
      ({constF 64} ∪ {constT 64}) 2 :=
    (hsyn_const false).union (hsyn_const true)

  have hstep_seed : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪ ({constF 64} ∪ {constT 64}))
      (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2)) 18210 :=
    hsyn_xSetSeed
      (hwFn_sub.trans Set.subset_union_left)
      (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))

  have h01 := hstep_consts.comp hstep_seed

  have hstep_nj1 : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        (({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))))
      (bvBits (fun x => (r1Fn x).1) ∪
        (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2))) 1794 :=
    hsyn_nextLongJ
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
      ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right)
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))

  have h012 := h01.comp hstep_nj1

  have hstep_nj2 : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        ((({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))) ∪
        (bvBits (fun x => (r1Fn x).1) ∪
          (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2)))))
      (bvBits (fun x => (r2Fn x).1) ∪
        (bvBits (fun x => (r2Fn x).2.1) ∪ bvBits (fun x => (r2Fn x).2.2))) 1794 :=
    hsyn_nextLongJ
      (((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right).trans
        Set.subset_union_right)
      (((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right).trans
        Set.subset_union_right)
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))))

  have h0123 := h012.comp hstep_nj2

  have hstep_p1 : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        (((({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))) ∪
        (bvBits (fun x => (r1Fn x).1) ∪
          (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2)))) ∪
        (bvBits (fun x => (r2Fn x).1) ∪
          (bvBits (fun x => (r2Fn x).2.1) ∪ bvBits (fun x => (r2Fn x).2.2)))))
      (bvBits p1Fn) (mulConstCost 60) := by
    have hF' : constF 64 ∈ _ := by
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    have hT' : constT 64 ∈ _ := by
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    have hr1' : bvBits (fun x => (r1Fn x).1) ⊆ _ :=
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_left).trans Set.subset_union_right
    exact hsyn_bvMulConst (hbvBits_truncate (hbvBits_orOne hr1' hT') (by omega)) hF' (chunkX.truncate 60)

  have h01234 := h0123.comp hstep_p1

  have hstep_p2 : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        ((((({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))) ∪
        (bvBits (fun x => (r1Fn x).1) ∪
          (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2)))) ∪
        (bvBits (fun x => (r2Fn x).1) ∪
          (bvBits (fun x => (r2Fn x).2.1) ∪ bvBits (fun x => (r2Fn x).2.2)))) ∪
        bvBits p1Fn))
      (bvBits p2Fn) (mulConstCost 60) := by
    have hF' : constF 64 ∈ _ := by
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
    have hT' : constT 64 ∈ _ := by
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    have hr2' : bvBits (fun x => (r2Fn x).1) ⊆ _ :=
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_left).trans Set.subset_union_right
    exact hsyn_bvMulConst (hbvBits_truncate (hbvBits_orOne hr2' hT') (by omega)) hF' (chunkZ.truncate 60)

  have h012345 := h01234.comp hstep_p2

  have hstep_sum60 : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        (((((({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))) ∪
        (bvBits (fun x => (r1Fn x).1) ∪
          (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2)))) ∪
        (bvBits (fun x => (r2Fn x).1) ∪
          (bvBits (fun x => (r2Fn x).2.1) ∪ bvBits (fun x => (r2Fn x).2.2)))) ∪
        bvBits p1Fn) ∪
        bvBits p2Fn))
      (bvBits sum60Fn) (addCost 60) :=
    hsyn_bvAdd
      ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)

  have h0123456 := h012345.comp hstep_sum60

  have hstep_out : Cslib.Circuits.Synthesis gf2Interp
      (Cslib.Circuits.inputs 64 ∪
        ((((((({constF 64} ∪ {constT 64}) ∪
          (bvBits (fun x => (s0Fn x).1) ∪ bvBits (fun x => (s0Fn x).2))) ∪
        (bvBits (fun x => (r1Fn x).1) ∪
          (bvBits (fun x => (r1Fn x).2.1) ∪ bvBits (fun x => (r1Fn x).2.2)))) ∪
        (bvBits (fun x => (r2Fn x).1) ∪
          (bvBits (fun x => (r2Fn x).2.1) ∪ bvBits (fun x => (r2Fn x).2.2)))) ∪
        bvBits p1Fn) ∪
        bvBits p2Fn) ∪
        bvBits sum60Fn))
      (bvBits outFn) 64 := by
    have hout_eq : outFn = fun x => (sum60Fn x ++ 0#4) ^^^ wFn x := by
      funext x
      change ((16 : u64) * chunkX * aFn x + (16 : u64) * chunkZ * bFn x) ^^^ wFn x = _
      rw [hcoord_eq (aFn x) (bFn x)]
    rw [hout_eq]
    have hF' : constF 64 ∈ _ := by
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))))
    exact hsyn_xorVec
      (@hbvBits_append 64 60 4 _ sum60Fn (fun _ => 0#4)
        (Set.subset_union_right.trans Set.subset_union_right) (hbvBits_zero hF'))
      (hwFn_sub.trans Set.subset_union_left)

  have hsyn_full : Cslib.Circuits.Synthesis gf2Interp (Cslib.Circuits.inputs 64)
      (bvBits outFn) 29932 :=
    (h0123456.trans hstep_out).mono Set.Subset.rfl Set.Subset.rfl
      (by rw [hmulConstCost60, haddCost60])

  -- [s6] Extract Gf2Circuit and lift gate-by-gate to LUTCircuit
  obtain ⟨d, hd_comp, hd_size⟩ := Cslib.Circuits.Synthesis.exists_circuit_outputs hsyn_full

  let liftProg : ∀ {n g : Nat},
      Cslib.Circuits.Program gf2Sig n g → Cslib.Circuits.Program affineLUTSig n g :=
    fun p => p.rec .empty (fun _ l acc => .gate acc ⟨.gate l.op, l.wires⟩)

  have hlift_cost : ∀ {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g),
      (liftProg p).cost affineLUTCost = g := by
    intro n g p
    induction p with
    | empty => rfl
    | gate p l ih =>
      change ((liftProg p).gate ⟨.gate l.op, l.wires⟩).cost affineLUTCost = _
      rw [Cslib.Circuits.Program.cost_gate, ih]
      rfl

  have hlift_eval : ∀ {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g) (x : Fin n → Bool),
      (liftProg p).eval affineLUTInterp x = p.eval gf2Interp x := by
    intro n g p x
    induction p with
    | empty => rfl
    | gate p l ih =>
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · change ((liftProg p).gate ⟨.gate l.op, l.wires⟩).eval affineLUTInterp x _ = _
        rw [Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Program.eval_gate_last, ih]
        rfl
      · change ((liftProg p).gate ⟨.gate l.op, l.wires⟩).eval affineLUTInterp x _ = _
        rw [Cslib.Circuits.Program.eval_gate_castSucc, Cslib.Circuits.Program.eval_gate_castSucc, ih]

  have hlift_trace : ∀ {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g) (x : Fin n → Bool),
      (liftProg p).trace affineLUTInterp x = p.trace gf2Interp x := by
    intro n g p x
    funext w
    cases w with
    | input i => rfl
    | gate j => exact congrFun (hlift_eval p x) j

  refine ⟨⟨liftProg d.program, d.outputs⟩, ?_, fun w => ?_⟩
  · change (liftProg d.program).cost affineLUTCost ≤ 31000
    rw [hlift_cost]
    omega
  · let x : Fin 64 → Bool := fun i => w.getLsbD i.val
    have hbv : bvOfFn x = w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_bvOfFn]
      simp only [hi, ↓reduceDIte, x]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bvOfFn]
    simp only [hi, ↓reduceDIte]
    have hev : (Cslib.Circuits.Circuit.eval ⟨liftProg d.program, d.outputs⟩ affineLUTInterp x) ⟨i, hi⟩ =
        d.eval gf2Interp x ⟨i, hi⟩ :=
      congrFun (hlift_trace d.program x) (d.outputs ⟨i, hi⟩)
    rw [hev, hd_comp x]
    dsimp only [outFn, wFn]
    rw [hbv]
-- [END_PROOF]