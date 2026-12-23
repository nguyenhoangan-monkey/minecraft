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
  -- =========================================================================
  -- 0. Local vocabulary: bit-sets, analytic cost functions, GF(2) primitives
  -- =========================================================================
  let bvBits {n w : Nat} (v : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
    Set.range fun i : Fin w => fun x => (v x).getLsbD i.val
  let addCost : Nat → Nat := fun w =>
    if w = 0 then 0 else if w = 1 then 1 else 5 * w - 6
  let mulLoopCost : Nat → Nat → Nat := fun w =>
    Nat.rec 0 (fun k acc => acc + addCost (w - 3 * k))
  let mulConstCost : Nat → Nat := fun w =>
    addCost (w - 1) + 2 * addCost (w - 2) + mulLoopCost w ((w + 2) / 3)

  have h_addCost_mono : ∀ {a b : Nat}, a ≤ b → addCost a ≤ addCost b := by
    intro a b hab
    dsimp only [addCost]
    split_ifs <;> omega

  have h_addCost_32 : addCost 32 = 154 := by decide
  have h_addCost_60 : addCost 60 = 294 := by decide
  have h_addCost_64 : addCost 64 = 314 := by decide
  have h_mulConstCost_64 : mulConstCost 64 = 4362 := by decide
  have h_mulConstCost_60 : mulConstCost 60 = 3887 := by decide

  -- Primitive 1-gate GF(2) synthesis rules
  have h_syn_const : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)} (b : Bool),
      Cslib.Circuits.Synthesis gf2Interp s {fun _ => b} 1 := by
    intro n s b
    have h := Cslib.Circuits.Synthesis.gate (I := gf2Interp) (s := s)
      (Gf2Op.const b) Fin.elim0 (fun i => i.elim0)
    simpa [gf2Interp] using h

  have h_syn_xor : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Cslib.Circuits.Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
    intro n s f g hf hg
    have h := Cslib.Circuits.Synthesis.gate (I := gf2Interp) (s := s) Gf2Op.xor
      (fun i : Fin 2 => if i.val = 0 then f else g)
      (fun i => by fin_cases i <;> simp [hf, hg])
    have heq : (fun x => gf2Interp Gf2Op.xor fun i : Fin 2 => (if i.val = 0 then f else g) x) =
        (fun x => f x ^^ g x) := by
      funext x; rfl
    simpa only [heq] using h

  have h_syn_and : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Cslib.Circuits.Synthesis gf2Interp s {fun x => f x && g x} 1 := by
    intro n s f g hf hg
    have h := Cslib.Circuits.Synthesis.gate (I := gf2Interp) (s := s) Gf2Op.and
      (fun i : Fin 2 => if i.val = 0 then f else g)
      (fun i => by fin_cases i <;> simp [hf, hg])
    have heq : (fun x => gf2Interp Gf2Op.and fun i : Fin 2 => (if i.val = 0 then f else g) x) =
        (fun x => f x && g x) := by
      funext x; rfl
    simpa only [heq] using h

  -- Bitwise vector XOR at cost w
  have h_syn_xorVec : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (u v : (Fin n → Bool) → BitVec w),
      bvBits u ⊆ s → bvBits v ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => u x ^^^ v x) w := by
    intro n w s u v hu hv
    have hfam := Cslib.Circuits.Synthesis.family (I := gf2Interp) (s := s)
      (fun i : Fin w => fun x => (u x ^^^ v x).getLsbD i.val) (fun _ => 1) fun i => by
        have hbit : (fun x => (u x ^^^ v x).getLsbD i.val) =
            (fun x => (u x).getLsbD i.val ^^ (v x).getLsbD i.val) := by
          funext x; exact BitVec.getLsbD_xor
        rw [hbit]
        exact h_syn_xor (hu ⟨i, rfl⟩) (hv ⟨i, rfl⟩)
    simpa [bvBits] using hfam

  -- Zero-cost subset inclusions for constants, shifts, rotations, slices, concat, OR-1
  have h_bits_const : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)} (k : BitVec w),
      (fun _ : Fin n → Bool => false) ∈ s → (fun _ : Fin n → Bool => true) ∈ s →
      bvBits (fun _ : Fin n → Bool => k) ⊆ s := by
    rintro n w s k h0 h1 _ ⟨i, rfl⟩
    cases hb : k.getLsbD i.val
    · simpa [hb] using h0
    · simpa [hb] using h1

  have h_bits_zero : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)},
      (fun _ : Fin n → Bool => false) ∈ s →
      bvBits (fun _ : Fin n → Bool => (0#w)) ⊆ s := by
    rintro n w s h0 _ ⟨i, rfl⟩
    simpa using h0

  have h_bits_shr : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → BitVec w) (r : Nat),
      bvBits v ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      bvBits (fun x => v x >>> r) ⊆ s := by
    rintro n w s v r hv h0 _ ⟨i, rfl⟩
    by_cases h : r + i.val < w
    · have heq : (fun x => (v x >>> r).getLsbD i.val) = fun x => (v x).getLsbD (r + i.val) := by
        funext x; exact BitVec.getLsbD_ushiftRight (v x) r i.val
      rw [heq]
      exact hv ⟨⟨r + i.val, h⟩, rfl⟩
    · have heq : (fun x => (v x >>> r).getLsbD i.val) = fun _ => false := by
        funext x
        rw [BitVec.getLsbD_ushiftRight]
        exact BitVec.getLsbD_ge (v x) (r + i.val) (by omega)
      rw [heq]
      exact h0

  have h_bits_shl : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → BitVec w) (r : Nat),
      bvBits v ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      bvBits (fun x => v x <<< r) ⊆ s := by
    rintro n w s v r hv h0 _ ⟨i, rfl⟩
    by_cases h : i.val < r
    · have heq : (fun x => (v x <<< r).getLsbD i.val) = fun _ => false := by
        funext x; simp [BitVec.getLsbD_shiftLeft, i.isLt, h]
      rw [heq]
      exact h0
    · have heq : (fun x => (v x <<< r).getLsbD i.val) = fun x => (v x).getLsbD (i.val - r) := by
        funext x; simp [BitVec.getLsbD_shiftLeft, i.isLt, h]
      rw [heq]
      exact hv ⟨⟨i.val - r, by omega⟩, rfl⟩

  have h_bits_rotl : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → u64) (r : Nat), 0 < r → r < 64 →
      bvBits v ⊆ s → bvBits (fun x => rotl (v x) r) ⊆ s := by
    rintro n s v r hr0 hr64 hv _ ⟨i, rfl⟩
    by_cases h : i.val < r
    · have heq : (fun x => (rotl (v x) r).getLsbD i.val) =
          fun x => (v x).getLsbD (64 - r + i.val) := by
        funext x
        simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight, i.isLt, h, decide_true, Bool.not_true,
          Bool.false_and, Bool.and_false, Bool.false_or]
      rw [heq]
      exact hv ⟨⟨64 - r + i.val, by omega⟩, rfl⟩
    · have heq : (fun x => (rotl (v x) r).getLsbD i.val) =
          fun x => (v x).getLsbD (i.val - r) := by
        funext x
        have hge : 64 ≤ 64 - r + i.val := by omega
        simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight, i.isLt, h, decide_true, decide_false,
          Bool.not_false, Bool.true_and, BitVec.getLsbD_ge (v x) _ hge, Bool.or_false]
      rw [heq]
      exact hv ⟨⟨i.val - r, by omega⟩, rfl⟩

  have h_bits_truncate : ∀ {n w k : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → BitVec w), k ≤ w →
      bvBits v ⊆ s → bvBits (fun x => (v x).truncate k) ⊆ s := by
    rintro n w k s v hkw hv _ ⟨i, rfl⟩
    have heq : (fun x => ((v x).truncate k).getLsbD i.val) = fun x => (v x).getLsbD i.val := by
      funext x; simp [BitVec.truncate, BitVec.getLsbD_setWidth, i.isLt]
    rw [heq]
    exact hv ⟨⟨i.val, by omega⟩, rfl⟩

  have h_bits_extract : ∀ {n w sh len : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → BitVec w), sh + len ≤ w →
      bvBits v ⊆ s → bvBits (fun x => (v x).extractLsb' sh len) ⊆ s := by
    rintro n w sh len s v hle hv _ ⟨i, rfl⟩
    have heq : (fun x => ((v x).extractLsb' sh len).getLsbD i.val) =
        fun x => (v x).getLsbD (sh + i.val) := by
      funext x; simp [BitVec.getLsbD_extractLsb', i.isLt]
    rw [heq]
    exact hv ⟨⟨sh + i.val, by omega⟩, rfl⟩

  have h_bits_append : ∀ {n w₁ w₂ : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (hi : (Fin n → Bool) → BitVec w₁) (lo : (Fin n → Bool) → BitVec w₂),
      bvBits hi ⊆ s → bvBits lo ⊆ s →
      bvBits (fun x => hi x ++ lo x) ⊆ s := by
    rintro n w₁ w₂ s hi lo hhi hlo _ ⟨i, rfl⟩
    by_cases h : i.val < w₂
    · have heq : (fun x => (hi x ++ lo x).getLsbD i.val) = fun x => (lo x).getLsbD i.val := by
        funext x; simp [BitVec.getLsbD_append, h]
      rw [heq]
      exact hlo ⟨⟨i.val, h⟩, rfl⟩
    · have heq : (fun x => (hi x ++ lo x).getLsbD i.val) = fun x => (hi x).getLsbD (i.val - w₂) := by
        funext x; simp [BitVec.getLsbD_append, h]
      rw [heq]
      exact hhi ⟨⟨i.val - w₂, by omega⟩, rfl⟩

  have h_bits_or_one : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → u64),
      bvBits v ⊆ s → (fun _ : Fin n → Bool => true) ∈ s →
      bvBits (fun x => v x ||| 1) ⊆ s := by
    rintro n s v hv h1 _ ⟨i, rfl⟩
    by_cases h0 : i.val = 0
    · have heq : (fun x => (v x ||| 1).getLsbD i.val) = fun _ => true := by
        funext x; rw [h0]; simp [BitVec.getLsbD_or]
      rw [heq]
      exact h1
    · have heq : (fun x => (v x ||| 1).getLsbD i.val) = fun x => (v x).getLsbD i.val := by
        funext x
        have h1bit : (1 : u64).getLsbD i.val = false := by
          rw [← BitVec.testBit_toNat]
          simp [Nat.testBit_one_eq_true_iff_self_eq_zero, h0]
        simp [BitVec.getLsbD_or, h1bit]
      rw [heq]
      exact hv ⟨i, rfl⟩

  -- =========================================================================
  -- 1. [s1] Ripple-carry adder: synthesis_bvAdd at cost addCost w
  -- =========================================================================
  have h_full_adder : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (a b c : (Fin n → Bool) → Bool), a ∈ s → b ∈ s → c ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        {fun x => a x ^^ (b x ^^ c x), fun x => (a x).atLeastTwo (b x) (c x)} 5 := by
    intro n s a b c ha hb hc
    let t : (Fin n → Bool) → Bool := fun x => a x ^^ c x
    let p : (Fin n → Bool) → Bool := fun x => b x ^^ c x
    let sumFn : (Fin n → Bool) → Bool := fun x => t x ^^ b x
    let q : (Fin n → Bool) → Bool := fun x => t x && p x
    let coutFn : (Fin n → Bool) → Bool := fun x => c x ^^ q x
    have hsum_eq : sumFn = fun x => a x ^^ (b x ^^ c x) := by
      funext x; dsimp only [sumFn, t]
      cases a x <;> cases b x <;> cases c x <;> rfl
    have hcout_eq : coutFn = fun x => (a x).atLeastTwo (b x) (c x) := by
      funext x; dsimp only [coutFn, q, t, p]
      cases a x <;> cases b x <;> cases c x <;> rfl
    have h1 : Cslib.Circuits.Synthesis gf2Interp s {t} 1 := h_syn_xor ha hc
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ {t}) {p} 1 :=
      h_syn_xor (Set.mem_union_left _ hb) (Set.mem_union_left _ hc)
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ ({t} ∪ {p})) {sumFn} 1 :=
      h_syn_xor (Set.mem_union_right _ (Set.mem_union_left _ rfl)) (Set.mem_union_left _ hb)
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (({t} ∪ {p}) ∪ {sumFn})) {q} 1 :=
      h_syn_and
        (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))
        (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    have h5 : Cslib.Circuits.Synthesis gf2Interp
        (s ∪ ((({t} ∪ {p}) ∪ {sumFn}) ∪ {q})) {coutFn} 1 :=
      h_syn_xor (Set.mem_union_left _ hc) (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    have hall := (((h1.comp h2).comp h3).comp h4).comp h5
    refine hall.mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · rw [← hsum_eq]; simp
    · rw [← hcout_eq]; simp

  have synthesis_bvAdd : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (u v : (Fin n → Bool) → BitVec w),
      bvBits u ⊆ s → bvBits v ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => u x + v x) (addCost w) := by
    intro n w s u v hu hv
    by_cases hw0 : w = 0
    · subst hw0
      refine Cslib.Circuits.Synthesis.of_subset ?_
      rintro _ ⟨i, _⟩; exact Fin.elim0 i
    by_cases hw1 : w = 1
    · subst hw1
      have hcost : addCost 1 = 1 := by decide
      rw [hcost]
      have hbit0 : (fun x => (u x + v x).getLsbD 0) =
          fun x => (u x).getLsbD 0 ^^ (v x).getLsbD 0 := by
        funext x
        rw [BitVec.getLsbD_add (by omega : 0 < 1), BitVec.carry_zero]
        cases (u x).getLsbD 0 <;> cases (v x).getLsbD 0 <;> rfl
      have hrange : bvBits (fun x => u x + v x) = {fun x => (u x).getLsbD 0 ^^ (v x).getLsbD 0} := by
        ext f
        simp only [bvBits, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          have hi0 : i.val = 0 := by omega
          rw [hi0, hbit0]
        · rintro rfl
          exact ⟨⟨0, by omega⟩, hbit0.symm⟩
      rw [hrange]
      exact h_syn_xor (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩)
    -- General case: w ≥ 2
    have hw2 : 2 ≤ w := by omega
    let sumBelow (k : Nat) : Set ((Fin n → Bool) → Bool) :=
      { f | ∃ i : Fin w, i.val < k ∧ f = fun x => (u x + v x).getLsbD i.val }
    let carryFn (k : Nat) : (Fin n → Bool) → Bool :=
      fun x => BitVec.carry k (u x) (v x) false
    have hloop : ∀ k : Nat, 1 ≤ k → k ≤ w - 1 →
        Cslib.Circuits.Synthesis gf2Interp s (sumBelow k ∪ {carryFn k}) (5 * k - 3) := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0
          -- Half adder for bit 0 (2 gates)
          have hs0_eq : (fun x => (u x + v x).getLsbD 0) =
              fun x => (u x).getLsbD 0 ^^ (v x).getLsbD 0 := by
            funext x
            rw [BitVec.getLsbD_add (by omega : 0 < w), BitVec.carry_zero]
            cases (u x).getLsbD 0 <;> cases (v x).getLsbD 0 <;> rfl
          have hc1_eq : carryFn 1 = fun x => (u x).getLsbD 0 && (v x).getLsbD 0 := by
            funext x
            dsimp only [carryFn]
            rw [BitVec.carry_succ, BitVec.carry_zero]
            cases (u x).getLsbD 0 <;> cases (v x).getLsbD 0 <;> rfl
          have ha := h_syn_xor (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩)
          have hb := h_syn_and (hu ⟨⟨0, by omega⟩, rfl⟩) (hv ⟨⟨0, by omega⟩, rfl⟩)
          refine (ha.union hb).mono Set.Subset.rfl ?_ (by omega)
          intro f hf
          rcases hf with ⟨i, hi, rfl⟩ | hf
          · have hi0 : i.val = 0 := by omega
            left; rw [hi0, hs0_eq]; rfl
          · right; rw [Set.mem_singleton_iff] at hf; rw [hf, hc1_eq]; rfl
        · -- Step from k to k + 1 using 5-gate full adder on bit k
          have hprev := ih (by omega) (by omega)
          have hfa := h_full_adder
            (s := s ∪ (sumBelow k ∪ {carryFn k}))
            (fun x => (u x).getLsbD k)
            (fun x => (v x).getLsbD k)
            (carryFn k)
            (Set.mem_union_left _ (hu ⟨⟨k, by omega⟩, rfl⟩))
            (Set.mem_union_left _ (hv ⟨⟨k, by omega⟩, rfl⟩))
            (Set.mem_union_right _ (Set.mem_union_right _ rfl))
          have hsk_eq : (fun x => (u x + v x).getLsbD k) =
              fun x => (u x).getLsbD k ^^ ((v x).getLsbD k ^^ carryFn k x) := by
            funext x; exact BitVec.getLsbD_add (by omega : k < w) (u x) (v x)
          have hck_eq : carryFn (k + 1) =
              fun x => ((u x).getLsbD k).atLeastTwo ((v x).getLsbD k) (carryFn k x) := by
            funext x; exact BitVec.carry_succ k (u x) (v x) false
          refine (hprev.comp hfa).mono Set.Subset.rfl ?_ (by omega)
          intro f hf
          rcases hf with ⟨i, hi, rfl⟩ | hf
          · by_cases hik : i.val < k
            · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨i, hik, rfl⟩)
            · have hik_eq : i.val = k := by omega
              rw [hik_eq, hsk_eq]
              exact Set.mem_union_right _ (Set.mem_insert _ _)
          · rw [Set.mem_singleton_iff] at hf
            rw [hf, hck_eq]
            exact Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)
    -- Final top bit (w - 1): 2 XORs
    have hpre := hloop (w - 1) (by omega) le_rfl
    let sPre := s ∪ (sumBelow (w - 1) ∪ {carryFn (w - 1)})
    let topHalf : (Fin n → Bool) → Bool := fun x => (v x).getLsbD (w - 1) ^^ carryFn (w - 1) x
    let topBit : (Fin n → Bool) → Bool := fun x => (u x).getLsbD (w - 1) ^^ topHalf x
    have htop1 : Cslib.Circuits.Synthesis gf2Interp sPre {topHalf} 1 :=
      h_syn_xor
        (Set.mem_union_left _ (hv ⟨⟨w - 1, by omega⟩, rfl⟩))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    have htop2 : Cslib.Circuits.Synthesis gf2Interp (sPre ∪ {topHalf}) {topBit} 1 :=
      h_syn_xor
        (Set.mem_union_left _ (Set.mem_union_left _ (hu ⟨⟨w - 1, by omega⟩, rfl⟩)))
        (Set.mem_union_right _ rfl)
    have htop_eq : (fun x => (u x + v x).getLsbD (w - 1)) = topBit := by
      funext x
      exact BitVec.getLsbD_add (by omega : w - 1 < w) (u x) (v x)
    have hcost_eq : (5 * (w - 1) - 3) + (1 + 1) ≤ addCost w := by
      dsimp only [addCost]; split_ifs <;> omega
    refine (hpre.comp (htop1.comp htop2)).mono Set.Subset.rfl ?_ hcost_eq
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < w - 1
    · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨i, hi, rfl⟩)
    · have hi_eq : i.val = w - 1 := by omega
      rw [hi_eq, htop_eq]
      exact Set.mem_union_right _ (Set.mem_union_right _ rfl)

  -- =========================================================================
  -- 2. [s2] Radix-8 constant multiplier: synthesis_bvMulConst at mulConstCost w
  -- =========================================================================
  have h_shift_add_bits : ∀ {w : Nat} (a t : BitVec w) (sh : Nat), sh < w →
      ∀ i : Nat, i < w →
        (a + (t <<< sh)).getLsbD i =
          if i < sh then a.getLsbD i
          else (a.extractLsb' sh (w - sh) + t.truncate (w - sh)).getLsbD (i - sh) := by
    intro w a t sh hsh i hi
    set r := w - sh with hr_def
    have hrw : sh + r = w := by omega
    have hpow : 2 ^ sh * 2 ^ r = 2 ^ w := by rw [← Nat.pow_add, hrw]
    set q := a.toNat / 2 ^ sh
    set rem := a.toNat % 2 ^ sh
    have hrem_lt : rem < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    have hq_lt : q < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [hpow]; exact a.isLt)
    have ha_eq : a.toNat = 2 ^ sh * q + rem := (Nat.div_add_mod a.toNat (2 ^ sh)).symm
    have hext_bv : a.extractLsb' sh r = BitVec.ofNat r q := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
      simp only [hj, decide_true, Bool.true_and, ← BitVec.testBit_toNat, ha_eq]
      rw [Nat.testBit_two_pow_mul_add q hrem_lt (sh + j)]
      simp [show ¬ (sh + j < sh) by omega, Nat.add_sub_cancel_left]
    have hext_toNat : (a.extractLsb' sh r).toNat = q := by
      rw [hext_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
    have htrunc_toNat : (t.truncate r).toNat = t.toNat % 2 ^ r := by
      simp [BitVec.truncate, BitVec.toNat_setWidth]
    have htsh_toNat : (t <<< sh).toNat = 2 ^ sh * (t.toNat % 2 ^ r) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, ← hpow, Nat.mul_mod_mul_left]
    set S := (a.extractLsb' sh r + t.truncate r).toNat
    have hS_lt : S < 2 ^ r := (a.extractLsb' sh r + t.truncate r).isLt
    have hS_eq : S = (q + t.toNat % 2 ^ r) % 2 ^ r := by
      dsimp only [S]
      rw [BitVec.toNat_add, hext_toNat, htrunc_toNat]
    have hsum_lt : 2 ^ sh * S + rem < 2 ^ w := by
      have h1 : 2 ^ sh * S + rem < 2 ^ sh * S + 2 ^ sh := Nat.add_lt_add_left hrem_lt _
      have h2 : 2 ^ sh * S + 2 ^ sh = 2 ^ sh * (S + 1) := by ring
      have h3 : 2 ^ sh * (S + 1) ≤ 2 ^ sh * 2 ^ r := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsum_toNat : (a + (t <<< sh)).toNat = 2 ^ sh * S + rem := by
      rw [BitVec.toNat_add, ha_eq, htsh_toNat]
      have hdiv : q + t.toNat % 2 ^ r = 2 ^ r * ((q + t.toNat % 2 ^ r) / 2 ^ r) + S := by
        rw [hS_eq]; exact (Nat.div_add_mod _ _).symm
      have hrearr : (2 ^ sh * q + rem) + 2 ^ sh * (t.toNat % 2 ^ r) =
          (2 ^ sh * S + rem) + 2 ^ w * ((q + t.toNat % 2 ^ r) / 2 ^ r) := by
        calc (2 ^ sh * q + rem) + 2 ^ sh * (t.toNat % 2 ^ r)
            = 2 ^ sh * (q + t.toNat % 2 ^ r) + rem := by ring
          _ = 2 ^ sh * (2 ^ r * ((q + t.toNat % 2 ^ r) / 2 ^ r) + S) + rem := by rw [hdiv]
          _ = (2 ^ sh * S + rem) + (2 ^ sh * 2 ^ r) * ((q + t.toNat % 2 ^ r) / 2 ^ r) := by ring
          _ = (2 ^ sh * S + rem) + 2 ^ w * ((q + t.toNat % 2 ^ r) / 2 ^ r) := by rw [hpow]
      rw [hrearr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
    rw [← BitVec.testBit_toNat, hsum_toNat, Nat.testBit_two_pow_mul_add S hrem_lt i]
    split_ifs with hlt
    · rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
      simp [hlt]
    · exact BitVec.testBit_toNat _ _

  have h_syn_shiftAdd : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (acc term : (Fin n → Bool) → BitVec w) (sh : Nat),
      bvBits acc ⊆ s → bvBits term ⊆ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits fun x => acc x + (term x <<< sh)) (addCost (w - sh)) := by
    intro n w s acc term sh hacc hterm
    by_cases hsh : sh < w
    · let aHi : (Fin n → Bool) → BitVec (w - sh) := fun x => (acc x).extractLsb' sh (w - sh)
      let tLo : (Fin n → Bool) → BitVec (w - sh) := fun x => (term x).truncate (w - sh)
      have hsum := synthesis_bvAdd aHi tLo
        (h_bits_extract acc (by omega) hacc)
        (h_bits_truncate term (by omega) hterm)
      have hfull := (Cslib.Circuits.Synthesis.of_subset (I := gf2Interp) (s := s) (t := s)
        Set.Subset.rfl).comp (hsum.mono Set.subset_union_left Set.Subset.rfl le_rfl)
      refine hfull.mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < sh
      · have heq : (fun x => (acc x + (term x <<< sh)).getLsbD i.val) =
            fun x => (acc x).getLsbD i.val := by
          funext x; rw [h_shift_add_bits (acc x) (term x) sh hsh i.val i.isLt]; simp [hi]
        rw [heq]
        exact Set.mem_union_left _ (hacc ⟨i, rfl⟩)
      · have heq : (fun x => (acc x + (term x <<< sh)).getLsbD i.val) =
            fun x => (aHi x + tLo x).getLsbD (i.val - sh) := by
          funext x; rw [h_shift_add_bits (acc x) (term x) sh hsh i.val i.isLt]; simp [hi]
        rw [heq]
        exact Set.mem_union_right _ ⟨⟨i.val - sh, by omega⟩, rfl⟩
    · have hzero : ∀ x : Fin n → Bool, acc x + (term x <<< sh) = acc x := by
        intro x
        have htz : term x <<< sh = 0#w := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp [BitVec.getLsbD_shiftLeft, hi, show i < sh by omega]
        rw [htz, BitVec.add_zero]
      have heq : bvBits (fun x => acc x + (term x <<< sh)) = bvBits acc := by
        simp only [bvBits, hzero]
      rw [heq]
      exact (Cslib.Circuits.Synthesis.of_subset hacc).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

  have h_mul_shift_eq : ∀ {w : Nat} (m sh : Nat) (x : BitVec w),
      (BitVec.ofNat w m * x) <<< sh = BitVec.ofNat w (m * 2 ^ sh) * x := by
    intro w m sh x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (m * 2 ^ sh % 2 ^ w), Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ring

  have synthesis_bvMulConst : ∀ {n w : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → BitVec w) (c : BitVec w),
      bvBits v ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => v x * c) (mulConstCost w) := by
    intro n w s v c hv h0
    let x1 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 1 * v x
    let x3 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 3 * v x
    let x5 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 5 * v x
    let x7 : (Fin n → Bool) → BitVec w := fun x => BitVec.ofNat w 7 * v x
    have hx1_eq : x1 = v := by
      funext x; dsimp only [x1]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod]
    have hx3_eq : x3 = fun x => v x + (v x <<< 1) := by
      funext x; dsimp only [x3]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    have hx5_eq : x5 = fun x => v x + (v x <<< 2) := by
      funext x; dsimp only [x5]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    have hx7_eq : x7 = fun x => x3 x + (v x <<< 2) := by
      funext x; dsimp only [x7, x3]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          ← Nat.add_mod, Nat.mul_mod 7, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    -- Precompute x3, x5, x7
    have hpre3 : Cslib.Circuits.Synthesis gf2Interp s (bvBits x3) (addCost (w - 1)) := by
      rw [hx3_eq]; exact h_syn_shiftAdd v v 1 hv hv
    have hpre5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits x3) (bvBits x5) (addCost (w - 2)) := by
      rw [hx5_eq]
      exact h_syn_shiftAdd v v 2 (hv.trans Set.subset_union_left) (hv.trans Set.subset_union_left)
    have hpre7 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits x3 ∪ bvBits x5)) (bvBits x7)
        (addCost (w - 2)) := by
      rw [hx7_eq]
      exact h_syn_shiftAdd x3 v 2
        (Set.subset_union_left.trans Set.subset_union_right)
        (hv.trans Set.subset_union_left)
    have hpre := (hpre3.comp hpre5).comp hpre7
    let sPre := s ∪ ((bvBits x3 ∪ bvBits x5) ∪ bvBits x7)
    have h_x1_in : bvBits x1 ⊆ sPre := by
      rw [hx1_eq]; exact hv.trans Set.subset_union_left
    have h_x3_in : bvBits x3 ⊆ sPre :=
      (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right
    have h_x5_in : bvBits x5 ⊆ sPre :=
      (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right
    have h_x7_in : bvBits x7 ⊆ sPre :=
      Set.subset_union_right.trans Set.subset_union_right
    -- One radix-8 digit step
    have hdigit : ∀ (acc : (Fin n → Bool) → BitVec w) (d j : Nat), d < 8 →
        Cslib.Circuits.Synthesis gf2Interp (sPre ∪ bvBits acc)
          (bvBits fun x => acc x + BitVec.ofNat w (d * 2 ^ j) * v x) (addCost (w - j)) := by
      intro acc d j hd
      have hacc_in : bvBits acc ⊆ sPre ∪ bvBits acc := Set.subset_union_right
      interval_cases d
      · have heq : (fun x => acc x + BitVec.ofNat w (0 * 2 ^ j) * v x) = acc := by
          funext x; simp
        rw [heq]
        exact (Cslib.Circuits.Synthesis.of_subset hacc_in).mono Set.Subset.rfl Set.Subset.rfl
          (Nat.zero_le _)
      · have heq : (fun x => acc x + BitVec.ofNat w (1 * 2 ^ j) * v x) =
            fun x => acc x + (x1 x <<< j) := by
          funext x; rw [h_mul_shift_eq 1 j (v x)]
        rw [heq]
        exact h_syn_shiftAdd acc x1 j hacc_in (h_x1_in.trans Set.subset_union_left)
      · have heq : (fun x => acc x + BitVec.ofNat w (2 * 2 ^ j) * v x) =
            fun x => acc x + (x1 x <<< (j + 1)) := by
          funext x; rw [h_mul_shift_eq 1 (j + 1) (v x), show 1 * 2 ^ (j + 1) = 2 * 2 ^ j by ring]
        rw [heq]
        exact (h_syn_shiftAdd acc x1 (j + 1) hacc_in (h_x1_in.trans Set.subset_union_left)).mono
          Set.Subset.rfl Set.Subset.rfl (h_addCost_mono (by omega))
      · have heq : (fun x => acc x + BitVec.ofNat w (3 * 2 ^ j) * v x) =
            fun x => acc x + (x3 x <<< j) := by
          funext x; rw [h_mul_shift_eq 3 j (v x)]
        rw [heq]
        exact h_syn_shiftAdd acc x3 j hacc_in (h_x3_in.trans Set.subset_union_left)
      · have heq : (fun x => acc x + BitVec.ofNat w (4 * 2 ^ j) * v x) =
            fun x => acc x + (x1 x <<< (j + 2)) := by
          funext x; rw [h_mul_shift_eq 1 (j + 2) (v x), show 1 * 2 ^ (j + 2) = 4 * 2 ^ j by ring]
        rw [heq]
        exact (h_syn_shiftAdd acc x1 (j + 2) hacc_in (h_x1_in.trans Set.subset_union_left)).mono
          Set.Subset.rfl Set.Subset.rfl (h_addCost_mono (by omega))
      · have heq : (fun x => acc x + BitVec.ofNat w (5 * 2 ^ j) * v x) =
            fun x => acc x + (x5 x <<< j) := by
          funext x; rw [h_mul_shift_eq 5 j (v x)]
        rw [heq]
        exact h_syn_shiftAdd acc x5 j hacc_in (h_x5_in.trans Set.subset_union_left)
      · have heq : (fun x => acc x + BitVec.ofNat w (6 * 2 ^ j) * v x) =
            fun x => acc x + (x3 x <<< (j + 1)) := by
          funext x; rw [h_mul_shift_eq 3 (j + 1) (v x), show 3 * 2 ^ (j + 1) = 6 * 2 ^ j by ring]
        rw [heq]
        exact (h_syn_shiftAdd acc x3 (j + 1) hacc_in (h_x3_in.trans Set.subset_union_left)).mono
          Set.Subset.rfl Set.Subset.rfl (h_addCost_mono (by omega))
      · have heq : (fun x => acc x + BitVec.ofNat w (7 * 2 ^ j) * v x) =
            fun x => acc x + (x7 x <<< j) := by
          funext x; rw [h_mul_shift_eq 7 j (v x)]
        rw [heq]
        exact h_syn_shiftAdd acc x7 j hacc_in (h_x7_in.trans Set.subset_union_left)
    -- Induction on radix-8 windows
    let partialC (k : Nat) : BitVec w := BitVec.ofNat w (c.toNat % 2 ^ (3 * k))
    have hwin : ∀ k : Nat,
        Cslib.Circuits.Synthesis gf2Interp sPre
          (bvBits fun x => partialC k * v x) (mulLoopCost w k) := by
      intro k
      induction k with
      | zero =>
        have h0p : (fun x => partialC 0 * v x) = fun _ => 0#w := by
          funext x; simp [partialC]
        rw [h0p]
        exact Cslib.Circuits.Synthesis.of_subset (h_bits_zero (Set.mem_union_left _ h0))
      | succ k ih =>
        let d := (c.toNat / 2 ^ (3 * k)) % 8
        have hd : d < 8 := Nat.mod_lt _ (by omega)
        have hmod_step : c.toNat % 2 ^ (3 * (k + 1)) =
            c.toNat % 2 ^ (3 * k) + d * 2 ^ (3 * k) := by
          have hpow8 : 2 ^ (3 * (k + 1)) = 2 ^ (3 * k) * 8 := by
            rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]; rfl
          have h1 := (Nat.div_add_mod c.toNat (2 ^ (3 * k))).symm
          have h2 := (Nat.div_add_mod (c.toNat / 2 ^ (3 * k)) 8).symm
          have hlt : c.toNat % 2 ^ (3 * k) + d * 2 ^ (3 * k) < 2 ^ (3 * (k + 1)) := by
            have ha := Nat.mod_lt c.toNat (Nat.two_pow_pos (3 * k))
            have hb : d * 2 ^ (3 * k) ≤ 7 * 2 ^ (3 * k) := Nat.mul_le_mul_right _ (by omega)
            rw [hpow8]; omega
          have hrearr : c.toNat =
              (c.toNat % 2 ^ (3 * k) + d * 2 ^ (3 * k)) +
                2 ^ (3 * (k + 1)) * (c.toNat / 2 ^ (3 * k) / 8) := by
            calc c.toNat = 2 ^ (3 * k) * (c.toNat / 2 ^ (3 * k)) + c.toNat % 2 ^ (3 * k) := h1
              _ = 2 ^ (3 * k) * (8 * (c.toNat / 2 ^ (3 * k) / 8) + d) +
                    c.toNat % 2 ^ (3 * k) := by rw [h2]
              _ = (c.toNat % 2 ^ (3 * k) + d * 2 ^ (3 * k)) +
                    (2 ^ (3 * k) * 8) * (c.toNat / 2 ^ (3 * k) / 8) := by ring
              _ = _ := by rw [hpow8]
          rw [hrearr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hstep_eq : (fun x => partialC (k + 1) * v x) =
            fun x => partialC k * v x + BitVec.ofNat w (d * 2 ^ (3 * k)) * v x := by
          funext x
          dsimp only [partialC]
          rw [hmod_step, BitVec.ofNat_add, BitVec.add_mul]
        rw [hstep_eq]
        exact ih.trans (hdigit (fun x => partialC k * v x) d (3 * k) hd)
    have hfinal_eq : (fun x => partialC ((w + 2) / 3) * v x) = fun x => v x * c := by
      funext x
      have hle : w ≤ 3 * ((w + 2) / 3) := by omega
      have hlt : c.toNat < 2 ^ (3 * ((w + 2) / 3)) :=
        lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) hle)
      dsimp only [partialC]
      rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.mul_comm]
    have hdone := hpre.trans (hwin ((w + 2) / 3))
    rw [hfinal_eq] at hdone
    refine hdone.mono Set.Subset.rfl Set.Subset.rfl ?_
    dsimp only [mulConstCost]; omega

  -- =========================================================================
  -- 3. [s3] xSetSeed synthesis at cost 18210
  -- =========================================================================
  have h_syn_mix64 : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (v : (Fin n → Bool) → u64),
      bvBits v ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s (bvBits fun x => mix64 (v x)) 8916 := by
    intro n s v hv h0
    let v1 : (Fin n → Bool) → u64 := fun x => v x ^^^ (v x >>> 30)
    let v2 : (Fin n → Bool) → u64 := fun x => v1 x * kMix1
    let v3 : (Fin n → Bool) → u64 := fun x => v2 x ^^^ (v2 x >>> 27)
    let v4 : (Fin n → Bool) → u64 := fun x => v3 x * kMix2
    let v5 : (Fin n → Bool) → u64 := fun x => v4 x ^^^ (v4 x >>> 31)
    have h1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits v1) 64 :=
      h_syn_xorVec v (fun x => v x >>> 30) hv (h_bits_shr v 30 hv h0)
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits v1) (bvBits v2) 4362 := by
      rw [← h_mulConstCost_64]
      exact synthesis_bvMulConst v1 kMix1 Set.subset_union_right (Set.mem_union_left _ h0)
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits v2) (bvBits v3) 64 :=
      h_syn_xorVec v2 (fun x => v2 x >>> 27) Set.subset_union_right
        (h_bits_shr v2 27 Set.subset_union_right (Set.mem_union_left _ h0))
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits v3) (bvBits v4) 4362 := by
      rw [← h_mulConstCost_64]
      exact synthesis_bvMulConst v3 kMix2 Set.subset_union_right (Set.mem_union_left _ h0)
    have h5 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits v4) (bvBits v5) 64 :=
      h_syn_xorVec v4 (fun x => v4 x >>> 31) Set.subset_union_right
        (h_bits_shr v4 31 Set.subset_union_right (Set.mem_union_left _ h0))
    exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono Set.Subset.rfl Set.Subset.rfl (by omega)

  have synthesis_xSetSeed : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (w : (Fin n → Bool) → u64),
      bvBits w ⊆ s →
      (fun _ : Fin n → Bool => false) ∈ s →
      (fun _ : Fin n → Bool => true) ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (xSetSeed (w x)).1) ∪ bvBits (fun x => (xSetSeed (w x)).2)) 18210 := by
    intro n s w hw h0 h1
    let sv : (Fin n → Bool) → u64 := fun x => w x ^^^ kSilver
    let lo : (Fin n → Bool) → u64 := fun x => mix64 (sv x)
    let sg : (Fin n → Bool) → u64 := fun x => sv x + kGolden
    let hi : (Fin n → Bool) → u64 := fun x => mix64 (sg x)
    have hs1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits sv) 64 :=
      h_syn_xorVec w (fun _ => kSilver) hw (h_bits_const kSilver h0 h1)
    have hs2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits sv) (bvBits lo) 8916 :=
      h_syn_mix64 sv Set.subset_union_right (Set.mem_union_left _ h0)
    have hs3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits sv ∪ bvBits lo)) (bvBits sg) 314 := by
      rw [← h_addCost_64]
      exact synthesis_bvAdd sv (fun _ => kGolden)
        (Set.subset_union_left.trans Set.subset_union_right)
        (h_bits_const kGolden (Set.mem_union_left _ h0) (Set.mem_union_left _ h1))
    have hs4 : Cslib.Circuits.Synthesis gf2Interp
        (s ∪ ((bvBits sv ∪ bvBits lo) ∪ bvBits sg)) (bvBits hi) 8916 :=
      h_syn_mix64 sg Set.subset_union_right (Set.mem_union_left _ h0)
    refine (((hs1.comp hs2).comp hs3).comp hs4).mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    rcases hf with hf | hf
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hf))
    · exact Set.mem_union_right _ hf

  -- =========================================================================
  -- 4. [s4] next64 and nextLongJ synthesis at cost 820 / 1794
  -- =========================================================================
  have h_syn_next64 : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (lo hi : (Fin n → Bool) → u64),
      bvBits lo ⊆ s → bvBits hi ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (next64.run (lo x, hi x)).1) ∪
          (bvBits (fun x => (next64.run (lo x, hi x)).2.1) ∪
           bvBits (fun x => (next64.run (lo x, hi x)).2.2))) 820 := by
    intro n s lo hi hlo hhi h0
    let sum1 : (Fin n → Bool) → u64 := fun x => lo x + hi x
    let res : (Fin n → Bool) → u64 := fun x => rotl (sum1 x) 17 + lo x
    let hv : (Fin n → Bool) → u64 := fun x => hi x ^^^ lo x
    let t1 : (Fin n → Bool) → u64 := fun x => rotl (lo x) 49 ^^^ hv x
    let lo' : (Fin n → Bool) → u64 := fun x => t1 x ^^^ (hv x <<< 21)
    let hi' : (Fin n → Bool) → u64 := fun x => rotl (hv x) 28
    have h1 : Cslib.Circuits.Synthesis gf2Interp s (bvBits sum1) 314 := by
      rw [← h_addCost_64]; exact synthesis_bvAdd lo hi hlo hhi
    have h2 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits sum1) (bvBits res) 314 := by
      rw [← h_addCost_64]
      exact synthesis_bvAdd (fun x => rotl (sum1 x) 17) lo
        (h_bits_rotl sum1 17 (by omega) (by omega) Set.subset_union_right)
        (hlo.trans Set.subset_union_left)
    have h3 : Cslib.Circuits.Synthesis gf2Interp (s ∪ bvBits res) (bvBits hv) 64 :=
      h_syn_xorVec hi lo (hhi.trans Set.subset_union_left) (hlo.trans Set.subset_union_left)
    have h4 : Cslib.Circuits.Synthesis gf2Interp (s ∪ (bvBits res ∪ bvBits hv)) (bvBits t1) 64 :=
      h_syn_xorVec (fun x => rotl (lo x) 49) hv
        (h_bits_rotl lo 49 (by omega) (by omega) (hlo.trans Set.subset_union_left))
        (Set.subset_union_right.trans Set.subset_union_right)
    have h5 : Cslib.Circuits.Synthesis gf2Interp
        (s ∪ ((bvBits res ∪ bvBits hv) ∪ bvBits t1)) (bvBits lo') 64 :=
      h_syn_xorVec t1 (fun x => hv x <<< 21) Set.subset_union_right
        (h_bits_shl hv 21
          ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
          (Set.mem_union_left _ h0))
    have hall := (((h1.trans h2).comp h3).comp h4).comp h5
    refine hall.mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    rcases hf with hf | hf | hf
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hf))
    · exact Set.mem_union_right _ hf
    · have hhi'_in : bvBits hi' ⊆ bvBits hv :=
        h_bits_rotl hv 28 (by omega) (by omega) Set.Subset.rfl
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (hhi'_in hf)))

  -- Sign-extension combine identity for nextLongJ
  have h_signExt_combine : ∀ (hi32 lo32 : BitVec 32),
      (hi32.signExtend 64 <<< 32) + lo32.signExtend 64 =
        (hi32 + (if lo32.getLsbD 31 then BitVec.allOnes 32 else 0#32)) ++ lo32 := by
    intro hi32 lo32
    apply BitVec.eq_of_toNat_eq
    have hhi_lt := hi32.isLt
    have hlo_lt := lo32.isLt
    have hmsb : lo32.msb = lo32.getLsbD 31 := BitVec.msb_eq_getLsbD_last lo32
    have hhi_se : (hi32.signExtend 64 <<< 32).toNat = hi32.toNat * 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_signExtend,
        BitVec.toNat_setWidth]
      cases hi32.msb <;> simp <;> omega
    have hlo_se : (lo32.signExtend 64).toNat =
        lo32.toNat + if lo32.getLsbD 31 = true then 2 ^ 64 - 2 ^ 32 else 0 := by
      rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hmsb]
      omega
    have happ : ∀ u : BitVec 32, (u ++ lo32).toNat = 2 ^ 32 * u.toNat + lo32.toNat := by
      intro u
      rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt hlo_lt]
    rw [BitVec.toNat_add, hhi_se, hlo_se, happ]
    cases hb : lo32.getLsbD 31
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      omega
    · simp only [hb, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_allOnes]
      omega

  have synthesis_nextLongJ_step : ∀ {n : Nat} {s : Set ((Fin n → Bool) → Bool)}
      (lo hi : (Fin n → Bool) → u64),
      bvBits lo ⊆ s → bvBits hi ⊆ s → (fun _ : Fin n → Bool => false) ∈ s →
      Cslib.Circuits.Synthesis gf2Interp s
        (bvBits (fun x => (nextLongJ.run (lo x, hi x)).1) ∪
          (bvBits (fun x => (nextLongJ.run (lo x, hi x)).2.1) ∪
           bvBits (fun x => (nextLongJ.run (lo x, hi x)).2.2))) 1794 := by
    intro n s lo hi hlo hhi h0
    let p1 := fun x => next64.run (lo x, hi x)
    let r1 : (Fin n → Bool) → u64 := fun x => (p1 x).1
    let lo1 : (Fin n → Bool) → u64 := fun x => (p1 x).2.1
    let hi1 : (Fin n → Bool) → u64 := fun x => (p1 x).2.2
    let p2 := fun x => next64.run (lo1 x, hi1 x)
    let r2 : (Fin n → Bool) → u64 := fun x => (p2 x).1
    let lo2 : (Fin n → Bool) → u64 := fun x => (p2 x).2.1
    let hi2 : (Fin n → Bool) → u64 := fun x => (p2 x).2.2
    let hi32 : (Fin n → Bool) → BitVec 32 := fun x => (r1 x >>> 32).truncate 32
    let lo32 : (Fin n → Bool) → BitVec 32 := fun x => (r2 x >>> 32).truncate 32
    let signMask : (Fin n → Bool) → BitVec 32 := fun x =>
      if (lo32 x).getLsbD 31 then BitVec.allOnes 32 else 0#32
    let hiOut : (Fin n → Bool) → BitVec 32 := fun x => hi32 x + signMask x
    have hstep1 := h_syn_next64 lo hi hlo hhi h0
    have hstep2 := h_syn_next64 lo1 hi1
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
      ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right)
      (Set.mem_union_left _ h0)
    have h12 := hstep1.comp hstep2
    let s12 := s ∪ ((bvBits r1 ∪ (bvBits lo1 ∪ bvBits hi1)) ∪
      (bvBits r2 ∪ (bvBits lo2 ∪ bvBits hi2)))
    have hr1_in : bvBits r1 ⊆ s12 :=
      (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right
    have hr2_in : bvBits r2 ⊆ s12 :=
      (Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right
    have hhi32_in : bvBits hi32 ⊆ s12 :=
      h_bits_truncate _ (by omega) (h_bits_shr r1 32 hr1_in (Set.mem_union_left _ h0))
    have hlo32_in : bvBits lo32 ⊆ s12 :=
      h_bits_truncate _ (by omega) (h_bits_shr r2 32 hr2_in (Set.mem_union_left _ h0))
    have hsm_in : bvBits signMask ⊆ s12 := by
      rintro _ ⟨i, rfl⟩
      have heq : (fun x => (signMask x).getLsbD i.val) = fun x => (lo32 x).getLsbD 31 := by
        funext x
        dsimp only [signMask]
        cases hb : (lo32 x).getLsbD 31 <;> simp [i.isLt]
      rw [heq]
      exact hlo32_in ⟨⟨31, by omega⟩, rfl⟩
    have hcomb : Cslib.Circuits.Synthesis gf2Interp s12 (bvBits hiOut) 154 := by
      rw [← h_addCost_32]
      exact synthesis_bvAdd hi32 signMask hhi32_in hsm_in
    have hval_eq : (fun x => (nextLongJ.run (lo x, hi x)).1) =
        fun x => hiOut x ++ lo32 x := by
      funext x
      exact h_signExt_combine (hi32 x) (lo32 x)
    refine (h12.comp hcomb).mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    rcases hf with hf | hf | hf
    · rw [hval_eq] at hf
      have hlo32_t : bvBits lo32 ⊆
          ((bvBits r1 ∪ (bvBits lo1 ∪ bvBits hi1)) ∪
            (bvBits r2 ∪ (bvBits lo2 ∪ bvBits hi2))) := by
        rintro _ ⟨i, rfl⟩
        have heq : (fun x => (lo32 x).getLsbD i.val) = fun x => (r2 x).getLsbD (32 + i.val) := by
          funext x; simp [lo32, BitVec.truncate, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, i.isLt]
        rw [heq]
        exact Set.mem_union_right _ (Set.mem_union_left _ ⟨⟨32 + i.val, by omega⟩, rfl⟩)
      exact h_bits_append hiOut lo32 Set.subset_union_right (hlo32_t.trans Set.subset_union_left) hf
    · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _
        (Set.mem_union_left _ hf)))
    · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _
        (Set.mem_union_right _ hf)))

  -- =========================================================================
  -- 5. [s5] Compose everything into decorationSeed synthesis at cost 29932
  -- =========================================================================
  have h_coord_eq : ∀ (a b : u64),
      (16 : u64) * chunkX * a + (16 : u64) * chunkZ * b =
        (a.truncate 60 * chunkX.truncate 60 + b.truncate 60 * chunkZ.truncate 60) ++ 0#4 := by
    intro a b
    apply BitVec.eq_of_toNat_eq
    have happ : ∀ u : BitVec 60, (u ++ 0#4).toNat = 16 * u.toNat := by
      intro u
      rw [BitVec.toNat_append, BitVec.toNat_ofNat]
      simp [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [happ, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul]
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hpow : 2 ^ 64 = 16 * 2 ^ 60 := by norm_num
    have h16 : 16 % 2 ^ 64 = 16 := by norm_num
    rw [h16]
    have hmod_term : ∀ (x y : Nat), (16 * x % 2 ^ 64 * y) % 2 ^ 64 = 16 * (y * x % 2 ^ 60) := by
      intro x y
      rw [Nat.mod_mul_mod, Nat.mul_assoc, hpow, Nat.mul_mod_mul_left, Nat.mul_comm x y]
    rw [hmod_term, hmod_term, ← Nat.mul_add, hpow, Nat.mul_mod_mul_left]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    · rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    · rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

  let wFn : (Fin 64 → Bool) → u64 := bvOfFn
  have hwFn_bits : bvBits wFn ⊆ Cslib.Circuits.inputs 64 := by
    rintro _ ⟨i, rfl⟩
    have heq : (fun x : Fin 64 → Bool => (wFn x).getLsbD i.val) = fun x => x i := by
      funext x; simp [wFn, getLsbD_bvOfFn, i.isLt]
    rw [heq]
    exact ⟨i, rfl⟩

  let c0 : (Fin 64 → Bool) → Bool := fun _ => false
  let c1 : (Fin 64 → Bool) → Bool := fun _ => true
  have hstep_consts : Cslib.Circuits.Synthesis gf2Interp (Cslib.Circuits.inputs 64)
      ({c0} ∪ {c1}) 2 :=
    (h_syn_const false).union (h_syn_const true)

  let sC := Cslib.Circuits.inputs 64 ∪ ({c0} ∪ {c1})
  have hc0_in : c0 ∈ sC := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hc1_in : c1 ∈ sC := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hw_in : bvBits wFn ⊆ sC := hwFn_bits.trans Set.subset_union_left

  let lo0 : (Fin 64 → Bool) → u64 := fun x => (xSetSeed (wFn x)).1
  let hi0 : (Fin 64 → Bool) → u64 := fun x => (xSetSeed (wFn x)).2
  have hstep_seed : Cslib.Circuits.Synthesis gf2Interp sC (bvBits lo0 ∪ bvBits hi0) 18210 :=
    synthesis_xSetSeed wFn hw_in hc0_in hc1_in

  let sSeed := sC ∪ (bvBits lo0 ∪ bvBits hi0)
  let r1 := fun x => nextLongJ.run (lo0 x, hi0 x)
  let a0 : (Fin 64 → Bool) → u64 := fun x => (r1 x).1
  let lo1 : (Fin 64 → Bool) → u64 := fun x => (r1 x).2.1
  let hi1 : (Fin 64 → Bool) → u64 := fun x => (r1 x).2.2
  have hstep_nl1 : Cslib.Circuits.Synthesis gf2Interp sSeed
      (bvBits a0 ∪ (bvBits lo1 ∪ bvBits hi1)) 1794 :=
    synthesis_nextLongJ_step lo0 hi0
      (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)
      (Set.mem_union_left _ hc0_in)

  let sNL1 := sSeed ∪ (bvBits a0 ∪ (bvBits lo1 ∪ bvBits hi1))
  let r2 := fun x => nextLongJ.run (lo1 x, hi1 x)
  let b0 : (Fin 64 → Bool) → u64 := fun x => (r2 x).1
  let lo2 : (Fin 64 → Bool) → u64 := fun x => (r2 x).2.1
  let hi2 : (Fin 64 → Bool) → u64 := fun x => (r2 x).2.2
  have hstep_nl2 : Cslib.Circuits.Synthesis gf2Interp sNL1
      (bvBits b0 ∪ (bvBits lo2 ∪ bvBits hi2)) 1794 :=
    synthesis_nextLongJ_step lo1 hi1
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
      ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_right)
      (Set.mem_union_left _ (Set.mem_union_left _ hc0_in))

  let sNL2 := sNL1 ∪ (bvBits b0 ∪ (bvBits lo2 ∪ bvBits hi2))
  let aFn : (Fin 64 → Bool) → u64 := fun x => a0 x ||| 1
  let bFn : (Fin 64 → Bool) → u64 := fun x => b0 x ||| 1
  let a60 : (Fin 64 → Bool) → BitVec 60 := fun x => (aFn x).truncate 60
  let b60 : (Fin 64 → Bool) → BitVec 60 := fun x => (bFn x).truncate 60
  let pa : (Fin 64 → Bool) → BitVec 60 := fun x => a60 x * chunkX.truncate 60
  let pb : (Fin 64 → Bool) → BitVec 60 := fun x => b60 x * chunkZ.truncate 60
  let sum60 : (Fin 64 → Bool) → BitVec 60 := fun x => pa x + pb x
  let prod64 : (Fin 64 → Bool) → u64 := fun x => sum60 x ++ 0#4
  let outFn : (Fin 64 → Bool) → u64 := fun x => prod64 x ^^^ wFn x

  have ha0_in_NL2 : bvBits a0 ⊆ sNL2 :=
    (Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_left
  have hb0_in_NL2 : bvBits b0 ⊆ sNL2 :=
    Set.subset_union_left.trans Set.subset_union_right
  have hc0_in_NL2 : c0 ∈ sNL2 :=
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc0_in))
  have hc1_in_NL2 : c1 ∈ sNL2 :=
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc1_in))

  have hstep_pa : Cslib.Circuits.Synthesis gf2Interp sNL2 (bvBits pa) 3887 := by
    rw [← h_mulConstCost_60]
    exact synthesis_bvMulConst a60 (chunkX.truncate 60)
      (h_bits_truncate aFn (by omega) (h_bits_or_one a0 ha0_in_NL2 hc1_in_NL2))
      hc0_in_NL2

  have hstep_pb : Cslib.Circuits.Synthesis gf2Interp (sNL2 ∪ bvBits pa) (bvBits pb) 3887 := by
    rw [← h_mulConstCost_60]
    exact synthesis_bvMulConst b60 (chunkZ.truncate 60)
      (h_bits_truncate bFn (by omega)
        (h_bits_or_one b0 (hb0_in_NL2.trans Set.subset_union_left)
          (Set.mem_union_left _ hc1_in_NL2)))
      (Set.mem_union_left _ hc0_in_NL2)

  have hstep_sum60 : Cslib.Circuits.Synthesis gf2Interp
      (sNL2 ∪ (bvBits pa ∪ bvBits pb)) (bvBits sum60) 294 := by
    rw [← h_addCost_60]
    exact synthesis_bvAdd pa pb
      (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)

  have hstep_out : Cslib.Circuits.Synthesis gf2Interp
      (sNL2 ∪ ((bvBits pa ∪ bvBits pb) ∪ bvBits sum60)) (bvBits outFn) 64 :=
    h_syn_xorVec prod64 wFn
      (h_bits_append sum60 (fun _ => 0#4)
        Set.subset_union_right
        (h_bits_zero (Set.mem_union_left _ hc0_in_NL2)))
      (hw_in.trans (Set.subset_union_left.trans
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))))

  have hchain : Cslib.Circuits.Synthesis gf2Interp (Cslib.Circuits.inputs 64)
      (bvBits outFn) 29932 := by
    have htail : Cslib.Circuits.Synthesis gf2Interp sNL2 (bvBits outFn) 8132 :=
      (((hstep_pa.comp hstep_pb).comp hstep_sum60).trans hstep_out).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
    have hmid : Cslib.Circuits.Synthesis gf2Interp sSeed (bvBits outFn) 11720 :=
      ((hstep_nl1.comp hstep_nl2).trans htail).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have htop : Cslib.Circuits.Synthesis gf2Interp sC (bvBits outFn) 29930 :=
      (hstep_seed.trans hmid).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    exact (hstep_consts.trans htop).mono Set.Subset.rfl Set.Subset.rfl (by omega)

  have hout_eq : outFn = fun x => decorationSeed (wFn x) chunkX chunkZ := by
    funext x
    dsimp only [outFn, prod64, sum60, pa, pb, a60, b60]
    rw [← h_coord_eq (aFn x) (bFn x)]
    rfl

  rw [hout_eq] at hchain

  -- =========================================================================
  -- 6. [s6] Extract Gf2Circuit and lift gate-by-gate to LUTCircuit
  -- =========================================================================
  obtain ⟨d, hd_comp, hd_size⟩ := Cslib.Circuits.Synthesis.exists_circuit_outputs hchain

  let liftProg : ∀ {n g : Nat},
      Cslib.Circuits.Program gf2Sig n g → Cslib.Circuits.Program affineLUTSig n g :=
    fun p => p.rec .empty (fun _ l ih => .gate ih ⟨.gate l.op, l.wires⟩)

  have hlift_cost : ∀ {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g),
      (liftProg p).cost affineLUTCost = g := by
    intro n g p
    induction p with
    | empty => rfl
    | gate p l ih =>
      show (liftProg p).cost affineLUTCost + affineLUTCost (.gate l.op) = _
      rw [ih]; rfl

  have hlift_eval : ∀ {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g) (x : Fin n → Bool),
      (liftProg p).eval affineLUTInterp x = p.eval gf2Interp x := by
    intro n g p x
    induction p with
    | empty => rfl
    | gate p l ih =>
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · show affineLUTInterp (.gate l.op)
            (Cslib.Circuits.Wire.elim x ((liftProg p).eval affineLUTInterp x) ∘ l.wires) =
          gf2Interp l.op (Cslib.Circuits.Wire.elim x (p.eval gf2Interp x) ∘ l.wires)
        rw [ih]; rfl
      · show (liftProg p).eval affineLUTInterp x j = p.eval gf2Interp x j
        exact congrFun ih j

  refine ⟨⟨liftProg d.program, d.outputs⟩, ?_, fun w => ?_⟩
  · show (liftProg d.program).cost affineLUTCost ≤ 31000
    rw [hlift_cost]
    omega
  · let x : Fin 64 → Bool := fun i => w.getLsbD i.val
    have hwx : wFn x = w := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [wFn, x, getLsbD_bvOfFn, hj]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_bvOfFn]
    simp only [hj, ↓reduceDIte]
    have htrace : (liftProg d.program).trace affineLUTInterp x (d.outputs ⟨j, hj⟩) =
        d.program.trace gf2Interp x (d.outputs ⟨j, hj⟩) := by
      cases d.outputs ⟨j, hj⟩ with
      | input i => rfl
      | gate g => exact congrFun (hlift_eval d.program x) g
    change (liftProg d.program).trace affineLUTInterp x (d.outputs ⟨j, hj⟩) = _
    rw [htrace]
    have hd := congrFun (hd_comp x) ⟨j, hj⟩
    change d.eval gf2Interp x ⟨j, hj⟩ = _
    rw [hd, hwx]
-- [END_PROOF]