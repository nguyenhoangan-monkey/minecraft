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
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- [END_SUBGOALS]

-- [START_PROOF]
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
    JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ)) :=
by
  rcases hc with ⟨cFwd, hcCost, hcEval⟩
  rcases hu with ⟨u1, u2, hu⟩
  let D1 : u64 := rrefD1 u1
  let D2 : u64 := rrefD2 u2
  let D3 : u64 := D1 ^^^ D2
  let recoverLow5 : u64 → u64 := fun o =>
    (o &&& 31#64) ^^^ (if flip4 then 16#64 else 0#64)
  let cosetBase : u64 → Nat → u64 := fun o hi =>
    recoverLow5 o ||| (BitVec.ofNat 64 hi <<< 7)
  let cosetDecode : u64 → Fin (2 ^ 58) → u64 := fun o g =>
    let a := cosetBase o (g.val / 2)
    let x1 := if g.val.testBit 0 then a ^^^ D3 else a
    if f x1 = o then x1
    else if f (x1 ^^^ D1) = o then x1 ^^^ D1
    else x1 ^^^ D2

  -- Bit facts for D1, D2, D3
  have hD1_bits : (∀ j : Nat, j < 5 → D1.getLsbD j = false) ∧
      D1.getLsbD 5 = true ∧ D1.getLsbD 6 = false := by
    have htb : ∀ k : Nat, (1 + 4 * u1.toNat).testBit k =
        if k < 2 then (1 : Nat).testBit k else u1.toNat.testBit (k - 2) := by
      intro k
      rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
      exact Nat.testBit_two_pow_mul_add u1.toNat (by norm_num : 1 < 2 ^ 2) k
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · simp only [D1, rrefD1, BitVec.getLsbD_shiftLeft]
      simp [hj]
    · simp only [D1, rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      simp [htb]
    · simp only [D1, rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      simp [htb]
      decide
  have hD2_bits : (∀ j : Nat, j < 5 → D2.getLsbD j = false) ∧
      D2.getLsbD 5 = false ∧ D2.getLsbD 6 = true := by
    have htb : ∀ k : Nat, (2 + 4 * u2.toNat).testBit k =
        if k < 2 then (2 : Nat).testBit k else u2.toNat.testBit (k - 2) := by
      intro k
      rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
      exact Nat.testBit_two_pow_mul_add u2.toNat (by norm_num : 2 < 2 ^ 2) k
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · simp only [D2, rrefD2, BitVec.getLsbD_shiftLeft]
      simp [hj]
    · simp only [D2, rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      simp [htb]
    · simp only [D2, rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      simp [htb]
      decide
  have hD3_bits : (∀ j : Nat, j < 5 → D3.getLsbD j = false) ∧
      D3.getLsbD 5 = true ∧ D3.getLsbD 6 = true := by
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rw [show D3 = D1 ^^^ D2 from rfl, BitVec.getLsbD_xor, hD1_bits.1 j hj, hD2_bits.1 j hj]; rfl
    · rw [show D3 = D1 ^^^ D2 from rfl, BitVec.getLsbD_xor, hD1_bits.2.1, hD2_bits.2.1]; rfl
    · rw [show D3 = D1 ^^^ D2 from rfl, BitVec.getLsbD_xor, hD1_bits.2.2, hD2_bits.2.2]; rfl

  -- Bit characterization of cosetBase
  have hbase_bit : ∀ (o : u64) (hi j : Nat), j < 64 →
      (cosetBase o hi).getLsbD j =
        if j < 5 then (o.getLsbD j ^^ (decide (j = 4) && flip4))
        else if j < 7 then false
        else hi.testBit (j - 7) := by
    intro o hi j hj
    dsimp only [cosetBase, recoverLow5]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h5 : j < 5
    · have h31 : (31#64 : u64).getLsbD j = true := by interval_cases j <;> rfl
      have h16 : (if flip4 then (16#64 : u64) else 0#64).getLsbD j =
          (decide (j = 4) && flip4) := by
        cases flip4 <;> interval_cases j <;> rfl
      rw [h31, h16]
      simp [h5, hj, show j < 7 by omega]
    · have h31 : (31#64 : u64).getLsbD j = false := by
        rw [BitVec.getLsbD_ofNat]
        have hlt : 31 < 2 ^ j := lt_of_lt_of_le (by norm_num : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
      have h16 : (if flip4 then (16#64 : u64) else 0#64).getLsbD j = false := by
        cases flip4
        · simp
        · change (BitVec.ofNat 64 16).getLsbD j = false
          rw [BitVec.getLsbD_ofNat]
          have hlt : 16 < 2 ^ j := lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp [Nat.testBit_lt_two_pow hlt]
      rw [h31, h16]
      by_cases h7 : j < 7
      · simp [h5, h7, hj]
      · rw [BitVec.getLsbD_ofNat]
        simp [h5, h7, hj, show j - 7 < 64 by omega]

  -- [s1] Completeness of cosetDecode
  have hcosetDecode_complete : ∀ w : u64, ∃ g : Fin (2 ^ 58), cosetDecode (f w) g = w := by
    intro w
    let o := f w
    let b5 := w.getLsbD 5
    let b6 := w.getLsbD 6
    let a : u64 := w ^^^ (if b5 then D1 else 0) ^^^ (if b6 then D2 else 0)
    let e0 : u64 := a
    let e1 : u64 := a ^^^ D1
    let e2 : u64 := a ^^^ D2
    let e3 : u64 := a ^^^ D3
    have hzero_bit : ∀ i : Nat, (0 : u64).getLsbD i = false := fun _ => by simp
    have hno3 : ∀ p q r : u64,
        p ∈ rrefCoset a u1 u2 → q ∈ rrefCoset a u1 u2 → r ∈ rrefCoset a u1 u2 →
        p ≠ q → p ≠ r → q ≠ r →
        f p = o → f q = o → f r = o → False := by
      intro p q r hp hq hr hpq hpr hqr hfp hfq hfr
      have hsub : ({p, q, r} : Finset u64) ⊆ (rrefCoset a u1 u2).filter (fun x => f x = o) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨hp, hfp⟩
        · exact ⟨hq, hfq⟩
        · exact ⟨hr, hfr⟩
      have hcard3 : ({p, q, r} : Finset u64).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
            Finset.card_insert_of_notMem (by simp [hqr]),
            Finset.card_singleton]
      have hle := (Finset.card_le_card hsub).trans (hu a o)
      omega
    have he01 : e0 ≠ e1 := fun h => by
      have := congrArg (·.getLsbD 5) h
      simp only [e0, e1, BitVec.getLsbD_xor, hD1_bits.2.1] at this
      cases a.getLsbD 5 <;> simp at this
    have he02 : e0 ≠ e2 := fun h => by
      have := congrArg (·.getLsbD 6) h
      simp only [e0, e2, BitVec.getLsbD_xor, hD2_bits.2.2] at this
      cases a.getLsbD 6 <;> simp at this
    have he03 : e0 ≠ e3 := fun h => by
      have := congrArg (·.getLsbD 5) h
      simp only [e0, e3, BitVec.getLsbD_xor, hD3_bits.2.1] at this
      cases a.getLsbD 5 <;> simp at this
    have he12 : e1 ≠ e2 := fun h => by
      have := congrArg (·.getLsbD 5) h
      simp only [e1, e2, BitVec.getLsbD_xor, hD1_bits.2.1, hD2_bits.2.1] at this
      cases a.getLsbD 5 <;> simp at this
    have he13 : e1 ≠ e3 := fun h => by
      have := congrArg (·.getLsbD 6) h
      simp only [e1, e3, BitVec.getLsbD_xor, hD1_bits.2.2, hD3_bits.2.2] at this
      cases a.getLsbD 6 <;> simp at this
    have he23 : e2 ≠ e3 := fun h => by
      have := congrArg (·.getLsbD 5) h
      simp only [e2, e3, BitVec.getLsbD_xor, hD2_bits.2.1, hD3_bits.2.1] at this
      cases a.getLsbD 5 <;> simp at this
    have hm0 : e0 ∈ rrefCoset a u1 u2 := by simp [e0, rrefCoset]
    have hm1 : e1 ∈ rrefCoset a u1 u2 := by simp [e1, D1, rrefCoset]
    have hm2 : e2 ∈ rrefCoset a u1 u2 := by simp [e2, D2, rrefCoset]
    have hm3 : e3 ∈ rrefCoset a u1 u2 := by simp [e3, D3, D1, D2, rrefCoset]
    let hi : Nat := a.toNat / 128
    have hhi_lt : hi < 2 ^ 57 := by
      have := a.isLt
      dsimp only [hi]
      omega
    have hbase_eq : cosetBase o hi = a := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [hbase_bit o hi j hj]
      by_cases h5 : j < 5
      · simp only [h5, ↓reduceIte, a, BitVec.getLsbD_xor]
        have h1 : (if b5 then D1 else 0).getLsbD j = false := by
          cases b5 <;> simp [hD1_bits.1 j h5]
        have h2 : (if b6 then D2 else 0).getLsbD j = false := by
          cases b6 <;> simp [hD2_bits.1 j h5]
        rw [h1, h2]
        simpa [o] using hf_low w j h5
      · by_cases h7 : j < 7
        · simp only [h5, h7, ↓reduceIte]
          interval_cases j
          · simp only [a, BitVec.getLsbD_xor]
            change false = ((b5 ^^ (if b5 then D1 else 0).getLsbD 5) ^^
              (if b6 then D2 else 0).getLsbD 5)
            cases b5 <;> cases b6 <;>
              simp only [Bool.false_eq_true, ↓reduceIte, hzero_bit,
                hD1_bits.2.1, hD2_bits.2.1] <;> rfl
          · simp only [a, BitVec.getLsbD_xor]
            change false = ((b6 ^^ (if b5 then D1 else 0).getLsbD 6) ^^
              (if b6 then D2 else 0).getLsbD 6)
            cases b5 <;> cases b6 <;>
              simp only [Bool.false_eq_true, ↓reduceIte, hzero_bit,
                hD1_bits.2.2, hD2_bits.2.2] <;> rfl
        · simp only [h5, h7, ↓reduceIte, hi]
          rw [show (128 : Nat) = 2 ^ 7 by norm_num, Nat.testBit_div_two_pow,
            show j - 7 + 7 = j by omega, BitVec.testBit_toNat]
    let g0 : Fin (2 ^ 58) := ⟨2 * hi, by omega⟩
    let g1 : Fin (2 ^ 58) := ⟨1 + 2 * hi, by omega⟩
    have hg0_div : g0.val / 2 = hi := by dsimp [g0]; omega
    have hg1_div : g1.val / 2 = hi := by dsimp [g1]; omega
    have hg0_bit0 : g0.val.testBit 0 = false := by
      rw [Nat.testBit_zero]; dsimp [g0]; simp [Nat.mul_mod_right]
    have hg1_bit0 : g1.val.testBit 0 = true := by
      rw [Nat.testBit_zero]; dsimp [g1]; simp [show (1 + 2 * hi) % 2 = 1 by omega]
    have hdec0 : cosetDecode o g0 = if f e0 = o then e0 else if f e1 = o then e1 else e2 := by
      simp only [cosetDecode, hg0_div, hg0_bit0, hbase_eq, Bool.false_eq_true, ↓reduceIte, e0, e1, e2]
    have he31 : e3 ^^^ D1 = e2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [e3, e2, D3, BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases D1.getLsbD i <;> cases D2.getLsbD i <;> rfl
    have he32 : e3 ^^^ D2 = e1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [e3, e1, D3, BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases D1.getLsbD i <;> cases D2.getLsbD i <;> rfl
    have hdec1 : cosetDecode o g1 = if f e3 = o then e3 else if f e2 = o then e2 else e1 := by
      simp only [cosetDecode, hg1_div, hg1_bit0, hbase_eq, ↓reduceIte]
      change (if f e3 = o then e3 else if f (e3 ^^^ D1) = o then e3 ^^^ D1 else e3 ^^^ D2) = _
      rw [he31, he32]
    cases hb5 : b5 <;> cases hb6 : b6
    · have hw : e0 = w := by simp [e0, a, hb5, hb6]
      refine ⟨g0, ?_⟩
      change cosetDecode o g0 = w
      rw [hdec0, hw]; simp [o]
    · have hw : e2 = w := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [e2, a, hb5, hb6, Bool.false_eq_true, ↓reduceIte,
          BitVec.getLsbD_xor, hzero_bit]
        cases w.getLsbD i <;> cases D2.getLsbD i <;> rfl
      by_cases h3 : f e3 = o
      · have h0 : f e0 ≠ o := fun h0 => hno3 e0 e2 e3 hm0 hm2 hm3 he02 he03 he23 h0 (hw ▸ rfl) h3
        have h1 : f e1 ≠ o := fun h1 => hno3 e1 e2 e3 hm1 hm2 hm3 he12 he13 he23 h1 (hw ▸ rfl) h3
        refine ⟨g0, ?_⟩
        change cosetDecode o g0 = w
        rw [hdec0]; simp [h0, h1, hw]
      · refine ⟨g1, ?_⟩
        change cosetDecode o g1 = w
        rw [hdec1]; simp [h3, hw, o]
    · have hw : e1 = w := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [e1, a, hb5, hb6, Bool.false_eq_true, ↓reduceIte,
          BitVec.getLsbD_xor, hzero_bit]
        cases w.getLsbD i <;> cases D1.getLsbD i <;> rfl
      by_cases h0 : f e0 = o
      · have h3 : f e3 ≠ o := fun h3 => hno3 e0 e1 e3 hm0 hm1 hm3 he01 he03 he13 h0 (hw ▸ rfl) h3
        have h2 : f e2 ≠ o := fun h2 => hno3 e0 e1 e2 hm0 hm1 hm2 he01 he02 he12 h0 (hw ▸ rfl) h2
        refine ⟨g1, ?_⟩
        change cosetDecode o g1 = w
        rw [hdec1]; simp [h3, h2, hw]
      · refine ⟨g0, ?_⟩
        change cosetDecode o g0 = w
        rw [hdec0]; simp [h0, hw, o]
    · have hw : e3 = w := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [e3, a, D3, hb5, hb6, ↓reduceIte, BitVec.getLsbD_xor]
        cases w.getLsbD i <;> cases D1.getLsbD i <;> cases D2.getLsbD i <;> rfl
      refine ⟨g1, ?_⟩
      change cosetDecode o g1 = w
      rw [hdec1, hw]; simp [o]

  -- Local LUT vector builder with exact per-gate cost bound
  have hlutVec : ∀ {n w : Nat} (k : Nat) (sel : Fin k → Fin w → Fin n)
      (T : Fin k → BitVec (2 ^ w)) (B : Nat),
      (∀ j, lutCost (T j) ≤ B) →
      ∃ c : LUTCircuit n k,
        c.program.cost affineLUTCost ≤ k * B ∧
        ∀ (x : Fin n → Bool) (j : Fin k),
          c.eval affineLUTInterp x j = (T j).getLsbD (bitsToNat (x ∘ sel j)) := by
    intro n w k
    induction k with
    | zero =>
      intro _ _ _ _
      refine ⟨Cslib.Circuits.Circuit.wiring _ Fin.elim0, ?_, fun _ j => j.elim0⟩
      rw [Cslib.Circuits.Circuit.cost_wiring]
      omega
    | succ k ih =>
      intro sel T B hB
      obtain ⟨cPrev, hPrevCost, hPrevEval⟩ :=
        ih (fun j => sel j.castSucc) (fun j => T j.castSucc) B (fun j => hB j.castSucc)
      let cLast : LUTCircuit n 1 :=
        ⟨.gate .empty ⟨.lut w (T (Fin.last k)), fun a => .input (sel (Fin.last k) a)⟩,
          fun _ => .gate 0⟩
      refine ⟨cPrev.append cLast, ?_, fun x j => ?_⟩
      · rw [Cslib.Circuits.Circuit.cost_append, Nat.succ_mul]
        have hLastCost : cLast.program.cost affineLUTCost = lutCost (T (Fin.last k)) := by
          simp [cLast, affineLUTCost]
        have hLastLe := hB (Fin.last k)
        omega
      · rw [Cslib.Circuits.Circuit.eval_append]
        refine Fin.lastCases ?_ (fun i => ?_) j
        · exact Fin.append_right _ _ (0 : Fin 1)
        · exact (Fin.append_left _ _ i).trans (hPrevEval x i)

  -- [s2] Preparation circuit cPrep: (o, g) -> (o, x1, x2), cost <= 320
  let sel1 : Fin 64 → Fin 2 → Fin (64 + 58) := fun j a =>
    if j.val < 5 then Fin.castAdd 58 j
    else if j.val < 7 then Fin.natAdd 64 ⟨0, by omega⟩
    else if a.val = 0 then Fin.natAdd 64 ⟨j.val - 6, by omega⟩
    else Fin.natAdd 64 ⟨0, by omega⟩
  let T1 : Fin 64 → BitVec (2 ^ 2) := fun j =>
    if j.val < 5 then
      if j.val = 4 ∧ flip4 = true then 5#4 else 10#4
    else if j.val < 7 then 10#4
    else if D3.getLsbD j.val then 6#4 else 10#4
  let T2 : Fin 64 → BitVec (2 ^ 2) := fun j =>
    if D1.getLsbD j.val then ~~~(T1 j) else T1 j
  have hT1_cost : ∀ j, lutCost (T1 j) ≤ 2 := fun j => by
    dsimp only [T1]
    split_ifs <;> decide
  have hT2_cost : ∀ j, lutCost (T2 j) ≤ 3 := fun j => by
    dsimp only [T2, T1]
    split_ifs <;> decide
  obtain ⟨x1Circ, hx1Cost, hx1Eval⟩ := hlutVec 64 sel1 T1 2 hT1_cost
  obtain ⟨x2Circ, hx2Cost, hx2Eval⟩ := hlutVec 64 sel1 T2 3 hT2_cost
  let oPass : LUTCircuit (64 + 58) 64 := Cslib.Circuits.Circuit.wiring _ (Fin.castAdd 58)
  let cPrep : LUTCircuit (64 + 58) (64 + (64 + 64)) := oPass.append (x1Circ.append x2Circ)
  have hcPrep_cost : cPrep.program.cost affineLUTCost ≤ 320 := by
    dsimp only [cPrep, oPass]
    rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_append,
      Cslib.Circuits.Circuit.cost_wiring]
    omega
  have hcPrep_eval : ∀ (o : u64) (g : Fin (2 ^ 58)),
      let a := cosetBase o (g.val / 2)
      let x1 := if g.val.testBit 0 then a ^^^ D3 else a
      let x2 := x1 ^^^ D1
      let inp := Fin.append (fun i : Fin 64 => o.getLsbD i.val)
        (fun k : Fin 58 => g.val.testBit k.val)
      cPrep.eval affineLUTInterp inp =
        Fin.append (fun i : Fin 64 => o.getLsbD i.val)
          (Fin.append (fun i : Fin 64 => x1.getLsbD i.val)
            (fun i : Fin 64 => x2.getLsbD i.val)) := by
    intro o g
    dsimp only
    let a := cosetBase o (g.val / 2)
    let x1 := if g.val.testBit 0 then a ^^^ D3 else a
    let x2 := x1 ^^^ D1
    let inp := Fin.append (fun i : Fin 64 => o.getLsbD i.val)
      (fun k : Fin 58 => g.val.testBit k.val)
    have h10 : ∀ u v : Bool,
        (10#4 : BitVec (2 ^ 2)).getLsbD
          (bitsToNat (fun i : Fin 2 => if i.val = 0 then u else v)) = u :=
      fun u v => by cases u <;> cases v <;> rfl
    have h5t : ∀ u v : Bool,
        (5#4 : BitVec (2 ^ 2)).getLsbD
          (bitsToNat (fun i : Fin 2 => if i.val = 0 then u else v)) = !u :=
      fun u v => by cases u <;> cases v <;> rfl
    have h6t : ∀ u v : Bool,
        (6#4 : BitVec (2 ^ 2)).getLsbD
          (bitsToNat (fun i : Fin 2 => if i.val = 0 then u else v)) = (u ^^ v) :=
      fun u v => by cases u <;> cases v <;> rfl
    have hdiv2 : ∀ n k : Nat, (n / 2).testBit k = n.testBit (k + 1) := fun n k => by
      simpa using Nat.testBit_div_two_pow (n := 1) n k
    have ho : oPass.eval affineLUTInterp inp = fun i : Fin 64 => o.getLsbD i.val := by
      funext i
      dsimp only [oPass, inp]
      rw [Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, Fin.append_left]
    have hx1 : x1Circ.eval affineLUTInterp inp = fun i : Fin 64 => x1.getLsbD i.val := by
      funext j
      rw [hx1Eval]
      by_cases hj5 : j.val < 5
      · have hfn : (inp ∘ sel1 j) = fun i : Fin 2 =>
            if i.val = 0 then o.getLsbD j.val else o.getLsbD j.val := by
          funext i
          simp only [Function.comp_apply, sel1, hj5, ↓reduceIte, inp]
          rw [Fin.append_left]
          split_ifs <;> rfl
        have ha5 : a.getLsbD j.val = (o.getLsbD j.val ^^ (decide (j.val = 4) && flip4)) := by
          dsimp only [a]
          rw [hbase_bit o (g.val / 2) j.val j.isLt]
          simp only [hj5, ↓reduceIte]
        have hxr : x1.getLsbD j.val = (o.getLsbD j.val ^^ (decide (j.val = 4) && flip4)) := by
          dsimp only [x1]
          cases g.val.testBit 0
          · simp only [Bool.false_eq_true, ↓reduceIte, ha5]
          · simp only [↓reduceIte, BitVec.getLsbD_xor, ha5, hD3_bits.1 j.val hj5, Bool.xor_false]
        rw [hfn, hxr]
        dsimp only [T1]
        simp only [hj5, ↓reduceIte]
        by_cases hj4 : j.val = 4 ∧ flip4 = true
        · simp only [hj4, and_self, ↓reduceIte, h5t, decide_true, Bool.true_and, Bool.xor_true]
        · simp only [hj4, ↓reduceIte, h10]
          by_cases h4 : j.val = 4
          · have hf : flip4 = false := by cases flip4 <;> simp_all
            simp [h4, hf]
          · simp [h4]
      · by_cases hj7 : j.val < 7
        · have hfn : (inp ∘ sel1 j) = fun i : Fin 2 =>
              if i.val = 0 then g.val.testBit 0 else g.val.testBit 0 := by
            funext i
            simp only [Function.comp_apply, sel1, hj5, hj7, ↓reduceIte, inp]
            rw [Fin.append_right]
            split_ifs <;> rfl
          have hd3 : D3.getLsbD j.val = true := by
            have : j.val = 5 ∨ j.val = 6 := by omega
            rcases this with h | h <;> rw [h]
            · exact hD3_bits.2.1
            · exact hD3_bits.2.2
          have ha56 : a.getLsbD j.val = false := by
            dsimp only [a]
            rw [hbase_bit o (g.val / 2) j.val j.isLt]
            simp only [hj5, hj7, ↓reduceIte]
          have hxr : x1.getLsbD j.val = g.val.testBit 0 := by
            dsimp only [x1]
            cases hb : g.val.testBit 0
            · simp only [Bool.false_eq_true, ↓reduceIte, ha56]
            · simp only [↓reduceIte, BitVec.getLsbD_xor, ha56, hd3, Bool.false_xor]
          rw [hfn, hxr]
          dsimp only [T1]
          simp only [hj5, hj7, ↓reduceIte, h10]
        · have hfn : (inp ∘ sel1 j) = fun i : Fin 2 =>
              if i.val = 0 then g.val.testBit (j.val - 6) else g.val.testBit 0 := by
            funext i
            simp only [Function.comp_apply, sel1, hj5, hj7, ↓reduceIte, inp]
            split_ifs <;> rw [Fin.append_right]
          have ha_bit : a.getLsbD j.val = g.val.testBit (j.val - 6) := by
            dsimp only [a]
            rw [hbase_bit o (g.val / 2) j.val j.isLt]
            simp only [hj5, hj7, ↓reduceIte]
            rw [hdiv2, show j.val - 7 + 1 = j.val - 6 by omega]
          rw [hfn]
          dsimp only [T1, x1]
          simp only [hj5, hj7, ↓reduceIte]
          cases hd3 : D3.getLsbD j.val
          · simp only [Bool.false_eq_true, ↓reduceIte, h10]
            cases g.val.testBit 0
            · simp only [Bool.false_eq_true, ↓reduceIte, ha_bit]
            · simp only [↓reduceIte, BitVec.getLsbD_xor, ha_bit, hd3, Bool.xor_false]
          · simp only [↓reduceIte, h6t]
            cases g.val.testBit 0
            · simp only [Bool.false_eq_true, ↓reduceIte, ha_bit, Bool.xor_false]
            · simp only [↓reduceIte, BitVec.getLsbD_xor, ha_bit, hd3]
    have hx2 : x2Circ.eval affineLUTInterp inp = fun i : Fin 64 => x2.getLsbD i.val := by
      funext j
      rw [hx2Eval]
      have h1j : (T1 j).getLsbD (bitsToNat (inp ∘ sel1 j)) = x1.getLsbD j.val := by
        rw [← hx1Eval]
        exact congrFun hx1 j
      dsimp only [T2, x2]
      rw [BitVec.getLsbD_xor]
      cases hd1 : D1.getLsbD j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, h1j]
      · simp only [↓reduceIte, BitVec.getLsbD_not, decide_eq_true (bitsToNat_lt _),
          Bool.true_and, h1j, Bool.xor_true]
    dsimp only [cPrep]
    rw [Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_append, ho, hx1, hx2]

  -- [s3] Selection circuit cFin: ((o, x1), (y1, y2)) -> if y1 = o then x1 else if y2 = o then x1 ^^^ D1 else x1 ^^^ D2, cost <= 834
  let and2 : LUTCircuit 2 1 :=
    ⟨.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩, fun _ => .gate 0⟩
  have handAll : ∀ k : Nat,
      ∃ c : LUTCircuit k 1,
        c.program.cost affineLUTCost = k + 1 ∧
        ∀ x : Fin k → Bool, c.eval affineLUTInterp x 0 = decide (∀ i : Fin k, x i = true) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨.gate .empty ⟨.gate (.const true), Fin.elim0⟩, fun _ => .gate 0⟩, ?_, fun x => ?_⟩
      · simp [affineLUTCost]
      · change true = decide (∀ i : Fin 0, x i = true)
        simp
    | succ k ih =>
      obtain ⟨cPrev, hPrevCost, hPrevEval⟩ := ih
      refine ⟨and2.comp
        ((cPrev.comp (Cslib.Circuits.Circuit.wiring _ Fin.castSucc)).append
          (Cslib.Circuits.Circuit.wiring _ (fun _ : Fin 1 => Fin.last k))), ?_, fun x => ?_⟩
      · simp only [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
          Cslib.Circuits.Circuit.cost_wiring, hPrevCost]
        have hand2 : and2.program.cost affineLUTCost = 1 := by simp [and2, affineLUTCost]
        omega
      · simp only [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_append,
          Cslib.Circuits.Circuit.eval_wiring]
        have hand2_eval : ∀ y : Fin 2 → Bool, and2.eval affineLUTInterp y 0 = (y 0 && y 1) :=
          fun _ => rfl
        rw [hand2_eval]
        have h0 : Fin.append (cPrev.eval affineLUTInterp (x ∘ Fin.castSucc))
            (x ∘ fun _ : Fin 1 => Fin.last k) (0 : Fin 2) =
            cPrev.eval affineLUTInterp (x ∘ Fin.castSucc) 0 :=
          Fin.append_left _ _ (0 : Fin 1)
        have h1 : Fin.append (cPrev.eval affineLUTInterp (x ∘ Fin.castSucc))
            (x ∘ fun _ : Fin 1 => Fin.last k) (1 : Fin 2) =
            x (Fin.last k) :=
          Fin.append_right _ _ (0 : Fin 1)
        rw [h0, h1, hPrevEval]
        by_cases hprev : ∀ i : Fin k, x i.castSucc = true
        · cases hlast : x (Fin.last k)
          · have hnot : ¬ ∀ i : Fin (k + 1), x i = true := fun hall => by
              have := hall (Fin.last k); simp [hlast] at this
            simp [hprev, hnot]
          · have hall : ∀ i : Fin (k + 1), x i = true :=
              Fin.lastCases hlast hprev
            simp [hprev, hall]
        · have hnot : ¬ ∀ i : Fin (k + 1), x i = true := fun hall =>
            hprev (fun i => hall i.castSucc)
          simp [hprev, hnot]
  obtain ⟨andAll64, handAll64Cost, handAll64Eval⟩ := handAll 64
  let selEq1 : Fin 64 → Fin 2 → Fin ((64 + 64) + (64 + 64)) := fun j a =>
    if a.val = 0 then Fin.castAdd (64 + 64) (Fin.castAdd 64 j)
    else Fin.natAdd (64 + 64) (Fin.castAdd 64 j)
  let selEq2 : Fin 64 → Fin 2 → Fin ((64 + 64) + (64 + 64)) := fun j a =>
    if a.val = 0 then Fin.castAdd (64 + 64) (Fin.castAdd 64 j)
    else Fin.natAdd (64 + 64) (Fin.natAdd 64 j)
  have h9_cost : ∀ _ : Fin 64, lutCost (w := 2) (9#4) ≤ 3 := fun _ => by decide
  obtain ⟨eq1Layer, heq1LayerCost, heq1LayerEval⟩ := hlutVec 64 selEq1 (fun _ => 9#4) 3 h9_cost
  obtain ⟨eq2Layer, heq2LayerCost, heq2LayerEval⟩ := hlutVec 64 selEq2 (fun _ => 9#4) 3 h9_cost
  let eq1Circ : LUTCircuit ((64 + 64) + (64 + 64)) 1 := andAll64.comp eq1Layer
  let eq2Circ : LUTCircuit ((64 + 64) + (64 + 64)) 1 := andAll64.comp eq2Layer
  let x1PassFin : LUTCircuit ((64 + 64) + (64 + 64)) 64 :=
    Cslib.Circuits.Circuit.wiring _ (fun i : Fin 64 => Fin.castAdd (64 + 64) (Fin.natAdd 64 i))
  let midFin : LUTCircuit ((64 + 64) + (64 + 64)) (64 + (1 + 1)) :=
    x1PassFin.append (eq1Circ.append eq2Circ)
  let muxSel : Fin 64 → Fin 3 → Fin (64 + (1 + 1)) := fun j a =>
    if a.val = 0 then Fin.natAdd 64 (Fin.natAdd 1 0)
    else if a.val = 1 then Fin.natAdd 64 (Fin.castAdd 1 0)
    else Fin.castAdd (1 + 1) j
  let muxTable : Bool → Bool → BitVec (2 ^ 3) := fun d1 d2 =>
    match d1, d2 with
    | false, false => 240#8
    | true, false => 210#8
    | false, true => 225#8
    | true, true => 195#8
  let muxT : Fin 64 → BitVec (2 ^ 3) := fun j =>
    muxTable (D1.getLsbD j.val) (D2.getLsbD j.val)
  have hmux_cost : ∀ j : Fin 64, lutCost (muxT j) ≤ 5 := fun j => by
    dsimp only [muxT, muxTable]
    cases D1.getLsbD j.val <;> cases D2.getLsbD j.val <;> decide
  obtain ⟨muxCirc, hmuxCost, hmuxEval⟩ := hlutVec 64 muxSel muxT 5 hmux_cost
  let cFin : LUTCircuit ((64 + 64) + (64 + 64)) 64 := muxCirc.comp midFin
  have hcFin_cost : cFin.program.cost affineLUTCost ≤ 834 := by
    dsimp only [cFin, midFin, x1PassFin, eq1Circ, eq2Circ]
    simp only [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
      Cslib.Circuits.Circuit.cost_wiring, handAll64Cost]
    omega
  have hcFin_eval : ∀ (o x1 y1 y2 : u64),
      let inp := Fin.append
        (Fin.append (fun i : Fin 64 => o.getLsbD i.val) (fun i : Fin 64 => x1.getLsbD i.val))
        (Fin.append (fun i : Fin 64 => y1.getLsbD i.val) (fun i : Fin 64 => y2.getLsbD i.val))
      bvOfFn (cFin.eval affineLUTInterp inp) =
        if y1 = o then x1 else if y2 = o then x1 ^^^ D1 else x1 ^^^ D2 := by
    intro o x1 y1 y2
    dsimp only
    let inp := Fin.append
      (Fin.append (fun i : Fin 64 => o.getLsbD i.val) (fun i : Fin 64 => x1.getLsbD i.val))
      (Fin.append (fun i : Fin 64 => y1.getLsbD i.val) (fun i : Fin 64 => y2.getLsbD i.val))
    have h9t : ∀ u v : Bool,
        (9#4 : BitVec (2 ^ 2)).getLsbD
          (bitsToNat (fun i : Fin 2 => if i.val = 0 then u else v)) = (u == v) :=
      fun u v => by cases u <;> cases v <;> rfl
    have heq1_eval : eq1Circ.eval affineLUTInterp inp 0 = decide (y1 = o) := by
      dsimp only [eq1Circ]
      rw [Cslib.Circuits.Circuit.eval_comp, handAll64Eval]
      have hbits : ∀ j : Fin 64,
          eq1Layer.eval affineLUTInterp inp j = (o.getLsbD j.val == y1.getLsbD j.val) := by
        intro j
        rw [heq1LayerEval]
        have hfn : (inp ∘ selEq1 j) = fun i : Fin 2 =>
            if i.val = 0 then o.getLsbD j.val else y1.getLsbD j.val := by
          funext i
          simp only [Function.comp_apply, selEq1, inp]
          split_ifs
          · rw [Fin.append_left, Fin.append_left]
          · rw [Fin.append_right, Fin.append_left]
        rw [hfn, h9t]
      simp only [hbits, beq_iff_eq]
      by_cases hy : y1 = o
      · rw [decide_eq_true hy,
          decide_eq_true (fun j : Fin 64 => congrArg (·.getLsbD j.val) hy.symm)]
      · have hnot : ¬ ∀ j : Fin 64, o.getLsbD j.val = y1.getLsbD j.val := fun hall =>
          hy (BitVec.eq_of_getLsbD_eq fun i hi => (hall ⟨i, hi⟩).symm)
        rw [decide_eq_false hnot, decide_eq_false hy]
    have heq2_eval : eq2Circ.eval affineLUTInterp inp 0 = decide (y2 = o) := by
      dsimp only [eq2Circ]
      rw [Cslib.Circuits.Circuit.eval_comp, handAll64Eval]
      have hbits : ∀ j : Fin 64,
          eq2Layer.eval affineLUTInterp inp j = (o.getLsbD j.val == y2.getLsbD j.val) := by
        intro j
        rw [heq2LayerEval]
        have hfn : (inp ∘ selEq2 j) = fun i : Fin 2 =>
            if i.val = 0 then o.getLsbD j.val else y2.getLsbD j.val := by
          funext i
          simp only [Function.comp_apply, selEq2, inp]
          split_ifs
          · rw [Fin.append_left, Fin.append_left]
          · rw [Fin.append_right, Fin.append_right]
        rw [hfn, h9t]
      simp only [hbits, beq_iff_eq]
      by_cases hy : y2 = o
      · rw [decide_eq_true hy,
          decide_eq_true (fun j : Fin 64 => congrArg (·.getLsbD j.val) hy.symm)]
      · have hnot : ¬ ∀ j : Fin 64, o.getLsbD j.val = y2.getLsbD j.val := fun hall =>
          hy (BitVec.eq_of_getLsbD_eq fun i hi => (hall ⟨i, hi⟩).symm)
        rw [decide_eq_false hnot, decide_eq_false hy]
    have hx1p : x1PassFin.eval affineLUTInterp inp = fun i : Fin 64 => x1.getLsbD i.val := by
      funext i
      simp only [x1PassFin, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inp]
      rw [Fin.append_left, Fin.append_right]
    have hmid : midFin.eval affineLUTInterp inp =
        Fin.append (fun i : Fin 64 => x1.getLsbD i.val)
          (Fin.append (fun _ : Fin 1 => decide (y1 = o)) (fun _ : Fin 1 => decide (y2 = o))) := by
      dsimp only [midFin]
      rw [Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_append, hx1p]
      congr 1
      congr 1
      · funext i; fin_cases i; exact heq1_eval
      · funext i; fin_cases i; exact heq2_eval
    have hmux_tbl : ∀ (d1 d2 x e1 e2 : Bool),
        (muxTable d1 d2).getLsbD
          (bitsToNat (fun i : Fin 3 => if i.val = 0 then e2 else if i.val = 1 then e1 else x)) =
          (if e1 then x else if e2 then x ^^ d1 else x ^^ d2) := by
      intro d1 d2 x e1 e2
      dsimp only [muxTable]
      cases d1 <;> cases d2 <;> cases x <;> cases e1 <;> cases e2 <;> rfl
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_bvOfFn]
    simp only [hj, ↓reduceDIte, cFin, Cslib.Circuits.Circuit.eval_comp]
    change muxCirc.eval affineLUTInterp (midFin.eval affineLUTInterp inp) ⟨j, hj⟩ = _
    rw [hmid, hmuxEval]
    have hfn : (Fin.append (fun i : Fin 64 => x1.getLsbD i.val)
        (Fin.append (fun _ : Fin 1 => decide (y1 = o)) (fun _ : Fin 1 => decide (y2 = o))) ∘
        muxSel ⟨j, hj⟩) =
        fun i : Fin 3 =>
          if i.val = 0 then decide (y2 = o)
          else if i.val = 1 then decide (y1 = o)
          else x1.getLsbD j := by
      funext i
      simp only [Function.comp_apply, muxSel]
      split_ifs
      · rw [Fin.append_right, Fin.append_right]
      · rw [Fin.append_right, Fin.append_left]
      · rw [Fin.append_left]
    rw [hfn]
    dsimp only [muxT]
    rw [hmux_tbl]
    by_cases hy1 : y1 = o
    · simp [hy1]
    · by_cases hy2 : y2 = o
      · simp [hy1, hy2, BitVec.getLsbD_xor]
      · simp [hy1, hy2, BitVec.getLsbD_xor]

  -- [s4] Adapt inputWires [2 ^ 58] o g to Fin.append oBits gBits (cost 0)
  have hdw58 : digitWidth [2 ^ 58] = 58 := by
    simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
  let adaptInputs : LUTCircuit (64 + digitWidth [2 ^ 58]) (64 + 58) :=
    Cslib.Circuits.Circuit.wiring _ fun k =>
      if h : k.val < 64 then Fin.castAdd _ ⟨k.val, h⟩
      else Fin.natAdd 64 ⟨k.val - 64, by rw [hdw58]; omega⟩
  have hadapt_eval : ∀ (o : u64) (g : Fin [2 ^ 58].prod),
      adaptInputs.eval affineLUTInterp (inputWires [2 ^ 58] o g) =
        Fin.append (fun i : Fin 64 => o.getLsbD i.val)
          (fun k : Fin 58 => g.val.testBit k.val) := by
    intro o g
    funext k
    dsimp only [adaptInputs]
    rw [Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
      rw [inputWires_castAdd, Fin.append_left]
      rfl
    · simp only [Fin.val_natAdd, show ¬(64 + j.val < 64) by omega, ↓reduceDIte]
      rw [inputWires_natAdd, digitBits_singleton, Fin.append_right]
      simp
  have hadapt_cost : adaptInputs.program.cost affineLUTCost = 0 :=
    Cslib.Circuits.Circuit.cost_wiring _ _

  -- [s5] Evaluate forward circuit on x1 and x2 while passing (o, x1) through (cost <= 62000)
  let selO : Fin 64 → Fin (64 + (64 + 64)) := fun i => Fin.castAdd (64 + 64) i
  let selX1 : Fin 64 → Fin (64 + (64 + 64)) := fun i => Fin.natAdd 64 (Fin.castAdd 64 i)
  let selX2 : Fin 64 → Fin (64 + (64 + 64)) := fun i => Fin.natAdd 64 (Fin.natAdd 64 i)
  let evalBoth : LUTCircuit (64 + (64 + 64)) ((64 + 64) + (64 + 64)) :=
    ((Cslib.Circuits.Circuit.wiring _ selO).append (Cslib.Circuits.Circuit.wiring _ selX1)).append
      ((cFwd.comp (Cslib.Circuits.Circuit.wiring _ selX1)).append
        (cFwd.comp (Cslib.Circuits.Circuit.wiring _ selX2)))
  have hevalBoth_cost : evalBoth.program.cost affineLUTCost ≤ 62000 := by
    simp only [evalBoth, Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_comp,
      Cslib.Circuits.Circuit.cost_wiring]
    omega
  have hcFwd_bits : ∀ x : u64,
      cFwd.eval affineLUTInterp (fun i : Fin 64 => x.getLsbD i.val) =
        fun i : Fin 64 => (f x).getLsbD i.val := by
    intro x
    funext i
    have h := congrArg (·.getLsbD i.val) (hcEval x)
    rw [getLsbD_bvOfFn] at h
    simpa only [i.isLt, ↓reduceDIte, Fin.eta] using h
  have hevalBoth_eval : ∀ (o x1 x2 : u64),
      let inp := Fin.append (fun i : Fin 64 => o.getLsbD i.val)
        (Fin.append (fun i : Fin 64 => x1.getLsbD i.val) (fun i : Fin 64 => x2.getLsbD i.val))
      evalBoth.eval affineLUTInterp inp =
        Fin.append
          (Fin.append (fun i : Fin 64 => o.getLsbD i.val) (fun i : Fin 64 => x1.getLsbD i.val))
          (Fin.append (fun i : Fin 64 => (f x1).getLsbD i.val)
            (fun i : Fin 64 => (f x2).getLsbD i.val)) := by
    intro o x1 x2
    dsimp only [evalBoth]
    simp only [Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_comp,
      Cslib.Circuits.Circuit.eval_wiring]
    have h1 : (Fin.append (fun i : Fin 64 => o.getLsbD i.val)
        (Fin.append (fun i : Fin 64 => x1.getLsbD i.val) (fun i : Fin 64 => x2.getLsbD i.val)) ∘
        selO) = fun i : Fin 64 => o.getLsbD i.val := by
      funext i; exact Fin.append_left _ _ i
    have h2 : (Fin.append (fun i : Fin 64 => o.getLsbD i.val)
        (Fin.append (fun i : Fin 64 => x1.getLsbD i.val) (fun i : Fin 64 => x2.getLsbD i.val)) ∘
        selX1) = fun i : Fin 64 => x1.getLsbD i.val := by
      funext i; dsimp only [Function.comp_apply, selX1]; rw [Fin.append_right, Fin.append_left]
    have h3 : (Fin.append (fun i : Fin 64 => o.getLsbD i.val)
        (Fin.append (fun i : Fin 64 => x1.getLsbD i.val) (fun i : Fin 64 => x2.getLsbD i.val)) ∘
        selX2) = fun i : Fin 64 => x2.getLsbD i.val := by
      funext i; dsimp only [Function.comp_apply, selX2]; rw [Fin.append_right, Fin.append_right]
    rw [h1, h2, h3, hcFwd_bits x1, hcFwd_bits x2]

  -- [s6] Full composed circuit and ConcreteUFast packaging (total cost <= 63154 <= 65536)
  let fullCirc : LUTCircuit (64 + digitWidth [2 ^ 58]) 64 :=
    cFin.comp (evalBoth.comp (cPrep.comp adaptInputs))
  have hfull_cost : fullCirc.program.cost affineLUTCost ≤ 65536 := by
    dsimp only [fullCirc]
    rw [Cslib.Circuits.Circuit.cost_comp cFin, Cslib.Circuits.Circuit.cost_comp evalBoth,
      Cslib.Circuits.Circuit.cost_comp cPrep, hadapt_cost]
    omega
  have hfast : ConcreteUFast u64 65536 (2 ^ 58) 64 cosetDecode := by
    refine ⟨[2 ^ 58], by simp, ⟨fullCirc⟩, hfull_cost, fun o g => ?_⟩
    dsimp only [AffineLUTSpec.eval, fullCirc]
    rw [Cslib.Circuits.Circuit.eval_comp cFin, Cslib.Circuits.Circuit.eval_comp evalBoth,
      Cslib.Circuits.Circuit.eval_comp cPrep, hadapt_eval]
    have hprod : [2 ^ 58].prod = 2 ^ 58 := by simp
    have hval : (g.cast hprod).val = g.val := Fin.val_cast _ _
    have hprep := hcPrep_eval o (g.cast hprod)
    simp only [hval] at hprep
    rw [hprep, hevalBoth_eval, hcFin_eval]
    dsimp only [cosetDecode]
    simp only [hval]

  -- [s7] Package GuessInversion and JohnSeedTheorem
  refine ⟨fun N decode => ConcreteUFast u64 65536 N 64 decode, rfl,
    2 ^ 58, by norm_num, by rw [Nat.cast_pow, Nat.cast_ofNat], ?_⟩
  exact ⟨{
    reconstruct := cosetDecode
    witness := fun w => (hcosetDecode_complete w).choose
    complete := fun w => (hcosetDecode_complete w).choose_spec
  }, hfast⟩
-- [END_PROOF]
