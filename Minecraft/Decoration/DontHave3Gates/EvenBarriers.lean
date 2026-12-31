module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates.CircuitModel
public import Minecraft.Decoration.DontHave3Gates.ObsCerts
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

/-!
# Even-Parity Barrier Algebra (`chunkX` and `chunkZ` both odd)

When `chunkX` and `chunkZ` are both odd, all 5 low bits `0..4` of `w` are copied verbatim with
0 gates, leaving all 3 gates free for high bits. To rule out 3-gate circuits cleanly without
exploding into ad-hoc case matrices, we organize the barriers into a small hierarchy:

1. **`Obs1`**: functions of `obs` of depth `≤ 1` (`const`, `bit`, `xor2`, `and2`), together with
   `Obs1.zeroPinned_ne_highBit`, `obs1_bin_ne_highBit`, `Obs1.xor_seed_ne_highBit`, and
   `Obs1.xor_bit_ne_xor_highBits`.
2. **`LinTerm`**: 3-constructor closure of `Obs1`, `seedZero` (vanishing when `≤ 2` high seed bits
   are `0`), and `seed1XorObs` (`w[a] ^^ obs[p]`). Its symmetric binary barrier
   `linTerm_bin_ne_highBit` handles all 6 unordered pairs in ~60 lines.
3. **Obs-only gate classification**: `ObsDepth2`, `high_obs_output_impossible`,
   `classify_circuit_even`, and `obsGate_le2_ne_xor_highSeedBits`.
4. **True-pinning barriers** (`PinnedAtom`, `SmallPinnedAtom`, `DigitKind`) and **1-slack narrow
   barriers** (`SeedObsAtom`, `PinAtom`, `Seed2Partner`, `BaseAtom`, `outputFirst_narrow_impossible`,
   `mixFirst_narrow_impossible`).
-/

public structure EvenParityInv extends InvCircuit where
  hobs : EvenParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

/-! ### Direct Corollaries of `EvenParityObsProps` -/

public lemma EvenParityObsProps.highBit_zero_obs_false {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_false {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

public lemma EvenParityObsProps.highBit_one_obs_true {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

public lemma not_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((!(obs w).getLsbD i.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hx1, hi⟩ := hobs.highBit_one_obs_true hx i
  have hw := h w
  rw [hi, Bool.not_true, Bool.false_and, hx1] at hw
  exact Bool.noConfusion hw

public lemma obs_xor_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hx1, heq⟩ := hobs.hiBit_obs_eq true x i j hx
  have hw := h w
  rw [heq, Bool.xor_self, Bool.false_and, hx1] at hw
  exact Bool.noConfusion hw

public lemma const_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (c ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  cases c
  · exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.false_xor] using h w
  · obtain ⟨w, hx0, hi⟩ := hobs.highBit_zero_obs_false hx i
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false, hx0] at hw
    exact Bool.noConfusion hw

public lemma obs_xor_and_ne_highBit_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (l i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ c) ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_and_zero c x l i hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

public lemma obs_xor_obsXor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^
      (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, heq⟩ := hobs.hiBit_ne_obs_and_obs_eq x l i j hx
  have hw := h w
  rw [heq, Bool.xor_self, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

public lemma obs_xor_obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l p i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ^^
      ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  by_cases hlp : l = p
  · subst hlp
    exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.xor_self, Bool.false_xor] using h w
  · obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_xor_and_zero x l p i hx hlp
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false] at hw
    exact hne hw

public lemma EvenParityObsProps.exists_pins_xor_obs {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {S : Finset (Fin 64)} (hS : S.card ≤ 1) {x : Fin 64} (hx : 5 ≤ x.val) (_ : x ∉ S)
    (i : Fin 64) : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD x.val ^^ (obs w).getLsbD i.val) = true := by
  by_cases hhigh : ∀ p ∈ S, 5 ≤ p.val
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert x S) i
      ((Finset.card_insert_le x S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, hhigh⟩)
    exact ⟨w, fun p hp => hw p (Finset.mem_insert_of_mem hp),
      by rw [hw x (Finset.mem_insert_self x S), hi]; rfl⟩
  push Not at hhigh
  obtain ⟨b₀, hb₀S, hb₀5⟩ := hhigh
  obtain rfl : S = {b₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hb₀S, fun p hp => Finset.card_le_one.mp hS p hp b₀ hb₀S⟩
  simp only [Finset.mem_singleton, forall_eq]
  by_cases hi5 : i.val < 5
  · have hix : i ≠ x := fun h => by subst h; omega
    by_cases hib : i = b₀
    · subst hib
      refine ⟨pinSeed {i}, pinSeed_mem (by simp), ?_⟩
      rw [hobs.low_lt5 _ _ hi5, pinSeed_not_mem (p := x) (by simpa using hix.symm),
        pinSeed_mem (p := i) (by simp)]; rfl
    · refine ⟨pinSeed {x, b₀}, pinSeed_mem (by simp), ?_⟩
      rw [hobs.low_lt5 _ _ hi5, pinSeed_mem (p := x) (by simp),
        pinSeed_not_mem (p := i) (by simp [hib, hix])]; rfl
  · obtain ⟨w, hb, hw, hi⟩ := hobs.lowBit_one_highBits_one_hiObs_false b₀ i {x} hb₀5 (by omega)
      (by simp) (by simpa using hx)
    exact ⟨w, hb, by rw [hw x (by simp), hi]; rfl⟩

public lemma and_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i x : Fin 64) (hx : 5 ≤ x.val) (Y₁ Y₂ : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val && Y₁ w) ^^ ((obs w).getLsbD i.val && Y₂ w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hl, hi⟩ := hobs.highBits_one_obs_zero_zero {x} l i (by simp) (by simpa using hx)
  have hw := h w
  rw [hl, hi, Bool.false_and, Bool.false_and, Bool.xor_false, hhigh x (by simp)] at hw
  exact Bool.noConfusion hw

public lemma affine1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i 0 0 c hx
  apply hw; rw [h w]
  exact (by decide : ∀ a b e : Bool, (a ^^ e) = (a ^^ b ^^ b ^^ e)) _ _ _

public lemma affine2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j 0 0 c hx
  apply hw; rw [h w]
  exact (by decide : ∀ a b d e : Bool, (a ^^ b ^^ e) = (a ^^ b ^^ d ^^ d ^^ e)) _ _ _ _

public lemma affine3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i j l c hx
  exact hw (h w)

public lemma affine4_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l p x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^
        (obs w).getLsbD l.val ^^ (obs w).getLsbD p.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j l p c hx
  exact hw (h w)

public lemma obs_ne_xor_seedBits_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i a m : Fin 64) (ham : a ≠ m)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hi⟩ := hobs.highPair_flip false ha5 hm5 i
      have hw := h w; rw [hi, hwa, hwm] at hw; exact Bool.noConfusion hw
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt5 i m a (by omega) ha5 fun w => by rw [h w, Bool.xor_comm]
  · by_cases hm5 : 5 ≤ m.val
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt5 i a m (by omega) hm5 h
    · by_cases hi5 : i.val < 5
      · exact highBit_ne_boolBin_bits (a := a) (b := i) (m := m)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 m.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD m a, twoPow_getLsbD_self m,
                decide_eq_false ham] at hw; exact Bool.noConfusion hw)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 a.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD_self a, twoPow_getLsbD a m, decide_eq_false ham.symm] at hw; exact Bool.noConfusion hw)
          true (fun w => by rw [← hobs.low_lt5 _ _ hi5, h w]; rfl)
      · have hia : i ≠ a := fun h' => hi5 (h' ▸ by omega)
        have him : i ≠ m := fun h' => hi5 (h' ▸ by omega)
        obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits ⟨5, by decide⟩ ⟨5, by decide⟩
          i a m le_rfl le_rfl hia him ham
        apply hw
        rw [Bool.xor_self, hobs.low_lt5 _ _ (by omega : a.val < 5),
          hobs.low_lt5 _ _ (by omega : m.val < 5), h w]
        exact (by decide : ∀ x y : Bool, false = ((x ^^ y) ^^ x ^^ y)) _ _

public lemma obs_and_ne_xor_highBits_even {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l a m : Fin 64) (ham : a ≠ m) (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val && Y w) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro h
  obtain ⟨w, hne, hl⟩ := hobs.highBits_ne_obs_false a m l ha hm ham
  have hw := h w
  rw [hl, Bool.false_and] at hw
  exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)

public lemma highPair_ge {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) :
    ∀ p ∈ ({x, y} : Finset (Fin 64)), 5 ≤ p.val := fun p hp => by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hx
  · rw [Finset.mem_singleton.mp hp]; exact hy

public lemma highPair_notMem {x y Q : Fin 64} (hxQ : x ≠ Q) (hyQ : y ≠ Q) :
    Q ∉ ({x, y} : Finset (Fin 64)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hxQ.symm, hyQ.symm⟩

/-! ### Layer 1: Unified Depth-1 Observation Expressions (`Obs1`) -/

/-- A function of `obs` computable with at most 1 gate: constant, input bit, XOR-2, or AND-2. -/
public inductive Obs1 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (c : Bool) : (∀ w, f w = c) → Obs1 obs f
  | bit (p : Fin 64) : (∀ w, f w = (obs w).getLsbD p.val) → Obs1 obs f
  | xor2 (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → Obs1 obs f
  | and2 (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → Obs1 obs f

public lemma Obs1.of_boolBin {obs : u64 → u64} (isXor : Bool) (p q : Fin 64) :
    Obs1 obs (fun w => boolBin isXor ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := by
  cases isXor
  · exact .and2 p q fun _ => rfl
  · exact .xor2 p q fun _ => rfl

/-- Zero-pinned `bit` barrier (allows up to 4 pinned high seed bits). -/
public lemma zeroPinned_obsBit_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {S : Finset (Fin 64)} (hSc : S.card ≤ 4)
    (hSh : ∀ x ∈ S, 5 ≤ x.val) (p : Fin 64)
    (h : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = (obs w).getLsbD p.val) :
    False := by
  obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true (insert b S) p
    ((Finset.card_insert_le b S).trans (by omega))
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hSh⟩)
  have hw := h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
  rw [hlow b (Finset.mem_insert_self b _), hp1] at hw
  exact Bool.noConfusion hw

/-- Master zero-pinned `Obs1` barrier: no high seed bit `b ≥ 5` agrees with an `Obs1` expression
on the subspace where `S` (`|S| ≤ 2`, `b ∉ S`) is `false`. -/
public lemma Obs1.zeroPinned_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {S : Finset (Fin 64)} (hSc : S.card ≤ 2) (hbS : b ∉ S)
    (hSh : ∀ x ∈ S, 5 ≤ x.val) {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = e w) : False := by
  have hFalse : (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = false) → False :=
    fun h0 => by
      have hw := h0 (BitVec.twoPow 64 b.val) fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]
      rw [twoPow_getLsbD_self] at hw
      exact Bool.noConfusion hw
  cases he with
  | const c hc =>
    have h0 := (h 0#64 (fun _ _ => BitVec.getLsbD_zero)).trans (hc 0#64)
    have h1 := (h (BitVec.twoPow 64 b.val) fun x hx => by
      rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]).trans (hc _)
    rw [BitVec.getLsbD_zero] at h0
    rw [twoPow_getLsbD_self] at h1
    exact Bool.noConfusion (h0.trans h1.symm)
  | bit p hp =>
    exact zeroPinned_obsBit_ne_highBit hobs hb5 (by omega) hSh p fun w hw => (h w hw).trans (hp w)
  | xor2 p q hpq =>
    by_cases hpq' : p = q
    · subst hpq'
      exact hFalse fun w hw => by simpa [hpq w, Bool.xor_self] using h w hw
    · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor (insert b S) p q
        ((Finset.card_insert_le b S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hSh⟩) hpq'
      have hw := (h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)).trans (hpq w)
      rw [hlow b (Finset.mem_insert_self b _)] at hw
      exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
  | and2 p q hpq =>
    obtain ⟨w, hlow, hp1, hq1⟩ := hobs.highBits_zero_obs_and (insert b S) p q
      ((Finset.card_insert_le b S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨hb5, hSh⟩)
    have hw := (h w fun x hx => hlow x (Finset.mem_insert_of_mem hx)).trans (hpq w)
    rw [hlow b (Finset.mem_insert_self b _), hp1, hq1] at hw
    exact Bool.noConfusion hw

public lemma Obs1.ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, w.getLsbD b.val = e w) : False :=
  he.zeroPinned_ne_highBit hobs hb5 (S := ∅) (by simp) (by simp) (by simp) fun w _ => h w

public lemma Obs1.and_eq_highBit_imp_true {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {u v : u64 → Bool} (hu : Obs1 obs u)
    (h : ∀ w : u64, w.getLsbD b.val = (u w && v w)) : ∀ w, u w = true := by
  cases hu with
  | const c hc =>
    cases c
    · exact (not_const_highBit b false fun w => by rw [h w, hc w, Bool.false_and]).elim
    · exact hc
  | bit p hp =>
    exact (hobs.obs_and_ne_highBit p b hb5 v fun w => by rw [h w, hp w]).elim
  | xor2 p q hpq =>
    exact (obs_xor_obs_and_ne_highBit hobs p q b hb5 v fun w => by rw [h w, hpq w]).elim
  | and2 p q hpq =>
    exact (hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val && v w) fun w => by
      rw [h w, hpq w, Bool.and_assoc]).elim

/-- Symmetric binary barrier for any two `Obs1` expressions. -/
public lemma obs1_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : Obs1 obs f) (hg : Obs1 obs g)
    (h : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  cases isXor
  · have hf1 := hf.and_eq_highBit_imp_true hobs hb5 fun w => by simpa [boolBin_false] using h w
    exact hg.ne_highBit hobs hb5 fun w => by rw [h w, boolBin_false, hf1 w, Bool.true_and]
  have hConst : ∀ (c : Bool) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = (c ^^ u w)) → False := fun c u hu heq => by
    cases hu with
    | const c₂ hc₂ => exact not_const_highBit b (c ^^ c₂) fun w => by rw [heq w, hc₂ w]
    | bit p hp => exact affine1_ne_highBit hobs p b c hb5 fun w => by rw [heq w, hp w, Bool.xor_comm]
    | xor2 p q hpq => exact affine2_ne_highBit hobs p q b c hb5 fun w => by rw [heq w, hpq w, Bool.xor_comm]
    | and2 p q hpq =>
      exact const_xor_and_ne_highBit hobs c p b hb5 (fun w => (obs w).getLsbD q.val) fun w => by
        rw [heq w, hpq w]
  have hBit : ∀ (p : Fin 64) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = ((obs w).getLsbD p.val ^^ u w)) → False := fun p u hu heq => by
    cases hu with
    | const c hc => exact affine1_ne_highBit hobs p b c hb5 fun w => by rw [heq w, hc w]
    | bit q hq => exact affine2_ne_highBit hobs p q b false hb5 fun w => by rw [heq w, hq w, Bool.xor_false]
    | xor2 q r hqr =>
      exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
        rw [heq w, hqr w, ← Bool.xor_assoc, Bool.xor_false]
    | and2 q r hqr =>
      exact obs_xor_and_ne_highBit_even hobs false p q b hb5 (fun w => (obs w).getLsbD r.val) fun w => by
        rw [heq w, hqr w, Bool.xor_false]
  have hXor2 : ∀ (p q : Fin 64) {u : u64 → Bool}, Obs1 obs u →
      (∀ w, w.getLsbD b.val = (((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val) ^^ u w)) → False :=
    fun p q u hu heq => by
      cases hu with
      | const c hc => exact affine2_ne_highBit hobs p q b c hb5 fun w => by rw [heq w, hc w]
      | bit r hr => exact affine3_ne_highBit hobs p q r b false hb5 fun w => by rw [heq w, hr w, Bool.xor_false]
      | xor2 r s hrs =>
        exact affine4_ne_highBit hobs p q r s b false hb5 fun w => by
          rw [heq w, hrs w, ← Bool.xor_assoc, Bool.xor_false]
      | and2 r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs p q r b hb5 (fun w => (obs w).getLsbD s.val) fun w => by
          rw [heq w, hrs w]
  cases hf with
  | const c hc => exact hConst c hg fun w => by rw [h w, boolBin_true, hc w]
  | bit p hp => exact hBit p hg fun w => by rw [h w, boolBin_true, hp w]
  | xor2 p q hpq => exact hXor2 p q hg fun w => by rw [h w, boolBin_true, hpq w]
  | and2 p q hpq =>
    cases hg with
    | const c hc => exact hConst c (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hc w, Bool.xor_comm]
    | bit r hr => exact hBit r (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hr w, Bool.xor_comm]
    | xor2 r s hrs =>
      exact hXor2 r s (.and2 p q hpq) fun w => by rw [h w, boolBin_true, hrs w, Bool.xor_comm]
    | and2 r s hrs =>
      exact and_xor_and_ne_highBit hobs p r b hb5
        (fun w => (obs w).getLsbD q.val) (fun w => (obs w).getLsbD s.val) fun w => by
          rw [h w, boolBin_true, hpq w, hrs w]

/-- No `Obs1` equals the XOR of two distinct high seed bits `w[a] ^^ w[m]`. -/
public lemma Obs1.ne_xor_highSeedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, e w = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  cases he with
  | const c hc => exact const_ne_xor_bits ham c fun w => (hc w).symm.trans (h w)
  | bit p hp => exact obs_ne_xor_seedBits_even hobs p a m ham fun w => (hp w).symm.trans (h w)
  | xor2 p q hpq =>
    exact hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => (hpq w).symm.trans (h w)
  | and2 p q hpq =>
    exact obs_and_ne_xor_highBits_even hobs p a m ham ha hm (fun w => (obs w).getLsbD q.val) fun w =>
      (hpq w).symm.trans (h w)

/-- No XOR of an observation bit `obs[p]` with an `Obs1` expression equals `w[a] ^^ w[m]`. -/
public lemma Obs1.xor_bit_ne_xor_highSeedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m) (p : Fin 64)
    {e : u64 → Bool} (he : Obs1 obs e)
    (h : ∀ w : u64, ((obs w).getLsbD p.val ^^ e w) = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  cases he with
  | const c hc =>
    obtain ⟨w, hwa, hwm, hp⟩ := hobs.highPair_flip c ha hm p
    have hw := h w; rw [hc w, hwa, hwm, Bool.xor_self, hp] at hw
    cases c <;> simp at hw
  | bit q hq =>
    exact hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by simpa [hq w] using h w
  | xor2 q r hqr =>
    by_cases h1 : p = q
    · subst h1
      exact obs_ne_xor_seedBits_even hobs r a m ham fun w => by
        have hw := h w; rw [hqr w, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hw; exact hw
    by_cases h2 : p = r
    · subst h2
      exact obs_ne_xor_seedBits_even hobs q a m ham fun w => by
        have hw := h w; rw [hqr w] at hw
        rw [← hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (y ^^ x))) _ _
    by_cases h3 : q = r
    · subst h3
      exact obs_ne_xor_seedBits_even hobs p a m ham fun w => by
        have hw := h w; rwa [hqr w, Bool.xor_self, Bool.xor_false] at hw
    obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits a m p q r ha hm h1 h2 h3
    exact hw (by have h' := h w; rw [hqr w, ← Bool.xor_assoc] at h'; exact h'.symm)
  | and2 q r hqr =>
    by_cases hpq : p = q
    · subst hpq
      exact obs_and_ne_xor_highBits_even hobs p a m ham ha hm (fun w => !(obs w).getLsbD r.val) fun w => by
        rw [← h w, hqr w]
        exact (by decide : ∀ x y : Bool, (x && !y) = (x ^^ (x && y))) _ _
    · obtain ⟨w, hlow, hp1, hq0⟩ := hobs.highBits_zero_obs_true_false {a, m} p q
        Finset.card_le_two (highPair_ge ha hm) hpq
      have hw := h w
      rw [hqr w, hp1, hq0, Bool.false_and, Bool.xor_false,
        hlow a (Finset.mem_insert_self a _),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), Bool.xor_self] at hw
      exact Bool.noConfusion hw

/-- Every guess-free wire with at most 1 strictly earlier `const ∪ obs` gate has an `Obs1` trace. -/
public lemma obs1_of_guessFree_prev_le1 (I : EvenParityInv) {u : Wire (64 + digitWidth I.rs) I.c.size}
    (hu : (wireClass I.c u).hasGuess = false)
    (hprev : ∀ s, u = .gate s →
      ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < s)).card = 0) :
    Obs1 I.obs (fun w => I.tr w u) := by
  rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨s, rfl, hsG⟩
  · exact .bit i fun w => I.tr_obs w i
  · by_cases hsc : wireClass I.c (.gate s) = .const
    · exact .const (I.tr 0#64 (.gate s)) fun w =>
        trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
    obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
    have hsng : (wireClass I.c (.gate s)).hasGuess = false := by
      rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
    have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess Gs.wireClass_eq.symm).trans hsng)
    have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ j, v = .gate j → j < s) → (wireClass I.c v).hasGuess = false →
        ∃ i : Fin 64, v = .input (Fin.castAdd _ i) := fun v hvlt hv =>
      (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < s) :=
          Finset.mem_filter.mpr ⟨hjG, hvlt j hj⟩
        exact Finset.notMem_empty j (Finset.card_eq_zero.mp (hprev s rfl) ▸ hjF)
    obtain ⟨i, hi⟩ := hsub Gs.lhs Gs.lhs_lt hl
    obtain ⟨j, hj⟩ := hsub Gs.rhs Gs.rhs_lt hr
    exact pred_of_pointwise (Obs1.of_boolBin Gs.isXor i j) fun w => by
      rw [InvCircuit.tr, Gs.trace_eq, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]

/-! ### Layer 2: `LinTerm` (3-Constructor Unified Barrier) -/

/--
A `LinTerm obs b f` is one of three function shapes used throughout the even-parity impossibility proof:
- `obs1`: a depth-`≤ 1` function of `obs` alone,
- `seedZero S`: vanishes whenever `≤ 2` high seed bits `S` (`b ∉ S`) are `false`,
- `seed1XorObs a p`: `w[a] ^^ obs[p]` for a high seed bit `a ≠ b`.
-/
public inductive LinTerm (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop
  | obs1 : Obs1 obs f → LinTerm obs b f
  | seedZero (S : Finset (Fin 64)) :
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → LinTerm obs b f
  | seed1XorObs (a p : Fin 64) :
      5 ≤ a.val → a ≠ b →
      (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) → LinTerm obs b f

public lemma LinTerm.const {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (c : Bool)
    (h : ∀ w, f w = c) : LinTerm obs b f := .obs1 (.const c h)

public lemma LinTerm.obsBit {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p : Fin 64)
    (h : ∀ w, f w = (obs w).getLsbD p.val) : LinTerm obs b f := .obs1 (.bit p h)

public lemma LinTerm.obsXor {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p q : Fin 64)
    (h : ∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) : LinTerm obs b f :=
  .obs1 (.xor2 p q h)

public lemma LinTerm.obsAnd {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool} (p q : Fin 64)
    (h : ∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) : LinTerm obs b f :=
  .obs1 (.and2 p q h)

public lemma LinTerm.seed {obs : u64 → u64} {b m : Fin 64} (hm5 : 5 ≤ m.val) (hmb : m ≠ b)
    {f : u64 → Bool} (hf : ∀ w, f w = w.getLsbD m.val) : LinTerm obs b f :=
  .seedZero {m} (by simp) (by simpa using hmb.symm) (by simpa using hm5) fun w hw => by
    rw [hf w, hw m (Finset.mem_singleton_self m)]

public lemma LinTerm.seedZero₂ {obs : u64 → u64} {Q x y : Fin 64} (hx5 : 5 ≤ x.val) (hy5 : 5 ≤ y.val)
    (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    LinTerm obs Q f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

public lemma linTerm_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {f : u64 → Bool} (hf : LinTerm obs b f)
    (heq : ∀ w : u64, w.getLsbD b.val = f w) : False := by
  cases hf with
  | obs1 he => exact he.ne_highBit hobs hb5 heq
  | seedZero S _ hbS _ hZ =>
    have hw := heq (BitVec.twoPow 64 b.val)
    rw [hZ _ (fun x hx => by
      rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
      twoPow_getLsbD_self] at hw
    exact Bool.noConfusion hw
  | seed1XorObs a p ha5 _ hap =>
    exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
      rw [heq w, hap w, boolBin_true, Bool.xor_comm]

/-- Symmetric binary barrier for any two `LinTerm`s: kills all 6 unordered pairs cleanly. -/
public lemma linTerm_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : LinTerm obs b f) (hg : LinTerm obs b g)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  cases isXor
  · cases hf with
    | obs1 hu =>
      have hf1 := hu.and_eq_highBit_imp_true hobs hb5 fun w => by simpa [boolBin_false] using heq w
      exact linTerm_ne_highBit hobs hb5 hg fun w => by rw [heq w, boolBin_false, hf1 w, Bool.true_and]
    | seedZero S _ hbS _ hZ =>
      have hw := heq (BitVec.twoPow 64 b.val)
      rw [boolBin_false, hZ _ (fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
        Bool.false_and, twoPow_getLsbD_self] at hw
      exact Bool.noConfusion hw
    | seed1XorObs a p ha5 _ hap =>
      obtain ⟨w, hhigh, hp1⟩ := hobs.highBits_one_obs_true {b, a} p
        (Finset.card_le_two.trans (by norm_num)) (highPair_ge hb5 ha5)
      have hw := heq w
      rw [boolBin_false, hap w, hhigh b (Finset.mem_insert_self b _),
        hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1,
        Bool.xor_self, Bool.false_and] at hw
      exact Bool.noConfusion hw
  have hSeedZero : ∀ {S : Finset (Fin 64)} {u v : u64 → Bool},
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → u w = false) →
      LinTerm obs b v → (∀ w, w.getLsbD b.val = (u w ^^ v w)) → False := by
    intro S u v hSc hbS hSh hZ hv heq'
    cases hv with
    | obs1 he =>
      exact he.zeroPinned_ne_highBit hobs hb5 hSc hbS hSh fun w hw => by
        rw [heq' w, hZ w hw, Bool.false_xor]
    | seedZero S₂ _ hbS₂ _ hZ₂ =>
      have hw := heq' (BitVec.twoPow 64 b.val)
      rw [hZ _ (fun x hx => by rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
        hZ₂ _ (fun x hx => by rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS₂ hx)]),
        Bool.xor_false, twoPow_getLsbD_self] at hw
      exact Bool.noConfusion hw
    | seed1XorObs a p ha5 _ hap =>
      exact zeroPinned_obsBit_ne_highBit hobs hb5 ((Finset.card_insert_le a S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, hSh⟩) p fun w hw => by
        rw [heq' w, hZ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
          hap w, hw a (Finset.mem_insert_self a _), Bool.false_xor, Bool.false_xor]
  have hSeed1 : ∀ {a p : Fin 64} {u v : u64 → Bool}, 5 ≤ a.val → a ≠ b →
      (∀ w, u w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) →
      Obs1 obs v → (∀ w, w.getLsbD b.val = (u w ^^ v w)) → False := fun {a p u v} ha5 hab hap hv heq' =>
    hv.xor_bit_ne_xor_highSeedBits hobs hb5 ha5 hab.symm p fun w => by
      have hw := heq' w; rw [hap w] at hw
      rw [hw]; exact (by decide : ∀ x y z : Bool, (y ^^ z) = (((x ^^ y) ^^ z) ^^ x)) _ _ _
  cases hf with
  | obs1 hf1 =>
    cases hg with
    | obs1 hg1 => exact obs1_bin_ne_highBit hobs hb5 true hf1 hg1 heq
    | seedZero S hSc hbS hSh hZ =>
      exact hSeedZero hSc hbS hSh hZ (.obs1 hf1) fun w => by rw [heq w, boolBin_true, Bool.xor_comm]
    | seed1XorObs a p ha5 hab hap =>
      exact hSeed1 ha5 hab hap hf1 fun w => by rw [heq w, boolBin_true, Bool.xor_comm]
  | seedZero S hSc hbS hSh hZ =>
    exact hSeedZero hSc hbS hSh hZ hg fun w => by simpa [boolBin_true] using heq w
  | seed1XorObs a₁ p ha₁5 ha₁b ha₁p =>
    cases hg with
    | obs1 hg1 => exact hSeed1 ha₁5 ha₁b ha₁p hg1 fun w => by simpa [boolBin_true] using heq w
    | seedZero S hSc hbS hSh hZ =>
      exact hSeedZero hSc hbS hSh hZ (.seed1XorObs a₁ p ha₁5 ha₁b ha₁p) fun w => by
        rw [heq w, boolBin_true, Bool.xor_comm]
    | seed1XorObs a₂ q ha₂5 ha₂b ha₂q =>
      exact (Obs1.xor2 p q (f := fun w => (obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)
        fun _ => rfl).zeroPinned_ne_highBit hobs hb5 (S := {a₁, a₂}) Finset.card_le_two
        (highPair_notMem ha₁b ha₂b) (highPair_ge ha₁5 ha₂5) fun w hw => by
        rw [heq w, boolBin_true, ha₁p w, ha₂q w, hw a₁ (Finset.mem_insert_self a₁ _),
          hw a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)),
          Bool.false_xor, Bool.false_xor]

/-! ### Layer 3: Obs-Only Gate Elimination and Even-Parity Classification -/

inductive ObsDepth2 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (b : Bool) : (∀ w, f w = b) → ObsDepth2 obs f
  | bit (i : Fin 64) (c : Bool) : (∀ w, f w = ((obs w).getLsbD i.val ^^ c)) → ObsDepth2 obs f
  | xor2 (i j : Fin 64) (c : Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c)) → ObsDepth2 obs f
  | xor3 (i j l : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val)) →
      ObsDepth2 obs f
  | andBit (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val && Y w)) → ObsDepth2 obs f
  | andXor (i j : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) → ObsDepth2 obs f
  | xorBitAnd (l i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f
  | xorConstAnd (c : Bool) (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (c ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f

lemma obsDepth2_of_input_bin {obs : u64 → u64} (isXor : Bool) (i : Fin 64) {g : u64 → Bool}
    (hg : Obs1 obs g) :
    ObsDepth2 obs (fun w => boolBin isXor ((obs w).getLsbD i.val) (g w)) := by
  cases isXor
  · exact .andBit i g fun _ => rfl
  · cases hg with
    | const b hb => exact .bit i b fun w => by rw [boolBin_true, hb w]
    | bit p hp => exact .xor2 i p false fun w => by rw [boolBin_true, hp w, Bool.xor_false]
    | xor2 p q hpq => exact .xor3 i p q fun w => by rw [boolBin_true, hpq w, Bool.xor_assoc]
    | and2 p q hpq =>
      exact .xorBitAnd i p (fun w => (obs w).getLsbD q.val) fun w => by rw [boolBin_true, hpq w]

lemma obsDepth2_of_obs1 {obs : u64 → u64} {f : u64 → Bool} (hf : Obs1 obs f) : ObsDepth2 obs f := by
  cases hf with
  | const b hb => exact .const b hb
  | bit i hi => exact .bit i false fun w => by rw [hi w, Bool.xor_false]
  | xor2 i j hij => exact .xor2 i j false fun w => by rw [hij w, Bool.xor_false]
  | and2 i j hij => exact .andBit i (fun w => (obs w).getLsbD j.val) hij

lemma obsDepth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) {f : u64 → Bool} (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = f w) : False := by
  cases hf with
  | const b hb => exact not_const_highBit k b fun w => (h w).trans (hb w)
  | bit i c hc => exact affine1_ne_highBit hobs i k c hk fun w => (h w).trans (hc w)
  | xor2 i j c hc => exact affine2_ne_highBit hobs i j k c hk fun w => (h w).trans (hc w)
  | xor3 i j l hl =>
    exact affine3_ne_highBit hobs i j l k false hk fun w => by rw [h w, hl w, Bool.xor_false]
  | andBit i Y hY => exact hobs.obs_and_ne_highBit i k hk Y fun w => ((h w).trans (hY w)).symm
  | andXor i j Y hY =>
    exact obs_xor_obs_and_ne_highBit hobs i j k hk Y fun w => ((h w).trans (hY w)).symm
  | xorBitAnd l i Y hY =>
    exact obs_xor_and_ne_highBit_even hobs false l i k hk Y fun w => by rw [h w, hY w, Bool.xor_false]
  | xorConstAnd c i Y hY =>
    exact const_xor_and_ne_highBit hobs c i k hk Y fun w => ((h w).trans (hY w)).symm

lemma obs_bin_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) (p : Fin 64) {f : u64 → Bool}
    (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor ((obs w).getLsbD p.val) (f w)) : False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit p k hk f fun w => (h w).symm
  · cases hf with
    | const b hb => exact affine1_ne_highBit hobs p k b hk fun w => by rw [h w, boolBin_true, hb w]
    | bit i c hc =>
      exact affine2_ne_highBit hobs p i k c hk fun w => by rw [h w, boolBin_true, hc w, Bool.xor_assoc]
    | xor2 i j c hc =>
      exact affine3_ne_highBit hobs p i j k c hk fun w => by
        rw [h w, boolBin_true, hc w]; simp only [Bool.xor_assoc]
    | xor3 i j l hl =>
      exact affine4_ne_highBit hobs p i j l k false hk fun w => by
        rw [h w, boolBin_true, hl w]; simp only [Bool.xor_assoc, Bool.xor_false]
    | andBit i Y hY =>
      exact obs_xor_and_ne_highBit_even hobs false p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_false]
    | andXor i j Y hY =>
      exact obs_xor_obsXor_and_ne_highBit hobs p i j k hk Y fun w => by rw [h w, boolBin_true, hY w]
    | xorBitAnd l i Y hY =>
      exact obs_xor_obs_xor_and_ne_highBit hobs p l i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_assoc]
    | xorConstAnd c i Y hY =>
      exact obs_xor_and_ne_highBit_even hobs c p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w]; simp only [Bool.xor_assoc]

lemma obs_gate0_bin_gate1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {g0 g1 : u64 → Bool}
    (hg0 : Obs1 obs g0)
    (hg1 : Obs1 obs g1 ∨ ∃ (isXor₁ : Bool) (p : Fin 64),
      ∀ w, g1 w = boolBin isXor₁ ((obs w).getLsbD p.val) (g0 w))
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (g0 w) (g1 w)) : False := by
  rcases hg1 with hg1D | ⟨isXor₁, p, hg1E⟩
  · exact obs1_bin_ne_highBit hobs hk isXor hg0 hg1D h
  · cases isXor
    · have hg01 := hg0.and_eq_highBit_imp_true hobs hk fun w => by simpa [boolBin_false] using h w
      exact obsDepth2_ne_highBit hobs hk (obsDepth2_of_input_bin isXor₁ p (.const true hg01))
        fun w => by rw [h w, boolBin_false, hg01 w, Bool.true_and, hg1E w, hg01 w]
    · cases isXor₁
      · exact not_obs_and_ne_highBit hobs p k hk g0 fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_false]
          exact (by decide : ∀ a b : Bool, ((!b) && a) = (a ^^ (b && a))) _ _
      · exact affine1_ne_highBit hobs p k false hk fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_true, Bool.xor_false]
          exact (by decide : ∀ a b : Bool, (a ^^ (b ^^ a)) = b) _ _

/-- No high seed bit `k ≥ 5` can be computed by an obs-only subcircuit of at most 3 gates. -/
public lemma high_obs_output_impossible (I : EvenParityInv) {k : Fin 64}
    (hk : k ∈ outputsOf I.c .obs) (hk5 : 5 ≤ k.val) : False := by
  have hGate0 : ∀ {r₀ : Fin I.c.size}, r₀.val = 0 → (wireClass I.c (.gate r₀)).hasGuess = false →
      Obs1 I.obs (fun w => I.tr w (.gate r₀)) := fun {r₀} hr₀ hng =>
    obs1_of_guessFree_prev_le1 I hng fun s hs => Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ => by
        have := congrArg Fin.val (Wire.gate.inj hs); omega)
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exact affine1_ne_highBit I.hobs i k false hk5 fun w => by
      rw [← I.tr_output w k, hi, I.tr_obs, Bool.xor_false]
  · have := mem_outputsOf.mp hk; rw [hj, wireClass_natAdd] at this; simp at this
  · have hrO : r ∈ gatesOf I.c .obs := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
    have hr3 : r.val < 3 := lt_of_lt_of_le r.isLt I.hsize
    have hng_r : (wireClass I.c (.gate r)).hasGuess = false := by rw [mem_gatesOf.mp hrO]
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
    · exact (hGate0 hr0 hng_r).ne_highBit I.hobs hk5 fun w => (I.tr_gate_of_output hr w).symm
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w u) := fun u hult hu => by
        rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact .bit i fun w => I.tr_obs w i
        · have hj0 : j.val = 0 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          exact hGate0 hj0 hjng
      exact obs1_bin_ne_highBit I.hobs hk5 G.isXor
        (harg G.lhs G.lhs_lt hl) (harg G.rhs G.rhs_lt hr')
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      let r₀ : Fin I.c.size := ⟨0, by omega⟩
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hgate1_shape : (wireClass I.c (.gate r₁)).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w (.gate r₁)) ∨
          ((wireClass I.c (.gate r₀)).hasGuess = false ∧
            ∃ (isXor₁ : Bool) (p : Fin 64),
              ∀ w, I.tr w (.gate r₁) = boolBin isXor₁ ((I.obs w).getLsbD p.val) (I.tr w (.gate r₀))) := by
        intro h1ng
        by_cases hc1 : wireClass I.c (.gate r₁) = .const
        · exact Or.inl (.const (I.tr 0#64 (.gate r₁)) fun w =>
            trace_const_of_empty_support I.c _ hc1 (I.env w) (I.env 0#64))
        obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ hc1
        have ⟨hl₁, hr₁⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasGuess G₁.wireClass_eq.symm).trans h1ng)
        have hchild1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ j, u = .gate j → j < r₁) → (wireClass I.c u).hasGuess = false →
            (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
            (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) := fun u hult hu => by
          rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
          · exact Or.inl h
          · have hjeq : j = r₀ := Fin.ext (by have : j.val < r₁.val := hult j rfl; simp [r₀, r₁] at this ⊢; omega)
            subst hjeq
            exact Or.inr ⟨rfl, by rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]⟩
        rcases hchild1 G₁.lhs G₁.lhs_lt hl₁ with ⟨i, hi⟩ | ⟨hL0, h0ng⟩ <;>
          rcases hchild1 G₁.rhs G₁.rhs_lt hr₁ with ⟨j, hj⟩ | ⟨hR0, h0ng'⟩
        · exact Or.inl (pred_of_pointwise (Obs1.of_boolBin G₁.isXor i j) fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs])
        · exact Or.inr ⟨h0ng', G₁.isXor, i, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hi, hR0, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs]⟩
        · exact Or.inr ⟨h0ng, G₁.isXor, j, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hL0, hj, boolBin_comm, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs]⟩
        · left
          cases his : G₁.isXor
          · exact pred_of_pointwise (hGate0 rfl h0ng) fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_false, Bool.and_self]
          · exact .const false fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_true, Bool.xor_self]
      have hchild2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          Obs1 I.obs (fun w => I.tr w u) ∨
          (u = .gate r₁ ∧ (wireClass I.c (.gate r₁)).hasGuess = false) := fun u hult hu => by
        rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact Or.inl (.bit i fun w => I.tr_obs w i)
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · exact Or.inl (hGate0 hj0 hjng)
          · have hj1' : j = r₁ := Fin.ext hj1
            exact Or.inr ⟨congrArg Wire.gate hj1', hj1' ▸ hjng⟩
      have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
      have hWithR1 : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor (I.tr w u) (I.tr w (.gate r₁))) → False := by
        intro u hult hung h1ng heq
        rcases wire_cases_guessFree hung with ⟨p, rfl⟩ | ⟨j, rfl, hjG⟩
        · rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
          · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p (obsDepth2_of_obs1 h1D) fun w => by
              simpa [I.tr_obs] using heq w
          · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p
              (obsDepth2_of_input_bin isXor₁ q (hGate0 rfl h0ng)) fun w => by
                rw [heq w, I.tr_obs, hq w]
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · have hjeq : j = r₀ := Fin.ext hj0; subst hjeq
            rcases hgate1_shape h1ng with h1D | ⟨_, isXor₁, q, hq⟩
            · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (hGate0 rfl hjng) (Or.inl h1D) heq
            · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (hGate0 rfl hjng)
                (Or.inr ⟨isXor₁, q, hq⟩) heq
          · have hjeq : j = r₁ := Fin.ext hj1; subst hjeq
            cases his : G.isXor
            · rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
              · exact h1D.ne_highBit I.hobs hk5 fun w => by
                  rw [heq w, his, boolBin_false, Bool.and_self]
              · exact obsDepth2_ne_highBit I.hobs hk5
                  (obsDepth2_of_input_bin isXor₁ q (hGate0 rfl h0ng)) fun w => by
                    rw [heq w, his, boolBin_false, Bool.and_self, hq w]
            · exact not_const_highBit k false fun w => by
                rw [heq w, his, boolBin_true, Bool.xor_self]
      rcases hchild2 G.lhs G.lhs_lt hl with hL | ⟨hL1, h1ng⟩
      · rcases hchild2 G.rhs G.rhs_lt hr' with hR | ⟨hR1, h1ng⟩
        · exact obs1_bin_ne_highBit I.hobs hk5 G.isXor hL hR hval
        · exact hWithR1 G.lhs G.lhs_lt hl h1ng fun w => by rw [hval w, hR1]
      · exact hWithR1 G.rhs G.rhs_lt hr' h1ng fun w => by rw [hval w, hL1, boolBin_comm]

public lemma classify_circuit_even (I : EvenParityInv) :
    EvenCovered I.toInvCircuit ∨ EvenOneSlack I.toInvCircuit ∨ TwoSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum := I.toInvCircuit.card_outputs_classes
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk =>
    mem_lowBits.mpr (by by_contra hlt; exact high_obs_output_impossible I hk (by omega))
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hmixLe3 : (outputsOf I.c .mix).card ≤ 3 := by omega
  by_cases h58 : (outputsOf I.c .guess).card = 58
  · exact Or.inl ⟨by rw [h58] at hcap ⊢; exact le_antisymm hle hcap, hobsSub5, by omega⟩
  · by_cases h57 : (outputsOf I.c .guess).card = 57
    · exact Or.inr (Or.inl ⟨by rw [h57]; exact hle, hobsSub5, by omega⟩)
    · have h56 : (outputsOf I.c .guess).card = 56 := by omega
      exact Or.inr (Or.inr ⟨by rw [h56]; exact hle,
        Finset.eq_of_subset_of_card_le hobsSub5 (by omega), by omega⟩)

/-- An obs-only gate inside a `const ∪ obs` subcircuit of size `≤ 2` cannot equal `w[a] ^^ w[m]`. -/
public lemma obsGate_le2_ne_xor_highSeedBits (I : EvenParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hprev_le1 : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r')).card ≤ 1 := by
    have hrU : r' ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr'O
    have hssub := Finset.card_lt_card
      ((Finset.filter_ssubset (p := fun s => s < r')).mpr ⟨r', hrU, lt_irrefl r'⟩)
    have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
    omega
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
      Obs1 I.obs (fun w => I.tr w u) := fun u hult hu =>
    obs1_of_guessFree_prev_le1 I hu fun s hs => Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j hj hjlt => by
        have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') := by
          have hsG : s ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := by
            rcases wire_cases_guessFree hu with ⟨_, h'⟩ | ⟨s', h', hs'G⟩
            · rw [hs] at h'; cases h'
            · rw [hs] at h'; exact Wire.gate.inj h' ▸ hs'G
          exact Finset.mem_filter.mpr ⟨hsG, hult s hs⟩
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
          Finset.mem_filter.mpr ⟨hj, lt_trans hjlt (hult s hs)⟩
        exact lt_irrefl _ ((Finset.card_le_one.mp hprev_le1 j hjF s hsF) ▸ hjlt))
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
  have hbin : ∀ w : u64, boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (G.trace_eq (I.env w)).symm.trans (hval w)
  have hkillInput : ∀ (p : Fin 64) {f : u64 → Bool}, Obs1 I.obs f →
      (∀ w, boolBin G.isXor ((I.obs w).getLsbD p.val) (f w) =
        (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := fun p f hf heq => by
    cases his : G.isXor
    · exact obs_and_ne_xor_highBits_even I.hobs p a m ham ha hm f fun w => by
        simpa [his, boolBin_false] using heq w
    · exact hf.xor_bit_ne_xor_highSeedBits I.hobs ha hm ham p fun w => by
        simpa [his, boolBin_true] using heq w
  rcases wire_cases_guessFree hl with ⟨p, hL⟩ | ⟨s, hL, hsG⟩
  · exact hkillInput p (hleaf G.rhs G.rhs_lt hr) fun w => by simpa [hL, I.tr_obs] using hbin w
  rcases wire_cases_guessFree hr with ⟨q, hR⟩ | ⟨s', hR, hs'G⟩
  · exact hkillInput q (hleaf G.lhs G.lhs_lt hl) fun w => by
      rw [boolBin_comm]; simpa [hR, I.tr_obs] using hbin w
  obtain rfl : s = s' := Finset.card_le_one.mp hprev_le1
    s (Finset.mem_filter.mpr ⟨hsG, G.lhs_lt s hL⟩)
    s' (Finset.mem_filter.mpr ⟨hs'G, G.rhs_lt s' hR⟩)
  cases his : G.isXor
  · exact (hleaf G.lhs G.lhs_lt hl).ne_xor_highSeedBits I.hobs ha hm ham fun w => by
      simpa [his, hL, hR, boolBin_false, Bool.and_self] using hbin w
  · exact const_ne_xor_bits ham false fun w => by
      simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hbin w

/-! ### Layer 4: True-Pinning Barriers (`PinnedAtom`, `SmallPinnedAtom`, `DigitKind`) -/

/-- Under true-pinning of `T` and up to 2 extra high seed bits `Y` (`b ∉ Y`), `f` reduces to a
1-bit affine function `c ^^ (fl && obs[p])`. -/
@[expose] public def PinnedAtom (obs : u64 → u64) (T : Finset (Fin 64)) (b : Fin 64)
    (f : u64 → Bool) : Prop :=
  ∃ (Y : Finset (Fin 64)) (c fl : Bool) (p : Fin 64), Y.card ≤ 2 ∧ (∀ y ∈ Y, 5 ≤ y.val ∧ y ≠ b) ∧
    ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → (∀ y ∈ Y, w.getLsbD y.val = true) →
      f w = (c ^^ (fl && (obs w).getLsbD p.val))

public lemma PinnedAtom.zero {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (hf : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → f w = false) : PinnedAtom obs T b f :=
  ⟨∅, false, false, 0, by simp, by simp, fun w hw _ => by rw [hf w hw]; rfl⟩

public lemma PinnedAtom.obsBit {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (p : Fin 64) (hf : ∀ w, f w = (obs w).getLsbD p.val) : PinnedAtom obs T b f :=
  ⟨∅, false, true, p, by simp, by simp, fun w _ _ => by rw [hf w, Bool.true_and, Bool.false_xor]⟩

public lemma PinnedAtom.seed {obs : u64 → u64} {T : Finset (Fin 64)} {b y : Fin 64} {f : u64 → Bool}
    (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (fl : Bool) (p : Fin 64)
    (hf : ∀ w, f w = (w.getLsbD y.val ^^ (fl && (obs w).getLsbD p.val))) : PinnedAtom obs T b f :=
  ⟨{y}, true, fl, p, by simp, by simpa using ⟨hy5, hyb⟩, fun w _ hY => by
    rw [hf w, hY y (Finset.mem_singleton_self y)]⟩

public lemma PinnedAtom.seed2 {obs : u64 → u64} {T : Finset (Fin 64)} {b y y' : Fin 64}
    {f : u64 → Bool} (hy5 : 5 ≤ y.val) (hyb : y ≠ b) (hy'5 : 5 ≤ y'.val) (hy'b : y' ≠ b)
    (isX fl : Bool) (p : Fin 64)
    (hf : ∀ w, f w = (boolBin isX (w.getLsbD y.val) (w.getLsbD y'.val) ^^
      (fl && (obs w).getLsbD p.val))) :
    PinnedAtom obs T b f :=
  ⟨{y, y'}, boolBin isX true true, fl, p, Finset.card_le_two, by simp [hy5, hyb, hy'5, hy'b],
    fun w _ hY => by rw [hf w, hY y (by simp), hY y' (by simp)]⟩

public lemma PinnedAtom.mono {obs : u64 → u64} {T T' : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (hf : PinnedAtom obs T b f) (hTT' : T ⊆ T') : PinnedAtom obs T' b f := by
  obtain ⟨Y, c, fl, p, hYc, hY, hv⟩ := hf
  exact ⟨Y, c, fl, p, hYc, hY, fun w hw hwY => hv w (fun x hx => hw x (hTT' hx)) hwY⟩

public lemma PinnedAtom.of_fn {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64} {f : u64 → Bool}
    (p : Fin 64) (F : Bool → Bool)
    (hf : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → f w = F ((obs w).getLsbD p.val)) :
    PinnedAtom obs T b f :=
  ⟨∅, F false, F false ^^ F true, p, by simp, by simp, fun w hw _ => by
    rw [hf w hw]
    cases (obs w).getLsbD p.val <;> cases F false <;> cases F true <;> rfl⟩

public lemma PinnedAtom.obs_bin_seed {obs : u64 → u64} {T : Finset (Fin 64)} {b m : Fin 64}
    {f : u64 → Bool} (hm5 : 5 ≤ m.val) (hmb : m ≠ b) (i : Fin 64) (isX : Bool)
    (hf : ∀ w, f w = boolBin isX ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    PinnedAtom obs T b f :=
  ⟨{m}, isX, true, i, by simp, by simpa using ⟨hm5, hmb⟩, fun w _ hY => by
    rw [hf w, hY m (Finset.mem_singleton_self m)]
    cases isX <;> cases (obs w).getLsbD i.val <;> rfl⟩

public lemma PinnedAtom.bin_zero {obs : u64 → u64} {T : Finset (Fin 64)} {b : Fin 64}
    {d g f : u64 → Bool} (hd : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) → d w = false)
    (hg : PinnedAtom obs T b g) (isX : Bool) (hf : ∀ w, f w = boolBin isX (g w) (d w)) :
    PinnedAtom obs T b f := by
  cases isX
  · exact .zero fun w hw => by rw [hf w, hd w hw, boolBin_false, Bool.and_false]
  · obtain ⟨Y, c, fl, p, hYc, hY, hv⟩ := hg
    exact ⟨Y, c, fl, p, hYc, hY, fun w hw hwY => by
      rw [hf w, hd w hw, boolBin_true, Bool.xor_false, hv w hw hwY]⟩

public lemma forcedGate_eq {b : Fin 64} {S : Finset (Fin 64)} {d g : u64 → Bool}
    (hd : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → d w = false) (isX : Bool)
    (heq : ∀ w, w.getLsbD b.val = boolBin isX (d w) (g w)) :
    ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → w.getLsbD b.val = g w :=
  forcedDigit_copy isX hd fun w => by rw [heq w, boolBin_comm]

public lemma pinnedAtom_solve {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Finset (Fin 64)}
    {b b' : Fin 64} (hb5 : 5 ≤ b.val) (hT : ∀ x ∈ T, 5 ≤ x.val) (hTc : T.card ≤ 6)
    {e y : u64 → Bool} (hy : PinnedAtom obs T b' y) (isX : Bool)
    (heq : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
      w.getLsbD b.val = boolBin isX (e w) (y w)) :
    PinnedAtom obs (insert b T) b' e := by
  obtain ⟨Y, c, fl, p, hYc, hY, hyv⟩ := hy
  have hpin : ∀ {w : u64}, (∀ x ∈ insert b T, w.getLsbD x.val = true) →
      (∀ x ∈ T, w.getLsbD x.val = true) ∧ w.getLsbD b.val = true := fun hw =>
    ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw b (Finset.mem_insert_self b T)⟩
  cases isX
  · by_cases hc : fl = false ∧ c = true
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨Y, true, false, p, hYc, hY, fun w hw hwY => ?_⟩
      have h := heq w (hpin hw).1
      rw [(hpin hw).2, hyv w (hpin hw).1 hwY, boolBin_false, Bool.false_and, Bool.xor_false,
        Bool.and_true] at h
      rw [Bool.false_and, Bool.xor_false]
      exact h.symm
    · exfalso
      have hcard : (insert b (T ∪ Y)).card ≤ 9 :=
        (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le T Y; omega)
      have hhigh : ∀ x ∈ insert b (T ∪ Y), 5 ≤ x.val := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_union] at hx
        rcases hx with rfl | hx | hx
        exacts [hb5, hT x hx, (hY x hx).1]
      obtain ⟨w, hw, hp⟩ : ∃ w : u64, (∀ x ∈ insert b (T ∪ Y), w.getLsbD x.val = true) ∧
          (obs w).getLsbD p.val = c := by
        cases c
        · exact hobs.highBits_one_obs_false _ p hcard hhigh
        · exact hobs.highBits_one_obs_true _ p hcard hhigh
      have hwT : ∀ x ∈ T, w.getLsbD x.val = true := fun x hx => hw x (by simp [hx])
      have h := heq w hwT
      rw [hw b (Finset.mem_insert_self _ _), hyv w hwT fun x hx => hw x (by simp [hx]), hp,
        boolBin_false] at h
      revert h hc
      cases fl <;> cases c <;> cases e w <;> decide
  · refine ⟨Y, !c, fl, p, hYc, hY, fun w hw hwY => ?_⟩
    have h := heq w (hpin hw).1
    rw [(hpin hw).2, hyv w (hpin hw).1 hwY, boolBin_true] at h
    revert h
    cases e w <;> cases c <;> cases (fl && (obs w).getLsbD p.val) <;> decide

@[expose] public def SmallPinnedAtom (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop :=
  ∃ T : Finset (Fin 64), T.card ≤ 2 ∧ (∀ x ∈ T, 5 ≤ x.val ∧ x ≠ b) ∧ PinnedAtom obs T b f

public lemma PinnedAtom.small {obs : u64 → u64} {b : Fin 64} {f : u64 → Bool}
    (hf : PinnedAtom obs ∅ b f) : SmallPinnedAtom obs b f :=
  ⟨∅, by simp, by simp, hf⟩

public lemma pinnedObsFn_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {V : Finset (Fin 64)} {b : Fin 64} (hb5 : 5 ≤ b.val) (hbV : b ∉ V) (hV : ∀ x ∈ V, 5 ≤ x.val)
    (hVc : V.card ≤ 8) (i j : Fin 64) (G : Bool → Bool → Bool)
    (heq : ∀ w : u64, (∀ x ∈ V, w.getLsbD x.val = true) →
      w.getLsbD b.val = G ((obs w).getLsbD i.val) ((obs w).getLsbD j.val)) : False := by
  have hVc' : (insert b V).card ≤ 9 := (Finset.card_insert_le b V).trans (by omega)
  have hVh : ∀ x ∈ insert b V, 5 ≤ x.val := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [hb5, hV x hx]
  have hV' : ∀ {w : u64}, (∀ x ∈ insert b V, w.getLsbD x.val = true) →
      (∀ x ∈ V, w.getLsbD x.val = true) ∧ w.getLsbD b.val = true := fun hw =>
    ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw b (Finset.mem_insert_self b V)⟩
  by_cases hzero : ∃ x y : Bool, (i = j → x = y) ∧ G x y = false
  · obtain ⟨x, y, hxy, hG⟩ := hzero
    obtain ⟨w, hw, hi, hj⟩ : ∃ w : u64, (∀ p ∈ insert b V, w.getLsbD p.val = true) ∧
        (obs w).getLsbD i.val = x ∧ (obs w).getLsbD j.val = y := by
      by_cases hij : i = j
      · subst hij
        obtain rfl := hxy rfl
        cases x
        · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert b V) i hVc' hVh
          exact ⟨w, hw, hi, hi⟩
        · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true (insert b V) i hVc' hVh
          exact ⟨w, hw, hi, hi⟩
      · exact hobs.highBits_one_obs_pattern (insert b V) i j x y hVc' hVh hij
    have h := heq w (hV' hw).1
    rw [(hV' hw).2, hi, hj, hG] at h
    exact Bool.noConfusion h
  · push Not at hzero
    have h := heq (pinSeed V) fun x hx => pinSeed_mem hx
    rw [pinSeed_not_mem hbV] at h
    exact hzero _ _ (fun hij => by rw [hij]) h.symm

public lemma pinnedAtom_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {T : Finset (Fin 64)} {b : Fin 64} (hb5 : 5 ≤ b.val) (hbT : b ∉ T) (hT : ∀ x ∈ T, 5 ≤ x.val)
    (hTc : T.card ≤ 4) {f g : u64 → Bool} (hf : PinnedAtom obs T b f) (hg : PinnedAtom obs T b g)
    (isX : Bool)
    (heq : ∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
      w.getLsbD b.val = boolBin isX (f w) (g w)) : False := by
  obtain ⟨Yf, cf, ff, pf, hYfc, hYf, hfv⟩ := hf
  obtain ⟨Yg, cg, fg, pg, hYgc, hYg, hgv⟩ := hg
  have hmem : ∀ {x}, x ∈ T ∪ Yf ∪ Yg → 5 ≤ x.val ∧ x ≠ b := fun {x} hx => by
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    exacts [⟨hT x hx, fun h => hbT (h ▸ hx)⟩, hYf x hx, hYg x hx]
  have hpin : ∀ {w : u64}, (∀ x ∈ T ∪ Yf ∪ Yg, w.getLsbD x.val = true) →
      (∀ x ∈ T, w.getLsbD x.val = true) ∧ (∀ x ∈ Yf, w.getLsbD x.val = true) ∧
        ∀ x ∈ Yg, w.getLsbD x.val = true := fun hw =>
    ⟨fun x hx => hw x (by simp [hx]), fun x hx => hw x (by simp [hx]),
      fun x hx => hw x (by simp [hx])⟩
  refine pinnedObsFn_ne_highBit hobs hb5 (fun h => (hmem h).2 rfl) (fun x hx => (hmem hx).1)
    ((Finset.card_union_le _ _).trans (by have := Finset.card_union_le T Yf; omega)) pf pg
    (fun x y => boolBin isX (cf ^^ (ff && x)) (cg ^^ (fg && y))) fun w hw => ?_
  obtain ⟨hwT, hwf, hwg⟩ := hpin hw
  rw [heq w hwT, hfv w hwT hwf, hgv w hwT hwg]

public lemma pinnedGate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {b : Fin 64}
    (hb5 : 5 ≤ b.val) {f g : u64 → Bool} (hf : SmallPinnedAtom obs b f)
    (hg : SmallPinnedAtom obs b g) (isX : Bool)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isX (f w) (g w)) : False := by
  obtain ⟨Tf, hTfc, hTf, hf⟩ := hf
  obtain ⟨Tg, hTgc, hTg, hg⟩ := hg
  have hmem : ∀ x ∈ Tf ∪ Tg, 5 ≤ x.val ∧ x ≠ b := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    exacts [hTf x hx, hTg x hx]
  exact pinnedAtom_bin_ne_highBit hobs hb5 (fun h => (hmem b h).2 rfl) (fun x hx => (hmem x hx).1)
    ((Finset.card_union_le Tf Tg).trans (by omega)) (hf.mono Finset.subset_union_left)
    (hg.mono Finset.subset_union_right) isX fun w _ => heq w

@[expose] public def DigitKind (obs : u64 → u64) (b x i : Fin 64) (d : u64 → Bool) : Prop :=
  (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, d w = w.getLsbD m.val) ∨
  (∀ w, d w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) ∨
  (∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ b) ∧
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false)

public lemma DigitKind.boolBin_small {obs : u64 → u64} {b x i : Fin 64} (hx5 : 5 ≤ x.val) (hxb : x ≠ b)
    {d e : u64 → Bool} (hd : DigitKind obs b x i d) (he : DigitKind obs b x i e) (isX : Bool) :
    SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := by
  have hzero : ∀ {d e : u64 → Bool} (isX : Bool), DigitKind obs b x i e →
      (∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ b) ∧
        ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) →
      SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := by
    intro d e isX he ⟨S, hSc, hSP, hF⟩
    cases isX
    · exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero fun w hw => by
        rw [boolBin_false, hF w hw, Bool.false_and]⟩
    rcases he with ⟨m, hm5, hmb, hm⟩ | hxv | ⟨S', hS'c, hS'P, hF'⟩
    · exact ⟨S, hSc.trans (by norm_num), hSP, {m}, true, false, 0, by simp, by simpa using ⟨hm5, hmb⟩,
        fun w hw hY => by
          show boolBin true _ _ = _
          rw [boolBin_true, hF w hw, hm w, hY m (Finset.mem_singleton_self m)]; rfl⟩
    · exact ⟨S, hSc.trans (by norm_num), hSP, {x}, true, true, i, by simp, by simpa using ⟨hx5, hxb⟩,
        fun w hw hY => by
          show boolBin true _ _ = _
          rw [boolBin_true, hF w hw, hxv w, hY x (Finset.mem_singleton_self x), Bool.true_and,
            Bool.false_xor]⟩
    · refine ⟨S ∪ S', (Finset.card_union_le S S').trans (by omega), fun p hp => ?_,
        PinnedAtom.zero fun w hw => ?_⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        exacts [hSP p hp, hS'P p hp]
      · show boolBin true _ _ = _
        rw [boolBin_true, hF w fun p hp => hw p (Finset.mem_union_left _ hp),
          hF' w fun p hp => hw p (Finset.mem_union_right _ hp)]; rfl
  have hseedObs : ∀ {m : Fin 64} {d e : u64 → Bool}, 5 ≤ m.val → m ≠ b →
      (∀ w, d w = w.getLsbD m.val) → (∀ w, e w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) →
      SmallPinnedAtom obs b (fun w => boolBin isX (d w) (e w)) := fun {m d e} hm5 hmb hm hxv =>
    PinnedAtom.small ⟨{m, x}, boolBin isX true true, true, i, Finset.card_le_two,
      by simp [hm5, hmb, hx5, hxb], fun w _ hY => by
        show boolBin isX (d w) (e w) = _
        rw [hm w, hxv w, hY m (by simp), hY x (by simp), Bool.true_and]
        cases isX <;> cases (obs w).getLsbD i.val <;> rfl⟩
  rcases hd with ⟨m, hm5, hmb, hm⟩ | hxv | hdz
  · rcases he with ⟨m', hm'5, hm'b, hm'⟩ | hxv' | hez
    · exact (PinnedAtom.seed2 hm5 hmb hm'5 hm'b isX false 0 fun w => by
        rw [hm w, hm' w, Bool.false_and, Bool.xor_false]).small
    · exact hseedObs hm5 hmb hm hxv'
    · simpa only [boolBin_comm] using hzero isX (Or.inl ⟨m, hm5, hmb, hm⟩) hez
  · rcases he with ⟨m', hm'5, hm'b, hm'⟩ | hxv' | hez
    · simpa only [boolBin_comm] using hseedObs hm'5 hm'b hm' hxv
    · cases isX
      · exact (PinnedAtom.seed hx5 hxb true i fun w => by
          rw [boolBin_false, hxv w, hxv' w, Bool.and_self, Bool.true_and]).small
      · exact PinnedAtom.small (PinnedAtom.zero fun w _ => by
          rw [boolBin_true, hxv w, hxv' w, Bool.xor_self])
    · simpa only [boolBin_comm] using hzero isX (Or.inr (Or.inl hxv)) hez
  · exact hzero isX he hdz

/-! ### Layer 5: 1-Slack Narrow Barriers (`SeedObsAtom`, `PinAtom`, `Seed2Partner`, `BaseAtom`) -/

public lemma linTerm_bin_seed2XorObs_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b a₁ a₂ p : Fin 64} (hb5 : 5 ≤ b.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁b : a₁ ≠ b) (ha₂b : a₂ ≠ b) (isXor : Bool) {f : u64 → Bool}
    (hf : (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)))
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w)
      (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) : False := by
  have hzero3 : ∀ (a₁ a₂ : Fin 64), 5 ≤ a₁.val → 5 ≤ a₂.val → a₁ ≠ b → a₂ ≠ b →
      ∀ (q : Fin 64), (∀ w, w.getLsbD b.val =
        ((obs w).getLsbD q.val ^^ (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val))) →
      False := fun a₁ a₂ h1 h2 h1b h2b q h0 =>
    (Obs1.xor2 q p (f := fun w => (obs w).getLsbD q.val ^^ (obs w).getLsbD p.val)
      fun _ => rfl).zeroPinned_ne_highBit hobs hb5 (S := {a₁, a₂}) Finset.card_le_two
      (highPair_notMem h1b h2b) (highPair_ge h1 h2) fun w hw => by
      rw [h0 w, hw a₁ (Finset.mem_insert_self a₁ _),
        hw a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)),
        Bool.false_xor, Bool.false_xor]
  cases isXor
  · obtain ⟨w, hw, hp0⟩ := hobs.highBits_one_obs_false {b, a₁, a₂} p
      (Finset.card_le_three.trans (by norm_num))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    have h := heq w
    rw [boolBin_false, hw b (by simp), hw a₁ (by simp), hw a₂ (by simp), hp0,
      Bool.xor_self, Bool.false_xor, Bool.and_false] at h
    exact Bool.noConfusion h
  · rcases hf with ⟨q, hq⟩ | ⟨S, hSc, hbS, hSh, hZ⟩ | ⟨a₃, ha₃b, ha₃⟩ | hs
    · exact hzero3 a₁ a₂ ha₁5 ha₂5 ha₁b ha₂b q fun w => by simpa [boolBin_true, hq w] using heq w
    · exact zeroPinned_obsBit_ne_highBit hobs hb5
        ((Finset.card_insert_le a₁ (insert a₂ S)).trans
          (Nat.add_le_add_right (Finset.card_insert_le a₂ S) 1 |>.trans (by omega)))
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha₁5
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha₂5
          · exact hSh x hx) p fun w hw => by
        rw [heq w, boolBin_true, hZ w (fun x hx => hw x (by simp [hx])),
          hw a₁ (by simp), hw a₂ (by simp), Bool.false_xor, Bool.false_xor, Bool.false_xor]
    · have hw := heq (BitVec.twoPow 64 b.val)
      rw [boolBin_true, ha₃, twoPow_getLsbD_self, twoPow_getLsbD b a₃, twoPow_getLsbD b a₁,
        twoPow_getLsbD b a₂, decide_eq_false ha₃b, decide_eq_false ha₁b, decide_eq_false ha₂b] at hw
      simp at hw
    · exact not_const_highBit b false fun w => by rw [heq w, boolBin_true, hs w, Bool.xor_self]

public inductive SeedObsAtom (obs : u64 → u64) (Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → SeedObsAtom obs Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ Q → (∀ w, f w = w.getLsbD m.val) → SeedObsAtom obs Q f

@[expose] public def PinAtom (obs : u64 → u64) (P Q i : Fin 64) (f : u64 → Bool) : Prop :=
  SeedObsAtom obs Q f ∨ ∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)

public lemma SeedObsAtom.linTerm {obs : u64 → u64} {Q : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : LinTerm obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm => exact .seed hm5 hmQ hm

public lemma PinAtom.linTerm {obs : u64 → u64} {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hPQ : P ≠ Q)
    {f : u64 → Bool} (hf : PinAtom obs P Q i f) : LinTerm obs Q f :=
  hf.elim SeedObsAtom.linTerm fun hp => .seed1XorObs P i hP5 hPQ hp

public lemma SeedObsAtom.bin_linTerm {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) (isX : Bool) :
    LinTerm obs Q (fun w => boolBin isX (f w) (g w)) := by
  cases isX
  · cases hf with
    | seed m hm5 hmQ hm =>
      exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
        rw [boolBin_false, hm w, hw m (Finset.mem_singleton_self m), Bool.false_and]
    | obsBit s hs =>
      cases hg with
      | seed m hm5 hmQ hm =>
        exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
          rw [boolBin_false, hm w, hw m (Finset.mem_singleton_self m), Bool.and_false]
      | obsBit t ht => exact .obsAnd s t fun w => by rw [boolBin_false, hs w, ht w]
  · cases hf with
    | obsBit s hs =>
      cases hg with
      | obsBit t ht => exact .obsXor s t fun w => by rw [boolBin_true, hs w, ht w]
      | seed m hm5 hmQ hm =>
        exact .seed1XorObs m s hm5 hmQ fun w => by rw [boolBin_true, hs w, hm w, Bool.xor_comm]
    | seed m hm5 hmQ hm =>
      cases hg with
      | obsBit t ht => exact .seed1XorObs m t hm5 hmQ fun w => by rw [boolBin_true, hm w, ht w]
      | seed m' hm'5 hm'Q hm' =>
        exact LinTerm.seedZero₂ hm5 hm'5 hmQ hm'Q fun w h1 h2 => by
          rw [boolBin_true, hm w, hm' w, h1, h2, Bool.xor_false]

public lemma SeedObsAtom.and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Fin 64}
    (hT5 : 5 ≤ T.val) {x : u64 → Bool} (hx : SeedObsAtom obs T x) (y : u64 → Bool) :
    ¬ ∀ w, w.getLsbD T.val = (x w && y w) := by
  intro h
  cases hx with
  | obsBit s hs => exact hobs.obs_and_ne_highBit s T hT5 y fun w => by rw [h w, hs w]
  | seed m _ hmT hm => exact highBit_ne_bit_and hmT y fun w => by rw [h w, hm w]

lemma pinAtom_xor3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = (a w ^^ b w ^^ g w)) : False := by
  have hkill : ∀ {x y z : u64 → Bool}, PinAtom obs P Q i x → SeedObsAtom obs Q y →
      SeedObsAtom obs Q z → (∀ w, w.getLsbD Q.val = boolBin true (x w) (y w ^^ z w)) → False :=
    fun hx hy hz => linTerm_bin_ne_highBit hobs hQ5 true (hx.linTerm hP5 hPQ) (hy.bin_linTerm hz true)
  rcases hb with hb | hb <;> rcases hg with hg | hg
  · exact hkill ha hb hg fun w => by rw [heq w, boolBin_true, Bool.xor_assoc]
  · rcases ha with ha | ha
    · exact hkill (Or.inr hg) ha hb fun w => by
        rw [heq w, boolBin_true]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ (x ^^ y))) _ _ _
    · exact linTerm_ne_highBit hobs hQ5 hb.linTerm fun w => by
        rw [heq w, ha w, hg w]; exact (by decide : ∀ x y : Bool, (x ^^ y ^^ x) = y) _ _
  · rcases ha with ha | ha
    · exact hkill (Or.inr hb) ha hg fun w => by
        rw [heq w, boolBin_true]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ (x ^^ z))) _ _ _
    · exact linTerm_ne_highBit hobs hQ5 hg.linTerm fun w => by
        rw [heq w, ha w, hb w, Bool.xor_self, Bool.false_xor]
  · exact linTerm_ne_highBit hobs hQ5 (ha.linTerm hP5 hPQ) fun w => by
      rw [heq w, hb w, hg w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma pinAtom_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (boolBin isX₁ (a w) (b w)) (g w)) : False := by
  obtain ⟨w₁, hall₁, hi₁⟩ := hobs.highBits_one_obs_true {P, Q} i
    (Finset.card_le_two.trans (by norm_num)) (by simp [hP5, hQ5])
  have hQ₁ : w₁.getLsbD Q.val = true := hall₁ Q (by simp)
  have hpin₁ : ∀ {f : u64 → Bool}, (∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      f w₁ = false := fun hf => by rw [hf w₁, hall₁ P (by simp), hi₁, Bool.xor_self]
  cases isX₂
  · rcases hg with (⟨s, hs⟩ | ⟨m, _, hmQ, hm⟩) | hg
    · exact hobs.obs_and_ne_highBit s Q hQ5 (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hs w, Bool.and_comm]
    · exact highBit_ne_bit_and hmQ (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hm w, Bool.and_comm]
    · have hw := heq w₁
      rw [boolBin_false, hpin₁ hg, Bool.and_false, hQ₁] at hw
      exact Bool.noConfusion hw
  cases isX₁
  swap
  · exact pinAtom_xor3_ne_highBit hobs hP5 hQ5 hPQ ha hb hg fun w => by
      rw [heq w, boolBin_true, boolBin_true]
  have heq' : ∀ w, w.getLsbD Q.val = ((a w && b w) ^^ g w) := fun w => by
    rw [heq w, boolBin_true, boolBin_false]
  have hseed : ∀ x : Fin 64, 5 ≤ x.val → x ≠ Q →
      (∀ w : u64, w.getLsbD x.val = false → (a w && b w) = false) → False := fun x hx5 hxQ hZ =>
    linTerm_bin_ne_highBit hobs hQ5 true
      (.seedZero {x} (by simp) (by simpa using hxQ.symm) (by simpa using hx5) fun w hw =>
        hZ w (hw x (Finset.mem_singleton_self x))) (hg.linTerm hP5 hPQ) heq'
  have hobsPin : ∀ (s : Fin 64) {y z : u64 → Bool}, (∀ w, y w = (obs w).getLsbD s.val) →
      (∀ w, z w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      (∀ w, w.getLsbD Q.val = ((y w && z w) ^^ g w)) → False := by
    intro s y z hy hz hyz
    rcases hg with (⟨r, hr⟩ | ⟨m, hm5, hmQ, hm⟩) | hg
    · exact obs_xor_and_ne_highBit_even hobs false r s Q hQ5 z fun w => by
        rw [hyz w, hr w, hy w, Bool.xor_false, Bool.xor_comm]
    · exact obs_and_ne_xor_highBits_even hobs s Q m hmQ.symm hQ5 hm5 z fun w => by
        rw [hyz w, hm w, hy w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hw := hyz w₁
      rw [hpin₁ hz, Bool.and_false, hpin₁ hg, hQ₁] at hw
      exact Bool.noConfusion hw
  rcases ha with (⟨s, hs⟩ | ⟨x, hx5, hxQ, hx⟩) | ha
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact linTerm_bin_ne_highBit hobs hQ5 true
        (LinTerm.obsAnd (f := fun w => a w && b w) s t fun w => by rw [hs w, ht w])
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact hobsPin s hs hb heq'
  · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.false_and]
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact hobsPin t ht ha fun w => by rw [heq' w, Bool.and_comm]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact linTerm_bin_ne_highBit hobs hQ5 true (PinAtom.linTerm hP5 hPQ (Or.inr ha))
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true, ha w, hb w, Bool.and_self]

public lemma pinAtom_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b f g : u64 → Bool} (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b)
    (hf : PinAtom obs P Q i f ∨ ∀ w, f w = boolBin isX₁ (a w) (b w))
    (hg : PinAtom obs P Q i g ∨ ∀ w, g w = boolBin isX₁ (a w) (b w))
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hf.linTerm hP5 hPQ) (hg.linTerm hP5 hPQ) heq
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hf fun w => by
      rw [heq w, hg w]; exact boolBin_comm _ _ _
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hg fun w => by
      rw [heq w, hf w]
  · cases isX₂
    · exact linTerm_bin_ne_highBit hobs hQ5 isX₁ (ha.linTerm hP5 hPQ) (hb.linTerm hP5 hPQ)
        fun w => by rw [heq w, hf w, hg w, boolBin_false, Bool.and_self]
    · exact not_const_highBit Q false fun w => by
        rw [heq w, hf w, hg w, boolBin_true, Bool.xor_self]

public inductive Seed2Partner (obs : u64 → u64) (Q a₁ a₂ p : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (q : Fin 64) : (∀ w, f w = (obs w).getLsbD q.val) → Seed2Partner obs Q a₁ a₂ p f
  | seedZero (S : Finset (Fin 64)) : S.card ≤ 2 → Q ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → Seed2Partner obs Q a₁ a₂ p f
  | seed1XorObs (a₃ : Fin 64) : 5 ≤ a₃.val → a₃ ≠ Q →
      (∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) → Seed2Partner obs Q a₁ a₂ p f
  | self : (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) →
      Seed2Partner obs Q a₁ a₂ p f

public lemma SeedObsAtom.seed2Partner {obs : u64 → u64} {Q a₁ a₂ p : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : Seed2Partner obs Q a₁ a₂ p f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

public lemma Seed2Partner.seedZero₂ {obs : u64 → u64} {Q a₁ a₂ p x y : Fin 64} (hx5 : 5 ≤ x.val)
    (hy5 : 5 ≤ y.val) (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    Seed2Partner obs Q a₁ a₂ p f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

public lemma seed2Partner_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {Q a₁ a₂ p : Fin 64} (hQ5 : 5 ≤ Q.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁Q : a₁ ≠ Q) (ha₂Q : a₂ ≠ Q) (isX : Bool) {f g : u64 → Bool}
    (hf : Seed2Partner obs Q a₁ a₂ p f) (hg : Seed2Partner obs Q a₁ a₂ p g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX (f w) (g w)) : False := by
  have hshape : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ Q ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ Q ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inl ⟨q, hq⟩
    | seedZero S hS hQS hS5 hZ => exact Or.inr (Or.inl ⟨S, hS, hQS, hS5, hZ⟩)
    | seed1XorObs a₃ _ ha₃Q ha₃ => exact Or.inr (Or.inr (Or.inl ⟨a₃, ha₃Q, ha₃⟩))
    | self hs => exact Or.inr (Or.inr (Or.inr hs))
  have hlin : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) ∨
        LinTerm obs Q f := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inr (.obsBit q hq)
    | seedZero S hS hQS hS5 hZ => exact Or.inr (.seedZero S hS hQS hS5 hZ)
    | seed1XorObs a₃ ha₃5 ha₃Q ha₃ => exact Or.inr (.seed1XorObs a₃ p ha₃5 ha₃Q ha₃)
    | self hs => exact Or.inl hs
  rcases hlin hg with hg' | hg'
  · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hf)
      fun w => by rw [heq w, hg' w]
  · rcases hlin hf with hf' | hf'
    · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hg)
        fun w => by rw [heq w, hf' w]; exact boolBin_comm _ _ _
    · exact linTerm_bin_ne_highBit hobs hQ5 isX hf' hg' heq

lemma obsGatePin_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (z w)) : False := by
  have hcancel : ∀ x y : Bool, y = ((x ^^ y) ^^ x) := by decide
  cases isX₂
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩)
    · exact (Obs1.of_boolBin isX p q).ne_xor_highSeedBits hobs hQ5 hP5 hPQ.symm fun w => by
        have hQz := heq w; rw [boolBin_false, hf w, Bool.and_self, hz w] at hQz
        rw [hQz]; exact hcancel _ _
    · cases isX
      · exact hobs.obs_and_ne_highBit p Q hQ5 (fun w => (obs w).getLsbD q.val && z w) fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_false, Bool.and_assoc]
      · exact obs_xor_obs_and_ne_highBit hobs p q Q hQ5 z fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_true]
    · exact hobs.obs_and_ne_highBit r Q hQ5 z fun w => by rw [heq w, boolBin_false, hr w]
    · exact highBit_ne_bit_and hmQ z fun w => by rw [heq w, boolBin_false, hm w]
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, hm5, _, hm⟩)
    · exact not_const_highBit Q false fun w => by rw [heq w, boolBin_true, hf w, Bool.xor_self]
    · exact highBit_ne_boolBin_bits hPQ hPQ false fun w => by
        rw [heq w, boolBin_true, hf w, hz w, boolBin_false, Bool.and_self]
        exact (by decide : ∀ x y : Bool, (y ^^ (x ^^ y)) = x) _ _
    · exact (Obs1.of_boolBin isX p q).xor_bit_ne_xor_highSeedBits hobs hQ5 hP5 hPQ.symm r fun w => by
        rw [heq w, boolBin_true, hr w, hz w]
        exact (by decide : ∀ x y z : Bool, (x ^^ z) = ((x ^^ (y ^^ z)) ^^ y)) _ _ _
    · obtain ⟨w, hall, hp0, hq0⟩ := hobs.highBits_one_obs_zero_zero {Q, m, P} p q
        (Finset.card_le_three.trans (by norm_num)) (by simp [hQ5, hm5, hP5])
      have hw := heq w
      rw [boolBin_true, hm w, hz w, hall Q (by simp), hall m (by simp), hall P (by simp), hp0,
        hq0] at hw
      revert hw; cases isX <;> decide

public lemma obsGatePin_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f g z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (hg : (∀ w, g w = z w) ∨
      (∀ w, g w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hlin : ∀ {x : u64 → Bool},
      ((∀ w, x w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x) → LinTerm obs Q x := fun hx =>
    hx.elim (pred_of_pointwise (.obs1 (Obs1.of_boolBin isX p q))) SeedObsAtom.linTerm
  rcases hg with hg | hg
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz hf fun w => by rw [heq w, hg w]
  rcases hf with hf | hf
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz (Or.inr hg) fun w => by
      rw [heq w, hf w, boolBin_comm]
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hlin hf) (hlin hg) heq

public inductive BaseAtom (obs : u64 → u64) (P Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → BaseAtom obs P Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ P → m ≠ Q → (∀ w, f w = w.getLsbD m.val) →
      BaseAtom obs P Q f

public lemma BaseAtom.atomP {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs P f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmP _ hm => exact .seed m hm5 hmP hm

public lemma BaseAtom.atomQ {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 _ hmQ hm => exact .seed m hm5 hmQ hm

public lemma BaseAtom.pinned {obs : u64 → u64} {P Q b : Fin 64} (hb : b = P ∨ b = Q)
    {f : u64 → Bool} (hf : BaseAtom obs P Q f) (T : Finset (Fin 64)) : PinnedAtom obs T b f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmP hmQ hm =>
    exact .seed hm5 (by rcases hb with rfl | rfl <;> assumption) false 0 fun w => by
      rw [hm w, Bool.false_and, Bool.xor_false]

public lemma outputFirst_pin {obs : u64 → u64} (hobs : EvenParityObsProps obs) {P p q : Fin 64}
    (hP5 : 5 ≤ P.val) (isXL isX₀ : Bool) (D : (u64 → Bool) → Prop) {δ : u64 → Bool}
    (hδ : D δ ∨ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ ∀ w, δ w = w.getLsbD m.val)
    (hPeq : ∀ w, w.getLsbD P.val =
      boolBin isX₀ (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) (δ w)) :
    isX₀ = true ∧ D δ := by
  cases isX₀
  · exfalso
    have h1 := (Obs1.of_boolBin isXL p q).and_eq_highBit_imp_true hobs hP5 (v := δ)
      fun w => by simpa [boolBin_false] using hPeq w
    cases isXL
    · exact hobs.obs_and_ne_highBit p P hP5 (fun w => (obs w).getLsbD q.val && δ w) fun w => by
        rw [hPeq w, boolBin_false, boolBin_false, Bool.and_assoc]
    · exact obs_xor_obs_and_ne_highBit hobs p q P hP5 δ fun w => by
        rw [hPeq w, boolBin_false, boolBin_true]
  rcases hδ with hδ | ⟨m, hm5, hmP, hm⟩
  · exact ⟨rfl, hδ⟩
  exfalso
  exact (Obs1.of_boolBin isXL p q).ne_xor_highSeedBits hobs hP5 hm5 hmP.symm fun w => by
    rw [hPeq w, boolBin_true, hm w]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _

public lemma outputFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isXL isX₂ : Bool)
    {α X f g : u64 → Bool}
    (hPeq : ∀ w, w.getLsbD P.val =
      (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) ^^ α w))
    (hX : (∀ w, X w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (p = q ∧ isXL = false ∧ (LinTerm obs Q X ∨ ∃ (isXN : Bool) (a b : u64 → Bool),
        (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨ ∀ w, a w = w.getLsbD P.val) ∧
        (BaseAtom obs P Q b ∨ (∀ w, b w = α w) ∨ ∀ w, b w = w.getLsbD P.val) ∧
        ∀ w, X w = boolBin isXN (a w) (b w))))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = w.getLsbD P.val) ∨
      ∀ w, f w = X w)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = w.getLsbD P.val) ∨
      ∀ w, g w = X w)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, BaseAtom obs P Q x → C x) → C α →
      C (fun w => w.getLsbD P.val) → C X → C f ∧ C g := by
    intro C hB hα hP' hX'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = w.getLsbD P.val) ∨ ∀ w, x w = X w) → C x := fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact hB _ hx
      · exact pred_of_pointwise hα hx
      · exact pred_of_pointwise hP' hx
      · exact pred_of_pointwise hX' hx
    exact ⟨key hf, key hg⟩
  have hαe : ∀ w, α w = (w.getLsbD P.val ^^
      boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := fun w => by
    rw [hPeq w]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  rcases hX with hX | ⟨rfl, rfl, hX⟩
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => (∀ w, x w = α w) ∨
        (∀ w, x w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x)
      (fun _ hx => Or.inr (Or.inr hx.atomQ)) (Or.inl fun _ => rfl) (Or.inr (Or.inr hPatom))
      (Or.inr (Or.inl hX))
    exact obsGatePin_gate_ne_highBit hobs hP5 hQ5 hPQ isXL isX₂ hαe hCf hCg hQeq
  have hαpin : PinAtom obs P Q p α := Or.inr fun w => by
    rw [hαe w, boolBin_false, Bool.and_self]
  have hatom : ∀ {a : u64 → Bool}, (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨
      ∀ w, a w = w.getLsbD P.val) → PinAtom obs P Q p a := fun ha => by
    rcases ha with ha | ha | ha
    · exact Or.inl ha.atomQ
    · exact pred_of_pointwise hαpin ha
    · exact Or.inl (pred_of_pointwise hPatom ha)
  rcases hX with hX | ⟨isXN, a, b, ha, hb, hXe⟩
  · obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun _ hx => hx.atomQ.linTerm)
      (hαpin.linTerm hP5 hPQ) hPatom.linTerm hX
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q p x ∨ ∀ w, x w = boolBin isXN (a w) (b w))
      (fun _ hx => Or.inl (Or.inl hx.atomQ)) (Or.inl hαpin) (Or.inl (Or.inl hPatom)) (Or.inr hXe)
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXN isX₂ (hatom ha) (hatom hb) hCf hCg hQeq

public lemma mixFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₀ isX₁ isX₂ : Bool)
    {α δ N u v f g : u64 → Bool}
    (hδ : (∀ w, δ w = α w) ∨
      ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧ m₀ ≠ P ∧ m₀ ≠ Q ∧ ∀ w, δ w = w.getLsbD m₀.val)
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (δ w))
    (hu : BaseAtom obs P Q u ∨ (∀ w, u w = α w) ∨ ∀ w, u w = N w)
    (hv : BaseAtom obs P Q v ∨ (∀ w, v w = α w) ∨ ∀ w, v w = N w)
    (hPeq : ∀ w, w.getLsbD P.val = boolBin isX₁ (u w) (v w))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = N w) ∨
      ∀ w, f w = w.getLsbD P.val)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = N w) ∨
      ∀ w, g w = w.getLsbD P.val)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hobsA : ∀ {T : Fin 64} (s : Fin 64), SeedObsAtom obs T (fun w => (obs w).getLsbD s.val) :=
    fun s => .obsBit s fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, SeedObsAtom obs Q x → C x) → C α → C N →
      C f ∧ C g := by
    intro C hA hα' hN'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = N w) ∨ ∀ w, x w = w.getLsbD P.val) → C x := fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact hA _ hx.atomQ
      · exact pred_of_pointwise hα' hx
      · exact pred_of_pointwise hN' hx
      · exact hA _ (pred_of_pointwise hPatom hx)
    exact ⟨key hf, key hg⟩
  have finLin : LinTerm obs Q α → LinTerm obs Q N → False := fun hα' hN' => by
    obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun _ hx => hx.linTerm) hα' hN'
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  have finPin : ∀ (s : Fin 64) (isXg : Bool) {a b : u64 → Bool}, PinAtom obs P Q s a →
      PinAtom obs P Q s b → (PinAtom obs P Q s α ∨ ∀ w, α w = boolBin isXg (a w) (b w)) →
      (PinAtom obs P Q s N ∨ ∀ w, N w = boolBin isXg (a w) (b w)) → False := by
    intro s isXg a b ha hb hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q s x ∨ ∀ w, x w = boolBin isXg (a w) (b w))
      (fun _ hx => Or.inl (Or.inl hx)) hα' hN'
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXg isX₂ ha hb hCf hCg hQeq
  have finSeed2 : ∀ (m p : Fin 64), 5 ≤ m.val → m ≠ Q → Seed2Partner obs Q P m p α →
      Seed2Partner obs Q P m p N → False := by
    intro m p hm5 hmQ hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (Seed2Partner obs Q P m p) (fun _ hx => hx.seed2Partner) hα' hN'
    exact seed2Partner_gate_ne_highBit hobs hQ5 hP5 hm5 hPQ hmQ isX₂ hCf hCg hQeq
  have hNlin : SeedObsAtom obs Q δ → LinTerm obs Q N := fun hδA =>
    pred_of_pointwise ((hobsA i).bin_linTerm hδA isX₀) hN
  have hxor_cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  have hαα : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (α w)) → False := fun h => by
    cases isX₁
    · have hαA : SeedObsAtom obs Q α :=
        pred_of_pointwise hPatom fun w => by rw [h w, boolBin_false, Bool.and_self]
      refine finLin hαA.linTerm (hNlin ?_)
      rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
      · exact pred_of_pointwise hαA hδ
      · exact .seed m₀ hm5 hmQ hm
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
  have hNN : (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (N w)) → False := fun h => by
    cases isX₁
    swap
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
    have hPN : ∀ w, w.getLsbD P.val = boolBin isX₀ ((obs w).getLsbD i.val) (δ w) := fun w => by
      rw [h w, boolBin_false, Bool.and_self, hN w]
    cases isX₀
    · exact hobs.obs_and_ne_highBit i P hP5 δ fun w => by rw [hPN w, boolBin_false]
    rcases hδ with hδ | ⟨m₀, _, hmP, _, hm⟩
    · have hα : PinAtom obs P Q i α := Or.inr fun w => by
        rw [hPN w, boolBin_true, hδ w]
        exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
      exact finLin (hα.linTerm hP5 hPQ)
        (pred_of_pointwise hPatom.linTerm fun w => by rw [hN w, ← hPN w])
    · exact obs_ne_xor_seedBits_even hobs i P m₀ hmP.symm fun w => by
        rw [hPN w, boolBin_true, hm w]; exact hxor_cancel _ _
  have hαB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 α fun w => by rw [h w, boolBin_false, Bool.and_comm]
    have hα : ∀ w, α w = (w.getLsbD P.val ^^ b w) := fun w => by
      rw [h w, boolBin_true]; exact hxor_cancel _ _
    cases hb with
    | obsBit s hs =>
      have hαs : PinAtom obs P Q s α := Or.inr fun w => by rw [hα w, hs w]
      have hδs : PinAtom obs P Q s δ := by
        rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
        · exact pred_of_pointwise hαs hδ
        · exact Or.inl (.seed m₀ hm5 hmQ hm)
      exact finPin s isX₀ (Or.inl (hobsA i)) hδs (Or.inl hαs) (Or.inr hN)
    | seed m hm5 _ hmQ hm =>
      have hα0 : ∀ w : u64, w.getLsbD P.val = false → w.getLsbD m.val = false → α w = false :=
        fun w h1 h2 => by rw [hα w, hm w, h1, h2]; rfl
      rcases hδ with hδ | ⟨m₀, hm₀5, _, hm₀Q, hm₀⟩
      · cases isX₀
        · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by
              rw [hN w, boolBin_false, hδ w, hα0 w h1 h2, Bool.and_false])
        · exact finSeed2 m i hm5 hmQ (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (.self fun w => by
              rw [hN w, boolBin_true, hδ w, hα w, hm w]
              exact (by decide : ∀ x y z : Bool, (z ^^ (x ^^ y)) = (x ^^ y ^^ z)) _ _ _)
      · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0) (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
  have hNB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 N fun w => by rw [h w, boolBin_false, Bool.and_comm]
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, _, hm₀⟩
    swap
    · exact linTerm_bin_ne_highBit hobs hP5 true
        (pred_of_pointwise ((hobsA i).bin_linTerm (.seed m₀ hm₀5 hm₀P hm₀) isX₀) hN)
        hb.atomP.linTerm h
    cases isX₀
    · cases hb with
      | obsBit s hs =>
        exact obs_xor_and_ne_highBit_even hobs false s i P hP5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hs w]
          exact (by decide : ∀ x y : Bool, ((x ^^ false) ^^ y) = (y ^^ x)) _ _
      | seed m hm5 hmP _ hm =>
        exact obs_and_ne_xor_highBits_even hobs i P m hmP.symm hP5 hm5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hm w]; exact hxor_cancel _ _
    · cases hb with
      | obsBit s hs =>
        have hNs : PinAtom obs P Q s N := Or.inr fun w => by
          rw [h w, boolBin_true, hs w]; exact hxor_cancel _ _
        exact finPin s true (Or.inl (hobsA i)) hNs (Or.inr fun w => by
            rw [hN w, boolBin_true, boolBin_true, hδ w]
            exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _) (Or.inl hNs)
      | seed m hm5 _ hmQ hm =>
        have hNe : ∀ w, N w = (w.getLsbD P.val ^^ w.getLsbD m.val) := fun w => by
          rw [h w, boolBin_true, hm w]; exact hxor_cancel _ _
        refine finSeed2 m i hm5 hmQ (.self fun w => ?_)
          (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by rw [hNe w, h1, h2]; rfl)
        have hw := hN w
        rw [boolBin_true, hδ w, hNe w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  have hαN : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (N w)) → False := fun h => by
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, hm₀Q, hm₀⟩
    · obtain ⟨w₁, hP₁, hi₁⟩ := hobs.highBit_one_obs_true hP5 i
      obtain ⟨w₂, hP₂, hi₂⟩ := hobs.highBits_one_obs_false {P} i (by simp) (by simpa using hP5)
      have h1 := h w₁; have h2 := h w₂
      rw [hN w₁, hδ w₁, hP₁, hi₁] at h1
      rw [hN w₂, hδ w₂, hP₂ P (Finset.mem_singleton_self P), hi₂] at h2
      exact (by decide : ∀ x₀ x₁ a b : Bool, true = boolBin x₁ a (boolBin x₀ true a) →
        true = boolBin x₁ b (boolBin x₀ false b) → False) isX₀ isX₁ _ _ h1 h2
    cases isX₁ <;> cases isX₀
    · exact highBit_ne_bit_and hm₀P (fun w => α w && (obs w).getLsbD i.val) fun w => by
        rw [h w, hN w, hm₀ w, boolBin_false, boolBin_false]
        exact (by decide : ∀ a o d : Bool, (a && (o && d)) = (d && (a && o))) _ _ _
    · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {P, m₀} i (Finset.card_le_two.trans (by norm_num))
        (highPair_ge hP5 hm₀5)
      have h1 := h w
      rw [hN w, hm₀ w, boolBin_false, boolBin_true, hw P (Finset.mem_insert_self P _),
        hw m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)), hi, Bool.xor_self,
        Bool.and_false] at h1
      exact Bool.noConfusion h1
    · exact finLin (LinTerm.seedZero₂ hP5 hm₀5 hPQ hm₀Q fun w h1 h2 => by
          have hw := h w
          rw [boolBin_true, hN w, boolBin_false, hm₀ w, h1, h2, Bool.and_false,
            Bool.xor_false] at hw
          exact hw.symm)
        (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
    · exact finSeed2 m₀ i hm₀5 hm₀Q
        (.self fun w => by
          rw [h w, hN w, boolBin_true, boolBin_true, hm₀ w]
          exact (by decide : ∀ a o d : Bool, a = ((a ^^ (o ^^ d)) ^^ d ^^ o)) _ _ _)
        (.seed1XorObs m₀ hm₀5 hm₀Q fun w => by rw [hN w, boolBin_true, hm₀ w, Bool.xor_comm])
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact linTerm_ne_highBit hobs hP5 (hu.atomP.bin_linTerm hv.atomP isX₁) hPeq
  · exact hαB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hNB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hαB hv fun w => by rw [hPeq w, hu w]
  · exact hαα fun w => by rw [hPeq w, hu w, hv w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w]
  · exact hNB hv fun w => by rw [hPeq w, hu w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w, boolBin_comm]
  · exact hNN fun w => by rw [hPeq w, hu w, hv w]
