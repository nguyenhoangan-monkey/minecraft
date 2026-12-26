module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.Parity
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting guesses with a bounded number of binary gates

If each target bit needs guess information, at most one new observation bit
per gate can reach the target outputs. A common projected observation then
forces many distinct guesses. The last section reduces the overlap condition
to finite counts, which still have to be established for each observation.
-/

open Cslib.Circuits

namespace GateBound

variable {d g : ℕ}
public abbrev Positions := Finset (Fin 64)
abbrev Inputs (d : ℕ) := Finset (Fin (64 + d))

def Covered (Q : Positions) (S : Inputs d) : Prop :=
  ∀ i : Fin 64, Fin.castAdd d i ∈ S → i ∈ Q

def PureObs (S : Inputs d) : Prop :=
  ∀ j : Fin d, Fin.natAdd 64 j ∉ S

def Good (Q : Positions) (S : Inputs d) : Prop :=
  Covered Q S ∨ PureObs S ∧ ∃ i, Covered (insert i Q) S

lemma Good.mono {Q R : Positions} {S : Inputs d} (h : Good Q S) (sub : Q ⊆ R) :
    Good R S := by
  rcases h with h | ⟨hp, i, h⟩
  · exact .inl fun j hj => sub (h j hj)
  · exact .inr ⟨hp, i, fun j hj => Finset.insert_subset_insert i sub (h j hj)⟩

lemma join {Q : Positions} {A B S : Inputs d} (a : Good Q A) (b : Good Q B)
    (sub : ∀ i ∈ S, i ∈ A ∨ i ∈ B) :
    ∃ i, Good (insert i Q) S := by
  rcases a with a | ⟨pa, i, a⟩ <;> rcases b with b | ⟨pb, j, b⟩
  · exact ⟨0, .inl fun k hk => Finset.mem_insert_of_mem
      ((sub _ hk).elim (a k) (b k))⟩
  · exact ⟨j, .inl fun k hk => (sub _ hk).elim (fun h => Finset.mem_insert_of_mem (a k h)) (b k)⟩
  · exact ⟨i, .inl fun k hk => (sub _ hk).elim (a k) (fun h => Finset.mem_insert_of_mem (b k h))⟩
  · refine ⟨i, .inr ⟨fun k hk => (sub _ hk).elim (pa k) (pb k), j, fun k hk => ?_⟩⟩
    rcases sub _ hk with h | h
    · exact Finset.mem_insert_of_mem (a k h)
    · exact Finset.insert_subset_insert j (Finset.subset_insert _ _) (b k h)

/-- Each gate costs at most one new observation position, even with shared wires. -/
theorem cover {σ : Signature} (binary : ∀ op, σ.Arity op ≤ 2) (p : Program σ (64+d) g) :
    ∃ Q : Positions, Q.card ≤ g ∧ ∀ w, Good Q (p.wireSupport w) := by
  induction p with
  | empty =>
    refine ⟨∅, by simp, fun w => ?_⟩
    cases w with
    | gate j => exact j.elim0
    | input k =>
      rw [Program.wireSupport_input]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · refine .inr ⟨fun j hj => ?_, i, fun l hl => ?_⟩
        · have he := congrArg Fin.val (Finset.mem_singleton.mp hj)
          simp [Fin.natAdd] at he
          omega
        · have he := congrArg Fin.val (Finset.mem_singleton.mp hl)
          exact Finset.mem_insert.mpr (.inl (Fin.ext he))
      · refine .inl fun i hi => ?_
        have he := congrArg Fin.val (Finset.mem_singleton.mp hi)
        simp [Fin.natAdd] at he
        omega
  | @gate n p l ih =>
    obtain ⟨Q,hQ,h⟩ := ih
    let arg (i : ℕ) := if hi : i < σ.Arity l.op then p.wireSupport (l.wires ⟨i,hi⟩) else ∅
    have ha (i) : Good Q (arg i) := by
      unfold arg
      split
      · apply h
      · exact .inl (by simp [Covered])
    have hs : ∀ k ∈ l.inputSupport p.wireSupport, k ∈ arg 0 ∨ k ∈ arg 1 := by
      intro k hk
      obtain ⟨⟨i,hi⟩, hm⟩ := Line.mem_inputSupport.mp hk
      have := binary l.op
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact .inl (by simpa [arg, hi] using hm)
      · exact .inr (by simpa [arg, hi] using hm)
    obtain ⟨i,hi⟩ := join (ha 0) (ha 1) hs
    refine ⟨insert i Q, (Finset.card_insert_le i Q).trans (Nat.succ_le_succ hQ), fun w => ?_⟩
    induction w using Wire.lastCases with
    | last => rwa [Program.wireSupport_gate_last]
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc]
      exact (h w).mono (Finset.subset_insert _ _)

/-- Clearing any subset of the bits of a legal mixed-radix guess preserves legality. -/
lemma fits (rs : List ℕ) (u : Fin rs.prod) (t : Fin (digitWidth rs) → Bool)
    (h : ∀ i, t i = true → digitBits rs u i = true) : DigitsFit rs t := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rw [DigitsFit]
    constructor
    · have hu : u.val < r * rs.prod := u.isLt
      have pos : 0 < rs.prod := by
        by_contra! hz
        rw [show rs.prod = 0 by omega, Nat.mul_zero] at hu
        omega
      apply Nat.lt_of_le_of_lt _ ((Nat.div_lt_iff_lt_mul pos).mpr hu)
      apply Nat.le_of_testBit
      intro i hi
      rw [BitVec.testBit_toNat, BitVec.getLsbD_ofFnLE] at hi
      split at hi
      next hlt =>
        rw [← digitBits_cons_castAdd r rs u ⟨i,hlt⟩]
        exact h _ hi
      next => contradiction
    · apply ih (Fin.modNat (m := r) u)
      intro j hj
      rw [← digitBits_cons_natAdd]
      exact h _ hj

/-- Restore the direct guess positions to one to recover the original guess
bitstring, so two different originals yield disjoint sets of legal guesses. -/
theorem count {rs : List ℕ} {L : ℕ} {P : Positions}
    (j : ↥P → Fin (digitWidth rs)) (hj : Function.Injective j)
    (u : Fin L → Fin rs.prod) (hu : Function.Injective fun a => digitBits rs (u a))
    (ones : ∀ a k, digitBits rs (u a) (j k) = true) :
    L * 2 ^ P.card ≤ rs.prod := by
  classical
  let pat (v : Fin L × (↥P → Bool)) := Function.extend j v.2 (digitBits rs (u v.1))
  have legal (v) : ∃ g, digitBits rs g = pat v := by
    apply exists_digitBits_eq
    apply fits rs (u v.1)
    intro i hi
    by_cases he : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := he
      exact ones _ _
    · rwa [show pat v i = _ from Function.extend_apply' _ _ _ he] at hi
  let enc v := (legal v).choose
  have inj : Function.Injective enc := by
    intro a b he
    have ht := (legal a).choose_spec.symm.trans
      ((congrArg (digitBits rs) he).trans (legal b).choose_spec)
    apply Prod.ext
    · apply hu
      funext i
      by_cases h : ∃ k, j k = i
      · obtain ⟨k,rfl⟩ := h
        simp only [ones]
      · simpa only [pat, Function.extend_apply' _ _ _ h] using congrFun ht i
    · funext k
      simpa only [pat, hj.extend_apply] using congrFun ht (j k)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective enc inj

/-- For each choice of direct outputs and visible inputs, a single projected
observation occurs with L distinct target strings while all direct bits are set. -/
@[expose] public def Overlap (obs : u64 → u64) (K : Positions) (g L : ℕ) : Prop :=
  ∀ P ⊆ K, P.card = K.card - g → ∀ Q : Positions, Q.card ≤ g →
    ∃ w : Fin L → u64, (∀ a, ∀ i ∈ P, (w a).getLsbD i.val = true) ∧
      (∀ a b, ∀ i ∈ Q, (obs (w a)).getLsbD i.val = (obs (w b)).getLsbD i.val) ∧
      Function.Injective (fun a => fun k : ↥K => (w a).getLsbD k.val.val)

@[expose] public def Hidden (obs : u64 → u64) (K : Positions) : Prop :=
  ∀ i ∈ K, ∀ f : u64 → Bool, ∃ w : u64, f (obs w) ≠ w.getLsbD i.val

/-- A common projected observation forces distinct guesses. Clearing the
direct outputs then gives a disjoint cube of guesses for each one. -/
public theorem lowerBound {obs : u64 → u64} {K : Positions} {L : ℕ}
    (hidden : Hidden obs K) (overlap : Overlap obs K g L)
    {σ : Signature} (binary : ∀ op, σ.Arity op ≤ 2) (interp : Interpretation σ Bool)
    (rs : List ℕ) (c : Cslib.Circuits.Circuit σ (64 + digitWidth rs) 64)
    (size : c.size ≤ g) (guess : u64 → Fin rs.prod)
    (complete : ∀ w : u64, BitVec.ofFnLE
      (c.eval interp (inputWires rs (obs w) (guess w))) = w) :
    L * 2 ^ (K.card - g) ≤ rs.prod := by
  classical
  let S i := c.program.wireSupport (c.outputs i)
  have out (w : u64) (i : Fin 64) :
      c.program.trace interp (inputWires rs (obs w) (guess w)) (c.outputs i) =
        w.getLsbD i.val := by
    have h := congrArg (fun v : u64 => v.getLsbD i.val) (complete w)
    simp only [BitVec.getLsbD_ofFnLE, i.isLt, ↓reduceDIte] at h
    exact h
  have inj : Function.Injective c.outputs := by
    intro i j he
    let w := BitVec.twoPow 64 i.val
    have e := out w i
    rw [he, out] at e
    apply Fin.ext
    symm
    simpa [w, BitVec.getLsbD_twoPow, i.isLt] using e
  have mixed (i) (hi : i ∈ K) : ¬ PureObs (S i) := by
    intro hp
    obtain ⟨w,hw⟩ := hidden i hi fun o =>
      c.program.trace interp (inputWires rs o (guess 0)) (c.outputs i)
    apply hw
    rw [← out w i]
    apply Program.trace_congr
    intro k
    refine Fin.addCases (fun j _ => ?_) (fun j hj => (hp j hj).elim) k
    rw [inputWires_castAdd, inputWires_castAdd]
  obtain ⟨Q,hQ,good⟩ := cover binary c.program
  have cov (i) (hi : i ∈ K) : Covered Q (S i) :=
    (good (c.outputs i)).resolve_right fun h => mixed i hi h.1
  let R := Finset.univ.image fun r : Fin c.size => Function.invFun c.outputs (.gate r)
  have hr : R.card ≤ g :=
    Finset.card_image_le.trans (by rw [Finset.card_fin]; exact size)
  obtain ⟨P,sub,hP⟩ := Finset.exists_subset_card_eq
    ((Nat.sub_le_sub_left hr K.card).trans (Finset.le_card_sdiff R K))
  have pk : P ⊆ K := sub.trans Finset.sdiff_subset
  have direct (k : ↥P) : ∃ j : Fin (digitWidth rs), c.outputs k.val = .input (Fin.natAdd 64 j) := by
    obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp (sub k.property)
    cases he : c.outputs k.val with
    | gate r =>
      apply absurd _ hn
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [← he, Function.leftInverse_invFun inj _]⟩
    | input v =>
      revert he
      refine Fin.addCases (fun i he => ?_) (fun j _ => ⟨j,rfl⟩) v
      apply (mixed k.val hk).elim
      intro j hj
      simp only [S, he, Program.wireSupport_input, Finset.mem_singleton] at hj
      have := congrArg Fin.val hj
      simp [Fin.natAdd] at this
      omega
  let j k := (direct k).choose
  have hj (k) : c.outputs k.val = .input (Fin.natAdd 64 (j k)) := (direct k).choose_spec
  have ji : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply inj
    rw [hj a, hj b, h]
  obtain ⟨w,one,agree,diff⟩ := overlap P pk hP Q (hQ.trans size)
  rw [← hP]
  refine count j ji (fun a => guess (w a)) ?_ ?_
  · intro a b hab
    apply diff
    funext k
    dsimp only
    rw [← out, ← out]
    apply Program.trace_congr
    intro v
    refine Fin.addCases (fun i hi => ?_) (fun l _ => ?_) v
    · rw [inputWires_castAdd, inputWires_castAdd]
      exact agree a b i (cov _ k.property i hi)
    · rw [inputWires_natAdd, inputWires_natAdd]
      exact congrFun hab l
  · intro a k
    have h := out (w a) k.val
    rw [hj k, Program.trace_input, inputWires_natAdd, one a _ k.property] at h
    exact h

@[expose] public def high : Positions := Finset.univ.filter fun i : Fin 64 => 5 ≤ i.val

public theorem decoration {x z : u64} {L B : ℕ} (span : DecorationParity.LowOnly x z)
    (overlap : Overlap (decorationObs x z) high g L) (budget : B < L * 2 ^ (59 - g)) :
    ¬ DecorationSeedTheorem x z g B := by
  rintro ⟨N, hN, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hidden : Hidden (decorationObs x z) high := fun i hi =>
    DecorationParity.noBit span i (Finset.mem_filter.mp hi).2
  have binary : ∀ op, gf2Sig.Arity op ≤ 2 := by intro op; cases op <;> decide +revert
  have bound := lowerBound hidden overlap binary gf2Interp rs c hsize
    (fun w => (R.witness w).cast hrs.symm) (by
      intro w
      rw [heval]
      have he : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [he]
      exact R.complete w)
  rw [show high.card = 59 by decide +kernel, hrs] at bound
  exact (Nat.not_lt_of_le (bound.trans hN)) budget

variable {obs : u64 → u64} {K : Positions} {L : ℕ}

/-- The zeros on the target bits are exactly T. -/
@[expose] public def Seen (obs : u64 → u64) (K Q T : Positions) (q : ↥Q → Bool) : Prop :=
  ∃ w : u64, (∀ i ∈ K, w.getLsbD i.val = true ↔ i ∉ T) ∧
    ∀ i : ↥Q, (obs w).getLsbD i.val.val = q i

open scoped Classical in
theorem ofCommon (hg : g ≤ K.card)
    (h : ∀ Q : Positions, Q.card = g → ∀ H ⊆ K, H.card = g →
      ∃ q, L ≤ (H.powerset.filter fun T => Seen obs K Q T q).card) :
    Overlap obs K g L := by
  classical
  intro P sub hp R hr
  obtain ⟨Q,rq,hq⟩ := Finset.exists_superset_card_eq hr (hg.trans (Finset.card_le_univ K))
  obtain ⟨q, hc⟩ := h Q hq (K \ P) Finset.sdiff_subset (by
    rw [Finset.card_sdiff_of_subset sub, hp]; omega)
  obtain ⟨A,ha,na⟩ := Finset.exists_subset_card_eq hc
  let e : Fin L ≃ ↥A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans na)).symm
  have mem a := Finset.mem_filter.mp (ha (e a).property)
  have subset a := Finset.mem_powerset.mp (mem a).1
  let w a := (mem a).2.choose
  have bit a := (mem a).2.choose_spec.1
  have obsEq a := (mem a).2.choose_spec.2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a i hi
    exact (bit a i (sub hi)).mpr fun hm => (Finset.mem_sdiff.mp (subset a hm)).2 hi
  · intro a b i hi
    let j : ↥Q := ⟨i,rq hi⟩
    exact (obsEq a j).trans (obsEq b j).symm
  · intro a b he
    apply e.injective
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ K
    · have eq : (w a).getLsbD i.val = (w b).getLsbD i.val := congrFun he ⟨i,hi⟩
      apply not_iff_not.mp
      exact (bit a i hi).symm.trans ((iff_of_eq (congrArg (· = true) eq)).trans (bit b i hi))
    · exact iff_of_false (fun h => hi (Finset.mem_sdiff.mp (subset a h)).1)
        (fun h => hi (Finset.mem_sdiff.mp (subset b h)).1)

public theorem ofFull (hg : g ≤ K.card)
    (h : ∀ Q : Positions, Q.card = g → ∀ H ⊆ K, H.card = g →
      ∃ q, ∀ T ⊆ H, Seen obs K Q T q) : Overlap obs K g (2 ^ g) := by
  classical
  apply ofCommon hg
  intro Q hq H sub nh
  obtain ⟨q,all⟩ := h Q hq H sub nh
  refine ⟨q, ?_⟩
  rw [Finset.filter_true_of_mem (fun _ ht => all _ (Finset.mem_powerset.mp ht)),
      Finset.card_powerset, nh]

/- For a fixed projection, m i lower-bounds the number of patterns realized
with i target zeros. Count incidences over all subsets of the free positions. -/
open scoped Classical in
@[expose] public def Layers (obs : u64 → u64) (K : Positions) (g n : ℕ) : Prop :=
  ∀ Q : Positions, Q.card = g → ∃ m : ℕ → ℕ,
    2 ^ g * n < ∑ i ∈ Finset.range (g+1), g.choose i • m i ∧
    ∀ T ⊆ K, T.card ≤ g →
      m T.card ≤ (Finset.univ.filter (Seen obs K Q T)).card

public theorem ofLayers (hg : g ≤ K.card) (h : Layers obs K g L) :
    Overlap obs K g (L+1) := by
  classical
  apply ofCommon hg
  intro Q hq H sub nh
  obtain ⟨m,total,bound⟩ := h Q hq
  by_contra! bad
  apply (Nat.not_le_of_lt total)
  calc
    _ = ∑ T ∈ H.powerset, m T.card := by rw [Finset.sum_powerset_apply_card, nh]
    _ ≤ ∑ T ∈ H.powerset, (Finset.univ.filter (Seen obs K Q T)).card := by
      apply Finset.sum_le_sum
      intro T ht
      have hs := Finset.mem_powerset.mp ht
      exact bound T (hs.trans sub) ((Finset.card_le_card hs).trans_eq nh)
    _ = ∑ q : ↥Q → Bool, (H.powerset.filter fun T => Seen obs K Q T q).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : ↥Q → Bool, L := Finset.sum_le_sum fun q _ => Nat.le_of_lt_succ (bad q)
    _ = _ := by simp [hq]

public theorem three {x z : u64} (span : DecorationParity.LowOnly x z)
    (layers : Layers (decorationObs x z) high 3 4) :
    ¬ DecorationSeedTheorem x z 3 (2 ^ 58) :=
  decoration span (ofLayers (by decide +kernel) layers) (by decide)

public theorem four {x z : u64} (span : DecorationParity.LowOnly x z)
    (layers : Layers (decorationObs x z) high 4 8) :
    ¬ DecorationSeedTheorem x z 4 (9 * 2 ^ 55 - 1) :=
  decoration span (ofLayers (by decide +kernel) layers) (by decide)

public theorem sharp_1_1
    (full : ∀ Q : Positions, Q.card = 3 → ∀ H ⊆ high, H.card = 3 →
      ∃ q, ∀ T ⊆ H, Seen (decorationObs 1 1) high Q T q) :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 59 - 1) :=
  decoration DecorationParity.lowOnly_1_1 (ofFull (by decide +kernel) full) (by decide)

end GateBound
