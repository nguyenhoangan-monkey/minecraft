module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates.RadixForcing
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

/-!
# Structural Theory of 3-Gate GF(2) Inversion Circuits

This module collects the generator-independent machinery shared by both the odd-parity and
even-parity 3-gate impossibility proofs:
- Basic Boolean / `BitVec` flip-invariance barriers (`highBit_ne_*`, `pinSeed`).
- Wire support classification (`WireClass`: `const`, `obs`, `guess`, `mix`) and gate/output
  counting identities (`InvCircuit`, `BinGate`).
- Local guess-wire clearing (`S_guess_local_clear_forces_guess_zero`): clearing at most `2g`
  guess-only outputs forces any guess-only wire to `false` when the guess space has no slack.
- Normal forms for the earliest mixed gate (`earliestMixGate_inputs`, `gate0_mixed_shape`,
  `gate1_mixed_decomp`) and the circuit regime classifications (`OddCovered`, `OddOneSlack`,
  `EvenCovered`, `EvenOneSlack`, `TwoSlack`).
-/

/-! ### Boolean and `BitVec` Helpers -/

@[expose] public def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

public lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
public lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

public lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor
  · exact Bool.and_comm x y
  · exact Bool.xor_comm x y

public lemma pred_of_pointwise {p : (u64 → Bool) → Prop} {f g : u64 → Bool} (hf : p f)
    (h : ∀ w, g w = f w) : p g := by
  rwa [show g = f from funext h]

public lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.ext_iff, eq_comm]

public lemma twoPow_getLsbD_self {w : ℕ} (k : Fin w) :
    (BitVec.twoPow w k.val).getLsbD k.val = true := by
  rw [twoPow_getLsbD, decide_eq_true rfl]

public lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

public lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b)
    (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hab, decide_eq_false hmb] at h'
  cases isXor <;> exact Bool.noConfusion h'

public lemma highBit_ne_of_flip_invariant {w : ℕ} {b : Fin w} (f : BitVec w → Bool)
    (hf : f 0#w = f (BitVec.twoPow w b.val)) : ¬ ∀ x : BitVec w, x.getLsbD b.val = f x := by
  intro h
  have h0 := h 0#w
  have h1 := h (BitVec.twoPow w b.val)
  rw [BitVec.getLsbD_zero] at h0
  rw [twoPow_getLsbD_self] at h1
  exact Bool.noConfusion (h0.trans (hf.trans h1.symm))

public lemma not_const_highBit {w : ℕ} (k : Fin w) (b : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD k.val = b :=
  highBit_ne_of_flip_invariant (fun _ => b) rfl

public lemma highBit_ne_boolBin_bit_const {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (isXor c : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD m.val) c :=
  highBit_ne_of_flip_invariant _ (by
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_eq_false hmb])

public lemma const_ne_xor_bits {w : ℕ} {a m : Fin w} (ham : a ≠ m) (c : Bool) :
    ¬ ∀ x : BitVec w, c = (x.getLsbD a.val ^^ x.getLsbD m.val) := fun h =>
  highBit_ne_boolBin_bit_const ham.symm true c fun x => by
    rw [boolBin_true, h x]
    exact (by decide : ∀ p q : Bool, p = (q ^^ (p ^^ q))) _ _

@[expose] public def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

public lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

public lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

@[expose] public def pinSeed (S : Finset (Fin 64)) : u64 :=
  BitVec.ofFnLE fun i => decide (i ∈ S)

public lemma pinSeed_getLsbD (S : Finset (Fin 64)) (p : Fin 64) :
    (pinSeed S).getLsbD p.val = decide (p ∈ S) := by
  simp [pinSeed]

public lemma pinSeed_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∈ S) :
    (pinSeed S).getLsbD p.val = true := by
  rw [pinSeed_getLsbD, decide_eq_true h]

public lemma pinSeed_not_mem {S : Finset (Fin 64)} {p : Fin 64} (h : p ∉ S) :
    (pinSeed S).getLsbD p.val = false := by
  rw [pinSeed_getLsbD, decide_eq_false h]

public lemma forcedDigit_copy {S : Finset (Fin 64)} {c : Fin 64} (isX : Bool) {f d : u64 → Bool}
    (hd : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false)
    (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (d w)) :
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → w.getLsbD c.val = f w := by
  cases isX
  · have hw := heq (pinSeed (insert c S))
    rw [boolBin_false, hd _ fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), Bool.and_false,
      pinSeed_mem (Finset.mem_insert_self c S)] at hw
    exact Bool.noConfusion hw
  · intro w hw
    rw [heq w, boolBin_true, hd w hw, Bool.xor_false]

/-! ### Wire Support Classification and Inversion Circuits -/

@[ext]
public structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

public abbrev WireClass.const : WireClass := ⟨false, false⟩
public abbrev WireClass.obs : WireClass := ⟨true, false⟩
public abbrev WireClass.guess : WireClass := ⟨false, true⟩
public abbrev WireClass.mix : WireClass := ⟨true, true⟩

@[expose] public def WireClass.join (a b : WireClass) : WireClass :=
  ⟨a.hasObs || b.hasObs, a.hasGuess || b.hasGuess⟩

@[expose] public def WireClass.ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass :=
  ⟨decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val)⟩

public lemma WireClass.hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := decide_eq_true_iff

public lemma WireClass.hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := decide_eq_true_iff

public lemma WireClass.ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  ext <;> simp [join, ofSupport, Finset.mem_union, or_and_right, exists_or]

public lemma WireClass.ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    by_cases hlt : i.val < 64
    · have ho := (hasObs_ofSupport s).mpr ⟨i, hi, hlt⟩
      rw [h] at ho; exact Bool.noConfusion ho
    · have hg := (hasGuess_ofSupport s).mpr ⟨i, hi, by omega⟩
      rw [h] at hg; exact Bool.noConfusion hg
  · rintro rfl
    simp [ofSupport]

@[expose] public def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : WireClass :=
  WireClass.ofSupport (c.program.wireSupport v)

public lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport, i.isLt]

public lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport]

@[expose] public def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

@[expose] public def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (k : WireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => wireClass c (c.outputs i) = k)

public lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := by
  simp [gatesOf]

public lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := by
  simp [outputsOf]

/-- Guess-digit input indices that are wired straight through to some output bit. -/
@[expose] public def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ outputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))

public structure InvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

public lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

public abbrev InvCircuit.env (I : InvCircuit) (w : u64) :
    Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

public abbrev InvCircuit.tr (I : InvCircuit) (w : u64)
    (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

public abbrev InvCircuit.digit (I : InvCircuit) (w : u64)
    (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

public lemma InvCircuit.tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

public lemma InvCircuit.tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_obs_bit]

public lemma InvCircuit.tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_natAdd]

public lemma InvCircuit.tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact I.tr_output w k

public lemma InvCircuit.digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := by
  rw [← I.tr_guess w j, ← h]; exact I.tr_output w k

public lemma InvCircuit.output_of_digit_eq (I : InvCircuit) {j : Fin (digitWidth I.rs)}
    (hj : j ∈ guessInIndices I.c) {m : Fin 64} (hm : ∀ w, I.digit w j = w.getLsbD m.val) :
    I.c.outputs m = .input (Fin.natAdd 64 j) := by
  obtain ⟨k, -, hko⟩ := (Finset.mem_filter.mp hj).2
  have hkm : k = m := by
    by_contra hne
    exact highBit_ne_boolBin_bits hne hne false fun w => by
      rw [← I.digit_of_output hko w, hm w, boolBin_false, Bool.and_self]
  rwa [← hkm]

public lemma InvCircuit.exists_of_decoder {obs : u64 → u64}
    (hdec : DecorationSeedTheoremFor obs 3 (2 ^ 58)) :
    ∃ I : InvCircuit, I.obs = obs ∧ I.c.size ≤ 3 ∧ I.rs.prod ≤ 2 ^ 58 := by
  obtain ⟨N, hNle, R, hdec⟩ := hdec
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  refine ⟨{
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w }, rfl, hsize, hrs ▸ hNle⟩

public lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

public lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : (wireClass c v).hasObs = false)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  have hge : 64 ≤ i.val := by
    by_contra hlt
    have hobs : (wireClass c v).hasObs = true := by
      rw [wireClass, WireClass.hasObs_ofSupport]
      exact ⟨i, hi, by omega⟩
    rw [hnobs] at hobs
    exact Bool.noConfusion hobs
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
    Fin.ext (by simp [Fin.natAdd]; omega)
  rw [hi', inputWires_natAdd, inputWires_natAdd]

public lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (hc : wireClass c v = .const)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  have hemp : c.program.wireSupport v = ∅ :=
    (WireClass.ofSupport_eq_const_iff _).mp hc
  exact absurd (hemp ▸ hi) (Finset.notMem_empty i)

public lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; simp at hmem
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

public lemma card_wireClass_partition {α : Type*} [Fintype α] (f : α → WireClass) :
    (Finset.univ.filter (f · = .const)).card + (Finset.univ.filter (f · = .obs)).card +
      (Finset.univ.filter (f · = .guess)).card + (Finset.univ.filter (f · = .mix)).card =
      Fintype.card α := by
  have hsplit : ∀ b : Bool,
      (Finset.univ.filter (f · = ⟨b, false⟩)).card + (Finset.univ.filter (f · = ⟨b, true⟩)).card =
        (Finset.univ.filter (fun x => (f x).hasObs = b)).card := fun b => by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x => (f x).hasObs = b)) (fun x => (f x).hasGuess = true)
    simp only [Finset.filter_filter, Bool.not_eq_true] at h
    have hf : ∀ g : Bool, Finset.univ.filter (fun x => (f x).hasObs = b ∧ (f x).hasGuess = g) =
        Finset.univ.filter (f · = ⟨b, g⟩) := fun g => by ext x; simp [WireClass.ext_iff]
    rw [hf true, hf false] at h; omega
  have htop := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => (f x).hasObs = true)
  simp only [Finset.card_univ, Bool.not_eq_true] at htop
  have h0 := hsplit false; have h1 := hsplit true
  dsimp only [WireClass.const, WireClass.obs, WireClass.guess, WireClass.mix]
  omega

public lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := by
  simpa [gatesOf, Fintype.card_fin] using card_wireClass_partition (fun r => wireClass c (.gate r))

public lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := by
  have hsub : S.image c.outputs ⊆ G.image Wire.gate := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hout⟩ := hSG k hk
    exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h)] at hcard

public lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := by
  have hle := card_le_of_outputs_are_gates c hinj (outputsOf c .mix) (gatesOf c .mix \ R)
    fun k hk => let ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
      ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun hrR => hRout r hrR k hkr⟩, hkr⟩
  rw [Finset.card_sdiff_of_subset hR] at hle
  have := Finset.card_le_card hR; omega

public lemma le_of_hasGuess {D n : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hobs : outputsOf c .obs = lowBits n)
    (k : Fin 64) (hk : (wireClass c (c.outputs k)).hasGuess = true) : n ≤ k.val :=
  not_lt.mp fun hlt => by
    have := mem_outputsOf.mp (hobs ▸ mem_lowBits.mpr hlt)
    rw [this] at hk; cases hk

public lemma exists_output_of_mix_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hle : (gatesOf c .mix).card ≤ (outputsOf c .mix).card)
    {r : Fin c.size} (hr : r ∈ gatesOf c .mix) : ∃ x, c.outputs x = .gate r := by
  by_contra hno
  push Not at hno
  have h1 := S_mix_card_add_unused_le c hinj {r} (Finset.singleton_subset_iff.mpr hr)
    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno
  rw [Finset.card_singleton] at h1
  omega

public lemma card_guessInIndices_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (guessInIndices c).card =
      ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
  have himg : (guessInIndices c).image φ =
      ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q).image c.outputs := by
    ext x
    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, ⟨hk, fun q hq => by rw [hkj] at hq; cases hq⟩, hkj⟩
    · rintro ⟨k, ⟨hk, hkg⟩, rfl⟩
      have hmem := mem_outputsOf.mp hk
      rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [hi, wireClass_castAdd] at hmem; simp at hmem
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd hr (hkg r)
  rw [← Finset.card_image_of_injective _ hφ, himg, Finset.card_image_of_injective _ hinj]

public lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  rw [card_guessInIndices_eq c hinj, Finset.filter_true_of_mem]
  intro k hk q hq
  have := mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)
  rw [Finset.card_eq_zero.mp hG] at this
  exact Finset.notMem_empty q this

/-- When there is a unique guess gate `r_g` and `m_g` is its output, every other guess-only output
is a direct guess-digit wire, so `|guessInIndices c| = |outputsOf c .guess| - 1`. -/
public lemma card_guessInIndices_erase_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r_g : Fin c.size}
    (huniq : ∀ q ∈ gatesOf c .guess, q = r_g)
    {m_g : Fin 64} (hm_g : m_g ∈ outputsOf c .guess) (hmg : c.outputs m_g = .gate r_g) :
    (guessInIndices c).card = (outputsOf c .guess).card - 1 := by
  have hfilt : ((outputsOf c .guess).filter fun k => ∀ q, c.outputs k ≠ .gate q) =
      (outputsOf c .guess).erase m_g := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hkg⟩; exact ⟨fun h' => hkg r_g (h' ▸ hmg), hk⟩
    · rintro ⟨hkm, hk⟩
      refine ⟨hk, fun q hq => hkm (hinj ?_)⟩
      rw [hq, huniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)), hmg]
  rw [card_guessInIndices_eq c hinj, hfilt, Finset.card_erase_of_mem hm_g]

/-- When there is a unique guess gate `r_g` and no output wires to it, every guess-only output
is a direct guess-digit wire. -/
public lemma card_guessInIndices_of_no_gate_out {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r_g : Fin c.size}
    (huniq : ∀ q ∈ gatesOf c .guess, q = r_g)
    (hno : ∀ k ∈ outputsOf c .guess, c.outputs k ≠ .gate r_g) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  rw [card_guessInIndices_eq c hinj, Finset.filter_true_of_mem]
  intro k hk q hq
  exact hno k hk (huniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) ▸ hq)

public lemma eq_of_notMem_of_card_le {n : ℕ} {J : Finset (Fin n)} (hn : n ≤ J.card + 1)
    {x y : Fin n} (hx : x ∉ J) (hy : y ∉ J) : x = y :=
  Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy)

public lemma InvCircuit.guess_eval_surjective (I : InvCircuit) :
    Function.Surjective fun (g : Fin I.rs.prod) (k : outputsOf I.c .guess) =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val) := by
  intro f
  let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
    if h : k ∈ outputsOf I.c .guess then f ⟨k, h⟩ else false
  refine ⟨I.guess w, funext fun ⟨k, hk⟩ => ?_⟩
  have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by
    rw [mem_outputsOf.mp hk]
  have htr := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
  show I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = f ⟨k, hk⟩
  rw [← htr]
  have hout := I.tr_output w k
  dsimp only [InvCircuit.tr, InvCircuit.env] at hout
  rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]

public lemma InvCircuit.outputs_injective (I : InvCircuit) : Function.Injective I.c.outputs := by
  intro k₁ k₂ heq
  have h1 := I.tr_output (BitVec.twoPow 64 k₁.val) k₁
  have h2 := I.tr_output (BitVec.twoPow 64 k₁.val) k₂
  rw [heq, h2] at h1
  by_cases hk : k₂ = k₁
  · exact hk.symm
  · rw [twoPow_getLsbD k₁ k₂, twoPow_getLsbD k₁ k₁] at h1
    simp [hk] at h1

public lemma InvCircuit.outputsOf_const_empty (I : InvCircuit) : outputsOf I.c .const = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun k _ hconst => by
    have htr := trace_const_of_empty_support I.c (I.c.outputs k) hconst
      (I.env 0#64) (I.env (BitVec.allOnes 64))
    have e0 := I.tr_output 0#64 k
    have e1 := I.tr_output (BitVec.allOnes 64) k
    dsimp only [InvCircuit.tr] at e0 e1
    rw [htr, e1, BitVec.getLsbD_allOnes, decide_eq_true k.isLt, BitVec.getLsbD_zero] at e0
    exact Bool.noConfusion e0

public lemma InvCircuit.card_outputs_classes (I : InvCircuit) :
    (outputsOf I.c .obs).card + (outputsOf I.c .guess).card + (outputsOf I.c .mix).card = 64 := by
  have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
  have h0 : (outputsOf I.c .const).card = 0 := by rw [I.outputsOf_const_empty]; rfl
  simp only [Fintype.card_fin] at hpart
  unfold outputsOf at h0 ⊢; omega

public lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := by
  have hcard := Fintype.card_le_of_surjective _ I.guess_eval_surjective
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

public lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)

/-! ### Lifting Radix Forcing to Seed-Bit Pins -/

@[expose] public def CopiesSeeds (I : InvCircuit) (J : Finset (Fin (digitWidth I.rs)))
    (P : Fin 64 → Prop) : Prop :=
  ∀ u ∈ J, ∃ m : Fin 64, P m ∧ ∀ w, I.digit w u = w.getLsbD m.val

public lemma CopiesSeeds.allTrue {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) :
    ∀ j ∈ J, digitBits I.rs (I.guess (BitVec.allOnes 64)) j = true := fun j hj => by
  obtain ⟨m, -, hm⟩ := hJ j hj
  rw [← InvCircuit.digit, hm, BitVec.getLsbD_allOnes, decide_eq_true m.isLt]

public lemma CopiesSeeds.seedPins {I : InvCircuit} {K : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hK : CopiesSeeds I K P) {e : Fin (digitWidth I.rs)} (hF : Forces I.rs K e) :
    ∃ S : Finset (Fin 64), S.card ≤ K.card ∧ (∀ p ∈ S, P p) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  classical
  choose! f hfP hf using hK
  refine ⟨K.image f, Finset.card_image_le, fun p hp => ?_, fun w hw => hF (I.guess w) fun u hu => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hfP u hu
  · rw [← InvCircuit.digit, hf u hu w]
    exact hw _ (Finset.mem_image_of_mem f hu)

public lemma CopiesSeeds.mono {I : InvCircuit} {J K : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hKJ : K ⊆ J) : CopiesSeeds I K P :=
  fun u hu => hJ u (hKJ hu)

public lemma InvCircuit.copiesSeeds_guessIn (I : InvCircuit) :
    CopiesSeeds I (guessInIndices I.c) (· ∈ outputsOf I.c .guess) := fun u hu => by
  obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨m, hmS, I.digit_of_output hmo⟩

public lemma CopiesSeeds.pair_forcing {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hle : I.rs.prod ≤ 2 * 2 ^ J.card)
    {e₀ e₁ : Fin (digitWidth I.rs)} (h₀ : e₀ ∉ J) (h₁ : e₁ ∉ J) (hne : e₀ ≠ e₁) :
    ∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, P p) ∧ ∃ e, (e = e₀ ∨ e = e₁) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_pair_forcing I.rs _ _ hJ.allTrue {e₀, e₁}
    (Finset.card_pair hne) (by simp [h₀, h₁]) hle
  obtain ⟨S, hSc, hSP, hFS⟩ := (hJ.mono hK).seedPins hF
  exact ⟨S, hSc.trans hKc, hSP, e, by simpa using he, hFS⟩

public lemma CopiesSeeds.three_forcing {I : InvCircuit} {J : Finset (Fin (digitWidth I.rs))}
    {P : Fin 64 → Prop} (hJ : CopiesSeeds I J P) (hle : I.rs.prod ≤ 4 * 2 ^ J.card)
    {e₀ e₁ e₂ : Fin (digitWidth I.rs)} (h₀ : e₀ ∉ J) (h₁ : e₁ ∉ J) (h₂ : e₂ ∉ J)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ (∀ p ∈ S, P p) ∧ ∃ e, (e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨K, hK, hKc, e, he, hF⟩ := digitBits_three_forcing I.rs _ _ hJ.allTrue {e₀, e₁, e₂}
    (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12])
    (by simp [h₀, h₁, h₂]) hle
  obtain ⟨S, hSc, hSP, hFS⟩ := (hJ.mono hK).seedPins hF
  exact ⟨S, hSc.trans hKc, hSP, e, by simpa using he, hFS⟩

public lemma InvCircuit.pair_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (hne : e₀ ≠ e₁) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧ ∃ e, (e = e₀ ∨ e = e₁) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, hrest⟩ := I.copiesSeeds_guessIn.pair_forcing hle h₀ h₁ hne
  exact ⟨S, fun p hp => hSP p hp, hSc, hrest⟩

public lemma InvCircuit.three_forcing (I : InvCircuit)
    (hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card) {e₀ e₁ e₂ : Fin (digitWidth I.rs)}
    (h₀ : e₀ ∉ guessInIndices I.c) (h₁ : e₁ ∉ guessInIndices I.c) (h₂ : e₂ ∉ guessInIndices I.c)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 2 ∧ ∃ e, (e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, hrest⟩ := I.copiesSeeds_guessIn.three_forcing hle h₀ h₁ h₂ h01 h02 h12
  exact ⟨S, fun p hp => hSP p hp, hSc, hrest⟩

/-! ### Gate Decomposition and Local Clearing -/

lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  suffices ∀ {g : ℕ} (p : Program gf2Sig n g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r from
    this p r a j h
  intro g p
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')

public structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
  isXor : Bool
  lhs : Wire n g
  rhs : Wire n g
  lhs_lt : ∀ k : Fin g, lhs = .gate k → k < r
  rhs_lt : ∀ k : Fin g, rhs = .gate k → k < r
  supp_eq : p.wireSupport (.gate r) = p.wireSupport lhs ∪ p.wireSupport rhs
  trace_eq : ∀ x, p.trace gf2Interp x (.gate r) =
    boolBin isXor (p.trace gf2Interp x lhs) (p.trace gf2Interp x rhs)

@[expose] public def BinGate.swap {n g : ℕ} {p : Program gf2Sig n g} {r : Fin g}
    (G : BinGate p r) : BinGate p r where
  isXor := G.isXor
  lhs := G.rhs
  rhs := G.lhs
  lhs_lt := G.rhs_lt
  rhs_lt := G.lhs_lt
  supp_eq := by rw [G.supp_eq, Finset.union_comm]
  trace_eq x := by rw [G.trace_eq, boolBin_comm]

public lemma BinGate.wireClass_eq {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) :
    wireClass c (.gate r) = (wireClass c G.lhs).join (wireClass c G.rhs) := by
  rw [wireClass, wireClass, wireClass, G.supp_eq, WireClass.ofSupport_union]

public lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {u : Wire (64 + D) c.size} (hu : (wireClass c u).hasGuess = false) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    ∃ j : Fin c.size, u = .gate j ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · rw [wireClass_natAdd] at hu; cases hu
  · cases ho : (wireClass c (.gate k)).hasObs
    · exact Or.inr ⟨k, rfl, Finset.mem_union_left _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩
    · exact Or.inr ⟨k, rfl, Finset.mem_union_right _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩

public lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireClass c (.gate r) ≠ .const) :
    Nonempty (BinGate c.program r) := by
  have htrace : ∀ {U : Type} (I : Interpretation gf2Sig U) (x : Fin (64 + D) → U),
      c.program.trace I x (.gate r) =
        I (c.program.lines r).op (fun a => c.program.trace I x ((c.program.lines r).wires a)) :=
    fun I x => by show c.program.eval I x r = _; rw [← Program.lines_eval]; rfl
  have hs : c.program.wireSupport (.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) :=
    htrace (supportInterpretation gf2Sig (64 + D)) (fun i => {i})
  have hv := fun x => htrace gf2Interp x
  have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = Wire.gate k → k.val < r.val :=
    fun a k h => program_wire_gate_lt c.program r a k h
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    have hemp : c.program.wireSupport (.gate r) = ∅ := by
      rw [hs]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; rintro ⟨a, _⟩; exact Fin.elim0 a
    exact absurd ((WireClass.ofSupport_eq_const_iff _).mpr hemp) hne
  | xor =>
    exact ⟨⟨true, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩
  | and =>
    exact ⟨⟨false, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩

public lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf c .obs)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (outputsOf c .obs).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆ lowBits 4 := fun k hk =>
    mem_lowBits.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
  have hle := (Finset.card_le_card hsub).trans_eq (card_lowBits (n := 4) (by decide))
  omega

lemma trace_guess_eq_false_of_support_zero {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hconst : gatesOf c .const = ∅) (x : Fin (64 + D) → Bool)
    (v : Wire (64 + D) c.size) (hv : wireClass c v = .guess)
    (hx : ∀ ι ∈ c.program.wireSupport v, x ι = false) :
    c.program.trace gf2Interp x v = false := by
  have hgate : ∀ r : Fin c.size, wireClass c (.gate r) = .guess →
      (∀ ι ∈ c.program.wireSupport (.gate r), x ι = false) →
      c.program.trace gf2Interp x (.gate r) = false := by
    intro r
    induction r using WellFoundedLT.induction with
    | _ r ih =>
      intro hr hxr
      obtain ⟨G⟩ := binGate_of_nonconst c r (by simp [hr])
      have hjoin := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [hr]))
      have hchild : ∀ w : Wire (64 + D) c.size,
          (∀ k : Fin c.size, w = .gate k → k < r) →
          (wireClass c w).hasObs = false →
          (∀ ι ∈ c.program.wireSupport w, x ι = false) →
          c.program.trace gf2Interp x w = false := by
        intro w hwlt hwO hxw
        rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
        · rw [wireClass_castAdd] at hwO; cases hwO
        · rw [Program.trace_input]
          exact hxw _ (by simp [Program.wireSupport])
        · cases hk : (wireClass c (.gate k)).hasGuess
          · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext hwO hk)) (Finset.notMem_empty k)
          · exact ih k (hwlt k rfl) (WireClass.ext hwO hk) hxw
      rw [G.trace_eq,
        hchild _ G.lhs_lt hjoin.1 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_left _ hι)),
        hchild _ G.rhs_lt hjoin.2 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_right _ hι))]
      cases G.isXor <;> rfl
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · rw [Program.trace_input]
    exact hx _ (by simp [Program.wireSupport])
  · exact hgate r hv hx

/--
When a circuit has no slack (`rs.prod = 2 ^ |outputsOf .guess|`), no constant gates, and at most `g`
guess-only gates, the guess-only output map is a bijection on `Fin D → Bool` that fixes `0` on the
support of every guess gate. Clearing at most `2 * g` guess-only output bits therefore forces any
guess-only wire `v` to `false`.
-/
public lemma S_guess_local_clear_forces_guess_zero (I : InvCircuit)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card)
    (hconst : gatesOf I.c .const = ∅)
    (g : ℕ) (hGg : (gatesOf I.c .guess).card ≤ g) (hg : 1 ≤ g := by omega)
    (v : Wire (64 + digitWidth I.rs) I.c.size) (hv : wireClass I.c v = .guess) :
    ∃ S : Finset (Fin 64), S ⊆ outputsOf I.c .guess ∧ S.card ≤ 2 * g ∧
      ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w v = false := by
  classical
  set D := digitWidth I.rs
  have hD : D = (outputsOf I.c .guess).card :=
    digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod
  let Φ : (Fin D → Bool) → (outputsOf I.c .guess → Bool) := fun x k =>
    I.c.program.trace gf2Interp (Fin.addCases (fun _ => false) x) (I.c.outputs k.val)
  have hΦ_eq : ∀ (o : u64) (g : Fin I.rs.prod) (k : outputsOf I.c .guess),
      I.c.program.trace gf2Interp (inputWires I.rs o g) (I.c.outputs k.val) =
        Φ (digitBits I.rs g) k := fun o g k => by
    apply Program.trace_congr
    intro ι hι
    have hnobs : (wireClass I.c (I.c.outputs k.val)).hasObs = false := by
      rw [mem_outputsOf.mp k.property]
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (I.c.outputs k.val)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hnobs] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', inputWires_natAdd, Fin.addCases_right]
  have hsurjΦ : Function.Surjective Φ := fun f => by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective f
    refine ⟨digitBits I.rs g, funext fun k => ?_⟩
    rw [← hΦ_eq 0#64 g k]
    exact congrFun hg k
  have hinjΦ : Function.Injective Φ :=
    ((Fintype.bijective_iff_surjective_and_card Φ).mpr
      ⟨hsurjΦ, by rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe, hD]⟩).1
  let T : Finset (Fin D) := Finset.univ.filter fun j =>
    ∃ r ∈ gatesOf I.c .guess, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r)
  have hTcard : T.card ≤ 2 * g := by
    let wireToGuess : Wire (64 + D) I.c.size → Finset (Fin D)
      | .input ι => Fin.addCases (fun _ => ∅) (fun j => {j}) ι
      | .gate _ => ∅
    have hwCard : ∀ u : Wire (64 + D) I.c.size, (wireToGuess u).card ≤ 1 := fun u => by
      rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩ <;> simp [wireToGuess]
    let dir : Fin I.c.size → Finset (Fin D) := fun r =>
      if hr : wireClass I.c (.gate r) ≠ .const then
        let G := Classical.choice (binGate_of_nonconst I.c r hr)
        wireToGuess G.lhs ∪ wireToGuess G.rhs
      else ∅
    have hdirCard : ∀ r, (dir r).card ≤ 2 := fun r => by
      dsimp only [dir]
      split_ifs with hr
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hwCard _) (hwCard _))
      · simp
    have hreach : ∀ r : Fin I.c.size, r ∈ gatesOf I.c .guess →
        ∀ j : Fin D, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r) →
          j ∈ (gatesOf I.c .guess).biUnion dir := by
      intro r
      induction r using WellFoundedLT.induction with
      | _ r ih =>
        intro hr j hj
        have hrne : wireClass I.c (.gate r) ≠ .const := by simp [mem_gatesOf.mp hr]
        let G := Classical.choice (binGate_of_nonconst I.c r hrne)
        have hjoin := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr]))
        have hstep : ∀ u : Wire (64 + D) I.c.size,
            (∀ k, u = .gate k → k < r) → (wireClass I.c u).hasObs = false →
            Fin.natAdd 64 j ∈ I.c.program.wireSupport u →
            (u = G.lhs ∨ u = G.rhs) → j ∈ (gatesOf I.c .guess).biUnion dir := by
          intro u hult huO hju huLR
          rcases wire_cases u with ⟨i, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hju
            have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hju))
            subst hjj'
            refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
            dsimp only [dir]; rw [dite_eq_left hrne]
            rcases huLR with hL | hR
            · exact Finset.mem_union_left _ (by rw [← hL]; simp [wireToGuess])
            · exact Finset.mem_union_right _ (by rw [← hR]; simp [wireToGuess])
          · cases hk : (wireClass I.c (.gate k)).hasGuess
            · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext huO hk)) (Finset.notMem_empty k)
            · exact ih k (hult k rfl) (mem_gatesOf.mpr (WireClass.ext huO hk)) j hju
        rw [G.supp_eq, Finset.mem_union] at hj
        rcases hj with hL | hR
        · exact hstep G.lhs G.lhs_lt hjoin.1 hL (Or.inl rfl)
        · exact hstep G.rhs G.rhs_lt hjoin.2 hR (Or.inr rfl)
    have hsub : T ⊆ (gatesOf I.c .guess).biUnion dir := fun j hj => by
      obtain ⟨r, hr, hjr⟩ := (Finset.mem_filter.mp hj).2
      exact hreach r hr j hjr
    calc T.card ≤ ((gatesOf I.c .guess).biUnion dir).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ gatesOf I.c .guess, (dir r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ gatesOf I.c .guess, 2 := Finset.sum_le_sum fun r _ => hdirCard r
      _ = (gatesOf I.c .guess).card * 2 := by simp
      _ ≤ 2 * g := by omega
  let J := guessInIndices I.c
  have hJc_sub_T : Jᶜ ⊆ T := by
    intro j hj
    by_contra hjT
    have hjJ : j ∉ J := Finset.mem_compl.mp hj
    let x0 : Fin D → Bool := fun _ => false
    let x1 : Fin D → Bool := fun j' => decide (j' = j)
    have hΦeq : Φ x0 = Φ x1 := funext fun ⟨k, hk⟩ => by
      apply Program.trace_congr
      intro ι hι
      have hne : ι ≠ Fin.natAdd 64 j := by
        intro hEq
        subst hEq
        rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j', hj'⟩ | ⟨r, hr⟩
        · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
        · rw [hj'] at hι
          simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hι
          have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hι))
          exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hjj' ▸ hj'⟩)
        · rw [hr] at hι
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hι⟩)
      revert hne
      refine Fin.addCases (fun _ _ => by simp) (fun j' hne => ?_) ι
      simp only [Fin.addCases_right, x0, x1]
      have hne' : j' ≠ j := fun h => hne (by subst h; rfl)
      simp [hne']
    have h01 := congrFun (hinjΦ hΦeq) j
    simp [x0, x1] at h01
  let E := (outputsOf I.c .guess).filter (fun k => ∃ r, I.c.outputs k = .gate r)
  let S_TJ := (outputsOf I.c .guess).filter (fun k => ∃ j ∈ T, I.c.outputs k = .input (Fin.natAdd 64 j))
  let S_E := E ∪ S_TJ
  have hS_E_sub : S_E ⊆ outputsOf I.c .guess :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS_E_card : S_E.card ≤ 2 * g := by
    let φ : Fin D → Wire (64 + D) I.c.size := fun j => .input (Fin.natAdd 64 j)
    have hφ : Function.Injective φ := fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
    have hJcard : J.card = (outputsOf I.c .guess \ E).card := by
      have hfilt : ((outputsOf I.c .guess).filter fun k => ∀ q, I.c.outputs k ≠ .gate q) =
          outputsOf I.c .guess \ E := by
        ext k; simp only [E, Finset.mem_filter, Finset.mem_sdiff, not_exists, not_and]; tauto
      rw [card_guessInIndices_eq I.c I.outputs_injective, hfilt]
    have hTJimg : (T ∩ J).image φ = S_TJ.image I.c.outputs := by
      ext u
      simp only [S_TJ, J, guessInIndices, Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨hjT, k, hk, hkj⟩, rfl⟩
        exact ⟨k, ⟨hk, j, hjT, hkj⟩, hkj⟩
      · rintro ⟨k, ⟨hk, j, hjT, hkj⟩, rfl⟩
        exact ⟨j, ⟨hjT, k, hk, hkj⟩, hkj.symm⟩
    have hTJcard : S_TJ.card = (T ∩ J).card := by
      calc S_TJ.card = (S_TJ.image I.c.outputs).card :=
            (Finset.card_image_of_injective _ I.outputs_injective).symm
        _ = ((T ∩ J).image φ).card := congrArg Finset.card hTJimg.symm
        _ = (T ∩ J).card := Finset.card_image_of_injective _ hφ
    have hdisj : Disjoint E S_TJ := Finset.disjoint_left.mpr fun k hkE hkTJ => by
      obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hkE
      obtain ⟨_, j, _, hj⟩ := Finset.mem_filter.mp hkTJ
      rw [hr] at hj; cases hj
    have hEcard : E.card = Jᶜ.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hJcard
      change J.card = (outputsOf I.c .guess).card - E.card at hJcard
      have hEle : E.card ≤ (outputsOf I.c .guess).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_compl, Fintype.card_fin]
      change E.card = D - J.card
      omega
    have hTsplit : (T ∩ J).card + Jᶜ.card = T.card := by
      have hunion : (T ∩ J) ∪ Jᶜ = T := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun h => h.elim (·.1) (fun hj => hJc_sub_T (Finset.mem_compl.mpr hj)),
          fun hjT => by by_cases hj : j ∈ J <;> [exact Or.inl ⟨hjT, hj⟩; exact Or.inr hj]⟩
      have hd : Disjoint (T ∩ J) Jᶜ := Finset.disjoint_left.mpr fun j hj1 hj2 =>
        Finset.mem_compl.mp hj2 (Finset.mem_inter.mp hj1).2
      rw [← Finset.card_union_of_disjoint hd, hunion]
    rw [Finset.card_union_of_disjoint hdisj, hEcard, hTJcard]
    omega
  have hS_E_zero : ∀ w : u64, (∀ k ∈ S_E, w.getLsbD k.val = false) →
      ∀ j ∈ T, I.digit w j = false := by
    intro w hw
    let x' : Fin D → Bool := fun j => if j ∈ T then false else I.digit w j
    have hΦeq : Φ (I.digit w) = Φ x' := funext fun ⟨k, hk⟩ => by
      rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
      · simp only [Φ, hj, Program.trace_input, Fin.addCases_right, x']
        split_ifs with hjT
        · have hkS : k ∈ S_E := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, j, hjT, hj⟩)
          exact (I.digit_of_output hj w).trans (hw k hkS)
        · rfl
      · have hkE : k ∈ S_E := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, r, hr⟩)
        have hLHS : Φ (I.digit w) ⟨k, hk⟩ = false := by
          rw [← hΦ_eq (I.obs w) (I.guess w) ⟨k, hk⟩]
          exact (I.tr_output w k).trans (hw k hkE)
        have hRHS : Φ x' ⟨k, hk⟩ = false := by
          refine trace_guess_eq_false_of_support_zero I.c hconst _ _ (mem_outputsOf.mp hk) fun ι hι => ?_
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          have hge : 64 ≤ ι.val := by
            by_contra hlt
            have hobs : (wireClass I.c (I.c.outputs k)).hasObs = true := by
              rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
            rw [mem_outputsOf.mp hk] at hobs; cases hobs
          have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hι', Fin.addCases_right]
          have hjT : (⟨ι.val - 64, by omega⟩ : Fin D) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hr ▸ hι' ▸ hι⟩
          simp [x', hjT]
        rw [hLHS, hRHS]
    intro j hjT
    have hEq := congrFun (hinjΦ hΦeq) j
    simpa [x', hjT] using hEq
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · by_cases hjJ : j ∈ J
    · obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hjJ).2
      refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp; omega, fun w hw => ?_⟩
      rw [I.tr_guess, I.digit_of_output hkj w]
      exact hw k (Finset.mem_singleton_self k)
    · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
      rw [I.tr_guess]
      exact hS_E_zero w hw j (hJc_sub_T (Finset.mem_compl.mpr hjJ))
  · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
    refine trace_guess_eq_false_of_support_zero I.c hconst _ _ hv fun ι hι => ?_
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (.gate r)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hv] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', InvCircuit.env, inputWires_natAdd]
    exact hS_E_zero w hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, mem_gatesOf.mpr hv, hι' ▸ hι⟩)

/-- The earliest mixed gate in topological order combines one `obs`-only wire and one `guess`-only wire. -/
public lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hmin : IsLeast ↑(gatesOf c .mix) r₀) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := by
  have hrM := mem_gatesOf.mp hmin.1
  obtain ⟨G⟩ := binGate_of_nonconst c r₀ (by simp [hrM])
  have hnotMix : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r₀) → wireClass c u ≠ .mix := by
    intro u hult hM
    rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at hM; simp at hM
    · rw [wireClass_natAdd] at hM; simp at hM
    · exact not_lt_of_ge (hmin.2 (mem_gatesOf.mpr hM)) (hult k rfl)
  have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
    G.wireClass_eq.symm.trans hrM
  have hjoin_split : ∀ a b : WireClass, a.join b = .mix → a ≠ .mix → b ≠ .mix →
      (a = .obs ∧ b = .guess) ∨ (a = .guess ∧ b = .obs) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> decide
  rcases hjoin_split _ _ hjoin (hnotMix G.lhs G.lhs_lt) (hnotMix G.rhs G.rhs_lt) with
    ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨G, hl, hr⟩
  · exact ⟨G.swap, hr, hl⟩

public lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := by
  obtain ⟨G, hl, hg⟩ :=
    earliestMixGate_inputs c (r₀ := r) ⟨hrMix, fun k _ => by rw [Fin.le_def]; omega⟩
  have hnotGate : ∀ u : Wire (64 + D) c.size, (∀ k, u = .gate k → k < r) → ∀ k, u ≠ .gate k :=
    fun u hu k hk => absurd (hu k hk : k.val < r.val) (by omega)
  obtain ⟨i, hi⟩ : ∃ i : Fin 64, G.lhs = .input (Fin.castAdd D i) := by
    rcases wire_cases G.lhs with h | ⟨j, hj⟩ | ⟨k, hk⟩
    · exact h
    · rw [hj, wireClass_natAdd] at hl; simp at hl
    · exact absurd hk (hnotGate _ G.lhs_lt k)
  obtain ⟨j, hj⟩ : ∃ j : Fin D, G.rhs = .input (Fin.natAdd 64 j) := by
    rcases wire_cases G.rhs with ⟨i', hi'⟩ | h | ⟨k, hk⟩
    · rw [hi', wireClass_castAdd] at hg; simp at hg
    · exact h
    · exact absurd hk (hnotGate _ G.rhs_lt k)
  exact ⟨G.isXor, i, j, fun x => by simpa [hi, hj, Program.trace_input] using G.trace_eq x⟩

public inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) :
    Wire (64 + D) s → Wire (64 + D) s → Prop
  | gateGate : Gate1MixedShape r₀ (.gate r₀) (.gate r₀)
  | gateObs (i : Fin 64) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.castAdd D i))
  | gateGuess (j : Fin D) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.natAdd 64 j))
  | obsGuess (i : Fin 64) (j : Fin D) :
      Gate1MixedShape r₀ (.input (Fin.castAdd D i)) (.input (Fin.natAdd 64 j))

public lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := by
  have hrM := mem_gatesOf.mp hr₁Mix
  obtain ⟨G⟩ := binGate_of_nonconst c r₁ (by simp [hrM])
  have toR₀ : ∀ {u : Wire (64 + D) c.size} {k : Fin c.size},
      (∀ k, u = .gate k → k < r₁) → u = .gate k → u = .gate r₀ := fun {_ k} hlt hk =>
    hk.trans (congrArg Wire.gate (Fin.ext (by have : k.val < r₁.val := hlt k hk; omega)))
  have hShape : Gate1MixedShape r₀ G.lhs G.rhs ∨ Gate1MixedShape r₀ G.rhs G.lhs := by
    have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
      G.wireClass_eq.symm.trans hrM
    rcases wire_cases G.lhs with ⟨i, hv⟩ | ⟨j, hv⟩ | ⟨k, hv⟩ <;>
      rcases wire_cases G.rhs with ⟨i', hv'⟩ | ⟨j', hv'⟩ | ⟨k', hv'⟩
    · rw [hv, hv', wireClass_castAdd, wireClass_castAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inl (by rw [hv, hv']; exact .obsGuess i j')
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateObs i)
    · exact Or.inr (by rw [hv, hv']; exact .obsGuess i' j)
    · rw [hv, hv', wireClass_natAdd, wireClass_natAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateGuess j)
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateObs i')
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateGuess j')
    · exact Or.inl (by rw [toR₀ G.lhs_lt hv, toR₀ G.rhs_lt hv']; exact .gateGate)
  exact hShape.elim (⟨G, ·⟩) (⟨G.swap, ·⟩)

/-! ### Circuit Slack Regimes -/

/-- Odd-parity 0-slack regime: `rs.prod = 2 ^ 58` with 58 guess outputs and 6 obs+mix outputs. -/
public structure OddCovered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card

/-- Odd-parity 1-slack regime: 57 guess outputs, 4 low obs outputs, and 3 mixed outputs. -/
public structure OddOneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3

/-- Even-parity 0-slack regime: 58 guess outputs, `obs ⊆ lowBits 5`, and 6 obs+mix outputs. -/
public structure EvenCovered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6

/-- Even-parity 1-slack regime: 57 guess outputs, `obs ⊆ lowBits 5`, and 7 obs+mix outputs. -/
public structure EvenOneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 7

/-- Even-parity 2-slack regime: 56 guess outputs, `obs = lowBits 5`, and 3 mixed outputs. -/
public structure TwoSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 2)
  obs_eq : outputsOf I.c .obs = lowBits 5
  mix_card : (outputsOf I.c .mix).card = 3
