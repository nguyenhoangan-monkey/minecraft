module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
open Cslib.Circuits

def boolBin (isXor x y : Bool) : Bool := sorry
lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := sorry
lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := sorry
lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := sorry
lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := sorry
lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := sorry
lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b) (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := sorry
def lowBits (n : ℕ) : Finset (Fin 64) := sorry
lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := sorry
lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n := sorry
def weight {n : ℕ} (f : Fin n → Bool) : ℕ := sorry
def seed64 (r : Fin 64) : u64 := sorry
lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := sorry
lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := sorry
lemma seed64_getLsbD_highConst {r p : Fin 64} {b : Bool} (hp : 4 ≤ p.val)
    (h4 : decide (16 ≤ r.val ∧ r.val < 48) = b) (hhi : decide (32 ≤ r.val) = b) :
    (seed64 r).getLsbD p.val = b := sorry
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := sorry
lemma digitBits_zero (rs : List ℕ) (h : 0 < rs.prod) (j : Fin (digitWidth rs)) :
    digitBits rs ⟨0, h⟩ j = false := sorry
lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ weight (digitBits rs g) ≤ rs.prod ∧
      (weight (digitBits rs g) < digitWidth rs → 2 ^ weight (digitBits rs g) < rs.prod) := sorry
lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := sorry
@[ext]
structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

namespace WireClass

abbrev const : WireClass := ⟨false, false⟩
abbrev obs : WireClass := ⟨true, false⟩
abbrev guess : WireClass := ⟨false, true⟩
abbrev mix : WireClass := ⟨true, true⟩

def join (a b : WireClass) : WireClass := sorry
def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass := sorry
lemma hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := sorry
lemma hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := sorry
lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := sorry
lemma ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := sorry
end WireClass

def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass := sorry
lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := sorry
lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := sorry
def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) := sorry
def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) := sorry
lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := sorry
lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := sorry
def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) := sorry
structure InvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := sorry
namespace InvCircuit

abbrev env (I : InvCircuit) (w : u64) : Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

abbrev tr (I : InvCircuit) (w : u64) (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

abbrev digit (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

lemma tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := sorry
lemma tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := sorry
lemma tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := sorry
lemma tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := sorry
lemma digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := sorry
end InvCircuit

lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := sorry
lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : (wireClass c v).hasObs = false)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := sorry
lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (hc : wireClass c v = .const)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := sorry
lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := sorry
lemma card_wireClass_partition {α : Type*} [Fintype α] (f : α → WireClass) :
    (Finset.univ.filter (f · = .const)).card + (Finset.univ.filter (f · = .obs)).card +
      (Finset.univ.filter (f · = .guess)).card + (Finset.univ.filter (f · = .mix)).card =
      Fintype.card α := sorry
lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := sorry
lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := sorry
lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := sorry
lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := sorry
lemma InvCircuit.guess_eval_surjective (I : InvCircuit) :
    Function.Surjective fun (g : Fin I.rs.prod) (k : outputsOf I.c .guess) =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val) := sorry
lemma InvCircuit.outputs_injective (I : InvCircuit) : Function.Injective I.c.outputs := sorry
lemma InvCircuit.outputsOf_const_empty (I : InvCircuit) : outputsOf I.c .const = ∅ := sorry
lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := sorry
lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 := sorry
lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := sorry
structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
  isXor : Bool
  lhs : Wire n g
  rhs : Wire n g
  lhs_lt : ∀ k : Fin g, lhs = .gate k → k < r
  rhs_lt : ∀ k : Fin g, rhs = .gate k → k < r
  supp_eq : p.wireSupport (.gate r) = p.wireSupport lhs ∪ p.wireSupport rhs
  trace_eq : ∀ x, p.trace gf2Interp x (.gate r) =
    boolBin isXor (p.trace gf2Interp x lhs) (p.trace gf2Interp x rhs)

def BinGate.swap {n g : ℕ} {p : Program gf2Sig n g} {r : Fin g} (G : BinGate p r) :
    BinGate p r where
  isXor := sorry
lemma BinGate.wireClass_eq {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) :
    wireClass c (.gate r) = (wireClass c G.lhs).join (wireClass c G.rhs) := sorry
lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64} {u : Wire (64 + D) c.size}
    (hu : (wireClass c u).hasGuess = false) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    ∃ j : Fin c.size, u = .gate j ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := sorry
lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireClass c (.gate r) ≠ .const) :
    Nonempty (BinGate c.program r) := sorry
lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := sorry
lemma trace_guess_eq_false_at_zero (I : InvCircuit) (hpos : 0 < I.rs.prod)
    (hdisj : gatesOf I.c .const = ∅ ∨ gatesOf I.c .guess = ∅) (o : u64)
    (v : Wire (64 + digitWidth I.rs) I.c.size) (hv : wireClass I.c v = .guess) :
    I.c.program.trace gf2Interp (inputWires I.rs o ⟨0, hpos⟩) v = false := sorry
lemma S_guess_clear_forces_guess_zero (I : InvCircuit)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card)
    (hdisj : gatesOf I.c .const = ∅ ∨ gatesOf I.c .guess = ∅) :
    ∀ w : u64, (∀ k ∈ outputsOf I.c .guess, w.getLsbD k.val = false) →
      ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
        wireClass I.c v = .guess → I.tr w v = false := sorry
lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hmin : IsLeast ↑(gatesOf c .mix) r₀) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := sorry
lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := sorry
inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) : Wire (64 + D) s → Wire (64 + D) s → Prop
  | gateGate : Gate1MixedShape r₀ (.gate r₀) (.gate r₀)
  | gateObs (i : Fin 64) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.castAdd D i))
  | gateGuess (j : Fin D) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.natAdd 64 j))
  | obsGuess (i : Fin 64) (j : Fin D) :
      Gate1MixedShape r₀ (.input (Fin.castAdd D i)) (.input (Fin.natAdd 64 j))

lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := sorry
structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card
  const_le_one : (gatesOf I.c .const).card ≤ 1

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3
  const_empty : gatesOf I.c .const = ∅

structure ObsTripleXorPair (I : InvCircuit) : Prop where
  obs_triple_xor : ∃ (k l i j : Fin 64), 4 ≤ k.val ∧
    ∀ w : u64, w.getLsbD k.val =
      ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))

structure Tier1LowBitsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)

lemma decorationObs_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs 1 0 w).getLsbD j = (w.getLsbD j ^^ decide (j = 4)) := sorry
lemma decorationObs_tier1 : Tier1LowBitsProps (decorationObs 1 0) where
  low_lt4 := sorry
structure Tier2WitnessProps (obs : u64 → u64) : Prop extends Tier1LowBitsProps obs where
  highConst_flip : ∀ (b : Bool) (i : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = b) ∧ (obs w).getLsbD i.val = !b
  bit4Only_zero : ∀ i : Fin 64, ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = decide (p.val = 4)) ∧ (obs w).getLsbD i.val = false
  hiZero_and : ∀ i j : Fin 64, ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highZero_xor : ∀ i j : Fin 64, i ≠ j → ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false

structure Tier2Inv extends InvCircuit where
  hobs : Tier2WitnessProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

instance : Coe Tier2Inv InvCircuit := sorry
def obsTable : Vector u64 64 := sorry
def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 := sorry
lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := sorry
lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := sorry
lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := sorry
lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := sorry
lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] := sorry
def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  := sorry
lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i : Fin 64) {k : ℕ} (hk : (orMaskAux tbl p f k).getLsbD i.val = true) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := sorry
lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := sorry
def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool := sorry
def obsTableCheck (tbl : Vector u64 64) : Bool := sorry
lemma obsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (h1 : Tier1LowBitsProps obs) (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : obsTableCheck tbl = true) : Tier2WitnessProps obs := sorry
lemma decorationSeed_tier2 : Tier2WitnessProps (decorationObs 1 0) := sorry
lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := sorry
lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := sorry
lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := sorry
lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a i : Fin 64} (ha : 4 ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := sorry
lemma obs_bin_seedBit_impossible {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a m i : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False := sorry
lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := sorry
lemma obs_xor_obs_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) = w.getLsbD k.val := sorry
lemma obs_xor_obs_ne_xor_highSeedBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := sorry
lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := sorry
lemma high_obs_output_is_gate (I : Tier2Inv) :
    ∀ k ∈ (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf I.c .obs, I.c.outputs k = Wire.gate r := sorry
lemma obsGate_high_output_eq_four_or_tripleXor (I : Tier2Inv) {k : Fin 64} {r : Fin I.c.size}
    (hk : 4 ≤ k.val) (hout : I.c.outputs k = .gate r) (hr : r ∈ gatesOf I.c .obs)
    (hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1) :
    (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
    (∃ s ∈ gatesOf I.c .obs, s < r ∧
      ∃ l i j : Fin 64,
        (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
        (∀ w : u64, w.getLsbD k.val =
          ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := sorry
lemma obs_high_output_pair_implies_tripleXor (I : Tier2Inv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) :
    ObsTripleXorPair I := sorry
lemma obsGate_size1_ne_xor_highSeedBits (I : Tier2Inv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := sorry
lemma classify_circuit (I : Tier2Inv) : Covered I ∨ OneSlack I ∨ ObsTripleXorPair I := sorry
lemma covered_impossible (I : Tier2Inv) (h : Covered I) : False := sorry
lemma oneSlack_impossible (I : Tier2Inv) (h : OneSlack I) : False := sorry
@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def obsBit (i : Fin 64) : ObsAffine := sorry
def seedBit (k : Fin 64) : ObsAffine := sorry
instance : XorOp ObsAffine := sorry
lemma xor_mask (a b : ObsAffine) : (a ^^^ b).mask = a.mask ^^^ b.mask := sorry
lemma xor_c1 (a b : ObsAffine) : (a ^^^ b).c1 = (a.c1 ^^ b.c1) := sorry
lemma xor_chi (a b : ObsAffine) : (a ^^^ b).chi = (a.chi ^^ b.chi) := sorry
def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool := sorry
abbrev eval (f : ObsAffine) (obs : u64 → u64) (r : Fin 64) : Bool :=
  f.evalRow (fun t => obs (seed64 t)) r

def maskWeight (f : ObsAffine) : ℕ := sorry
def totalWeight (f : ObsAffine) : ℕ := sorry
instance : Zero ObsAffine := sorry
lemma eval_obsBit (i : Fin 64) (obs : u64 → u64) (r : Fin 64) :
    (obsBit i).eval obs r = (obs (seed64 r)).getLsbD i.val := sorry
lemma eval_xor (a b : ObsAffine) (obs : u64 → u64) (r : Fin 64) :
    (a ^^^ b).eval obs r = (a.eval obs r ^^ b.eval obs r) := sorry
lemma eval_seedBit {obs : u64 → u64} (hobs : Tier1LowBitsProps obs) (k r : Fin 64) :
    (seedBit k).eval obs r = (seed64 r).getLsbD k.val := sorry
lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := sorry
lemma maskWeight_seedBit (k : Fin 64) : (seedBit k).maskWeight ≤ 1 := sorry
lemma maskWeight_xor_le (a b : ObsAffine) :
    (a ^^^ b).maskWeight ≤ a.maskWeight + b.maskWeight := sorry
end ObsAffine

structure DecObsProps (obs : u64 → u64) : Prop extends Tier2WitnessProps obs where
  lin_indep : ∀ f : ObsAffine, f.totalWeight ≤ 6 →
    (∀ r : Fin 64, f.eval obs r = false) → f = 0

structure DecInv extends InvCircuit where
  hobs : DecObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

def DecInv.toTier2 (I : DecInv) : Tier2Inv := sorry
def dualRows : Vector u64 64 := sorry
def u62Cert : u64 := sorry
def u65Cert : u64 := sorry
def obsVHi : u64 := sorry
def obsDualPiv (j : Fin 64) : u64 := sorry
def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  := sorry
lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := sorry
lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2InnerProduct d (BitVec.allOnes 64)) ^^
      (f.chi && gf2InnerProduct d obsVHi)) = false := sorry
structure DualCert (tbl rows : Vector u64 64) (u62 u65 : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 =
    obsDualPiv j ^^^ (if u62.getLsbD j.val then BitVec.twoPow 64 62 else 0#64)
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = decide (j.val = 63)
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65.getLsbD j.val
  weight_u62 : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && u62.getLsbD t.val)
  weight_u65 : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && u65.getLsbD t.val)
  weight_xor : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && (u62 ^^^ u65).getLsbD t.val)

def checkDualCert (tbl rows : Vector u64 64) (u62 u65 : u64) : Bool := sorry
lemma checkDualCert_sound {tbl rows : Vector u64 64} {u62 u65 : u64}
    (h : checkDualCert tbl rows u62 u65 = true) : DualCert tbl rows u62 u65 := sorry
lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hc : DualCert tbl rows u62 u65) (f : ObsAffine) (hcard : f.totalWeight ≤ 6)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := sorry
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) where
  toTier2WitnessProps := sorry
lemma ObsAffine.eq_of_eval_eq {obs : u64 → u64} (hobs : DecObsProps obs)
    {f g : ObsAffine} (hw : f.maskWeight + g.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.eval obs r = g.eval obs r) : f = g := sorry
lemma ObsAffine.eval_tripleXor_obsBits_ne_highSeedBit {obs : u64 → u64} (hobs : DecObsProps obs)
    {k l i j : Fin 64} (hk : 4 ≤ k.val)
    (h : ∀ w : u64, w.getLsbD k.val =
      ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val))) : False := sorry
lemma obsTripleXorPair_impossible (I : DecInv) (h : ObsTripleXorPair I.toTier2) : False := sorry
public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := sorry

