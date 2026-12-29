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
lemma ofNat_getLsbD_false_of_lt_two_pow {w n k e : ℕ} (hn : n < 2 ^ e) (hk : e ≤ k) :
    (BitVec.ofNat w n).getLsbD k = false := sorry
lemma allOnes_xor_ofNat_getLsbD_true {w n k e : ℕ} (hk : k < w) (hn : n < 2 ^ e) (he : e ≤ k) :
    (BitVec.allOnes w ^^^ BitVec.ofNat w n).getLsbD k = true := sorry
lemma getLsbD_eq_false_of_not {w : ℕ} {v : BitVec w} {i : Fin w}
    (hf : (~~~v).getLsbD i.val = true) :
    v.getLsbD i.val = false := sorry
lemma twoPow_getLsbD_self {w : ℕ} (k : Fin w) :
    (BitVec.twoPow w k.val).getLsbD k.val = true := sorry
lemma twoPow_getLsbD_ne {w : ℕ} (k m : Fin w) (h : m ≠ k) :
    (BitVec.twoPow w k.val).getLsbD m.val = false := sorry
lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := sorry
lemma highBit_ne_xor_other_bits {w : ℕ} {b m n : Fin w} (hmb : m ≠ b) (hnb : n ≠ b) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val ^^ x.getLsbD n.val) := sorry
def lowBits (n : ℕ) : Finset (Fin 64) := sorry
lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := sorry
lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n := sorry
lemma eq_of_two_notMem_of_card_le {D : ℕ} {J : Finset (Fin D)} {α₀ α₁ : Fin D}
    (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J) (hD : D ≤ J.card + 1) : α₀ = α₁ := sorry
lemma two_pow_factor_of_mul_eq {r P M : ℕ} (h : r * P = 2 ^ M) :
    ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M := sorry
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := sorry
lemma digitBits_zero (rs : List ℕ) (h : 0 < rs.prod) (j : Fin (digitWidth rs)) :
    digitBits rs ⟨0, h⟩ j = false := sorry
def weight {n : ℕ} (f : Fin n → Bool) : ℕ := sorry
lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ weight (fun i : Fin c => d.testBit i.val) ≤ d % 2 ^ c + 1 := sorry
lemma digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
    2 ^ weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) ≤ r ∧
      (weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) < Nat.clog 2 r →
        2 ^ weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) < r) := sorry
lemma digitBits_trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    weight (digitBits (r :: rs) g) =
      weight (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val) +
        weight (digitBits rs (Fin.modNat (m := r) g)) := sorry
lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ weight (digitBits rs g) ≤ rs.prod ∧
      (weight (digitBits rs g) < digitWidth rs → 2 ^ weight (digitBits rs g) < rs.prod) := sorry
lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := sorry
def seed64 (r : Fin 64) : u64 := sorry
lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := sorry
lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := sorry
@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def const (b : Bool) : ObsAffine := sorry
def obsBit (i : Fin 64) : ObsAffine := sorry
def seedBit (k : Fin 64) : ObsAffine := sorry
def xor (a b : ObsAffine) : ObsAffine := sorry
instance : XorOp ObsAffine := sorry
lemma xor_mask (a b : ObsAffine) : (a ^^^ b).mask = a.mask ^^^ b.mask := sorry
lemma xor_c1 (a b : ObsAffine) : (a ^^^ b).c1 = (a.c1 ^^ b.c1) := sorry
lemma xor_chi (a b : ObsAffine) : (a ^^^ b).chi = (a.chi ^^ b.chi) := sorry
def eval (f : ObsAffine) (obs : u64 → u64) (r : Fin 64) : Bool := sorry
def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool := sorry
def maskWeight (f : ObsAffine) : ℕ := sorry
def totalWeight (f : ObsAffine) : ℕ := sorry
instance : Zero ObsAffine := sorry
lemma eval_const (b : Bool) (obs : u64 → u64) (r : Fin 64) : (const b).eval obs r = b := sorry
lemma eval_obsBit (i : Fin 64) (obs : u64 → u64) (r : Fin 64) :
    (obsBit i).eval obs r = (obs (seed64 r)).getLsbD i.val := sorry
lemma eval_xor (a b : ObsAffine) (obs : u64 → u64) (r : Fin 64) :
    (a ^^^ b).eval obs r = (a.eval obs r ^^ b.eval obs r) := sorry
lemma maskWeight_const (b : Bool) : (const b).maskWeight = 0 := sorry
lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := sorry
lemma maskWeight_seedBit (k : Fin 64) : (seedBit k).maskWeight ≤ 1 := sorry
lemma maskWeight_xor_le (a b : ObsAffine) :
    (a ^^^ b).maskWeight ≤ a.maskWeight + b.maskWeight := sorry
end ObsAffine

structure ObsTableProps (row : Fin 64 → u64) : Prop where
  lin_indep : ∀ f : ObsAffine, f.totalWeight ≤ 6 →
    (∀ r : Fin 64, f.evalRow row r = false) → f = 0
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (row r).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 64,
    (32 ≤ r.val ∧ r.val < 48) ∧ (row r).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 64,
    (16 ≤ r.val ∧ r.val < 32) ∧ (row r).getLsbD i.val = false
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((row r).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧ (row r).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((row r).getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) = true ∧
      (row r).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 64,
    r.val < 32 ∧ (row r).getLsbD i.val = true ∧ (row r).getLsbD j.val = true

structure DecObsProps (obs : u64 → u64) : Prop
    extends ObsTableProps (fun r => obs (seed64 r)) where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)

def obsTable : Vector u64 64 := sorry
def dualRows : Vector u64 64 := sorry
def u62Cert : u64 := sorry
def u65Cert : u64 := sorry
def obsVHi : u64 := sorry
def obsDualPiv (j : Fin 64) : u64 := sorry
def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  := sorry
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
lemma decorationObs_xor16_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    ((decorationObs 1 0 w).getLsbD j ^^ (16#64 : u64).getLsbD j) = w.getLsbD j := sorry
lemma mask16_getLsbD : ∀ j : Fin 5, (16#64 : u64).getLsbD j.val = decide (j.val = 4) := sorry
lemma decorationObs_low_lt4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := sorry
lemma decorationObs_low_eq4 (w : u64) :
    (decorationObs 1 0 w).getLsbD 4 = !(w.getLsbD 4) := sorry
def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  := sorry
lemma exists_of_getLsbD_orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i k : ℕ) (h : (orMaskAux tbl p f k).getLsbD i = true) :
    ∃ r : Fin 64, r.val < k ∧ p r tbl[r] = true ∧ (f tbl[r]).getLsbD i = true := sorry
lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := sorry
def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool := sorry
def obsTableCheck (tbl : Vector u64 64) : Bool := sorry
lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := sorry
lemma obs_gf2Dot_ite_right (m a : u64) (b : Bool) :
    gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := sorry
lemma obsLin_swap_step (A B C D E c1 chi h : Bool)
    (ih : (A ^^ (c1 && B) ^^ (chi && C)) = false)
    (hrow : (E ^^ c1 ^^ (chi && h)) = false) :
    ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := sorry
lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux 64 d obsVHi)) = false := sorry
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
namespace DualCert

variable {tbl rows : Vector u64 64} {u62 u65 : u64}

lemma obsLin_key (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (j : Fin 64) :
    ((gf2InnerProduct f.mask (obsDualPiv j) ^^ (u62.getLsbD j.val && f.mask.getLsbD 62)) ^^
      (f.c1 && decide (j.val = 63)) ^^ (f.chi && u65.getLsbD j.val)) = false := sorry
lemma obsLin_mask_lo (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (t : Fin 64) (ht : t.val < 62) :
    f.mask.getLsbD t.val =
      ((u62.getLsbD t.val && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD t.val)) := sorry
lemma obsLin_mask_63 (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) :
    f.mask.getLsbD 63 =
      ((u62.getLsbD 62 && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD 62)) := sorry
lemma obsLin_c1 (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) :
    f.c1 = ((u62.getLsbD 63 && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD 63)) := sorry
end DualCert

lemma obsLin_weight_of_lo62 (mask V : u64)
    (hV : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && V.getLsbD t.val))
    (hm : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) :
    7 ≤ weight (fun i : Fin 64 => mask.getLsbD i.val) := sorry
lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hc : DualCert tbl rows u62 u65) (f : ObsAffine) (hcard : f.totalWeight ≤ 6)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := sorry
lemma obsTableCheck_sound {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hcov : obsTableCheck tbl = true) (hdual : DualCert tbl rows u62 u65) :
    ObsTableProps (fun r => tbl[r]) := sorry
lemma obsTableCheck_valid : ObsTableProps (fun r => obsTable[r]) := sorry
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) where
  toObsTableProps := sorry
namespace ObsAffine

lemma eval_seedBit {obs : u64 → u64} (hobs : DecObsProps obs) (k r : Fin 64) :
    (seedBit k).eval obs r = (seed64 r).getLsbD k.val := sorry
lemma eq_of_eval_eq {obs : u64 → u64} (hobs : DecObsProps obs)
    {f g : ObsAffine} (hw : f.maskWeight + g.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.eval obs r = g.eval obs r) : f = g := sorry
lemma eval_obsBit_ne_seedBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ r : Fin 64, (obs (seed64 r)).getLsbD i.val = (seed64 r).getLsbD k.val) : False := sorry
lemma eval_obsBit_ne_xor_seedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ r : Fin 64, (obs (seed64 r)).getLsbD i.val =
      ((seed64 r).getLsbD a.val ^^ (seed64 r).getLsbD m.val)) : False := sorry
lemma eval_ne_xor_highSeedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    {f : ObsAffine} (hw : f.maskWeight ≤ 2) (hchi : f.chi = false) (hmask : f.mask ≠ 0#64)
    {a b : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (h : ∀ r : Fin 64, f.eval obs r = ((seed64 r).getLsbD a.val ^^ (seed64 r).getLsbD b.val)) :
    False := sorry
lemma eval_xor_obsBits_ne_xor_highSeedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (h : ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val)) : False := sorry
end ObsAffine

lemma obs_exists_highZeros_set {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true := sorry
lemma obs_exists_highOnes_clear {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false := sorry
lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := sorry
lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := sorry
lemma obs_and_xor_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j l k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val) =
      w.getLsbD k.val := sorry
def ObsSimple (obs : u64 → u64) (hasConst : Prop) (F : u64 → Bool) : Prop := sorry
lemma ObsSimple.output_eq_four {obs : u64 → u64} {hasConst : Prop} (hobs : DecObsProps obs)
    {k : Fin 64} (hk : 4 ≤ k.val)
    (h : ObsSimple obs hasConst (fun w => w.getLsbD k.val)) :
    k.val = 4 ∧ hasConst := sorry
lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (S : Finset (Fin 64)) {a i : Fin 64} (ha : 4 ≤ a.val)
    (hS : ∀ k ∈ S, 4 ≤ k.val ∧ k ≠ a) (isXor : Bool) (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := sorry
lemma obs_bin_seedBit_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {a m i : Fin 64} (ham : a ≠ m) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False := sorry
lemma gate0_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (U w j)) :
    j ∉ J ∧ ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) := sorry
lemma obs_extra_wire_pair_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {i₀ a b : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    {U : u64 → Bool}
    (h0 : ∀ w : u64, U w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, U w = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, U w = (w.getLsbD b.val ^^ w.getLsbD a.val))) : False := sorry
inductive WireClass where
  | const | obs | guess | mix
  deriving DecidableEq

namespace WireClass

def join : WireClass → WireClass → WireClass
  := sorry
def hasObs : WireClass → Bool
  := sorry
def hasGuess : WireClass → Bool
  := sorry
lemma hasObs_join (a b : WireClass) : (a.join b).hasObs = (a.hasObs || b.hasObs) := sorry
lemma hasGuess_join (a b : WireClass) : (a.join b).hasGuess = (a.hasGuess || b.hasGuess) := sorry
lemma join_comm (a b : WireClass) : a.join b = b.join a := sorry
lemma ext {a b : WireClass} (ho : a.hasObs = b.hasObs) (hg : a.hasGuess = b.hasGuess) :
    a = b := sorry
def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass := sorry
lemma hasObs_ofSupport_eq {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = decide (∃ i ∈ s, i.val < 64) := sorry
lemma hasGuess_ofSupport_eq {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = decide (∃ i ∈ s, 64 ≤ i.val) := sorry
lemma hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := sorry
lemma hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := sorry
lemma ofSupport_empty {D : ℕ} : ofSupport (∅ : Finset (Fin (64 + D))) = .const := sorry
lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := sorry
lemma ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := sorry
end WireClass

lemma finset_biUnion_fin2 {α : Type*} [DecidableEq α] (f : Fin 2 → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ f 1 := sorry
def classInterp : Interpretation gf2Sig WireClass
  := sorry
def inputClass {D : ℕ} (i : Fin (64 + D)) : WireClass := sorry
lemma WireClass.ofSupport_singleton {D : ℕ} (i : Fin (64 + D)) :
    WireClass.ofSupport ({i} : Finset (Fin (64 + D))) = inputClass i := sorry
def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass := sorry
def ofSupportHom (D : ℕ) : Homomorphism (supportInterpretation gf2Sig (64 + D)) classInterp where
  map := sorry
lemma wireClass_eq_ofSupport {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireClass c v = WireClass.ofSupport (c.program.wireSupport v) := sorry
lemma wireClass_eq_const_iff {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireClass c v = .const ↔ c.program.wireSupport v = ∅ := sorry
lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := sorry
lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := sorry
def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) := sorry
def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) := sorry
@[simp] lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := sorry
@[simp] lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := sorry
def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) := sorry
def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop := sorry
structure InvWitness (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) where
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

noncomputable def CircuitInverts.witness {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    InvWitness obs rs c := sorry
abbrev InvWitness.env {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (w : u64) :
    Fin (64 + digitWidth rs) → Bool :=
  inputWires rs (obs w) (W.guess w)

abbrev InvWitness.tr {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (v : Wire (64 + digitWidth rs) c.size) : Bool :=
  c.program.trace gf2Interp (W.env w) v

abbrev InvWitness.digit {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (j : Fin (digitWidth rs)) : Bool :=
  digitBits rs (W.guess w) j

lemma InvWitness.tr_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (k : Fin 64) :
    W.tr w (c.outputs k) = w.getLsbD k.val := sorry
lemma InvWitness.tr_obs {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (i : Fin 64) :
    W.tr w (.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val := sorry
lemma InvWitness.tr_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (j : Fin (digitWidth rs)) :
    W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j := sorry
lemma InvWitness.tr_gate_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {k : Fin 64} {r : Fin c.size} (h : c.outputs k = .gate r) (w : u64) :
    W.tr w (.gate r) = w.getLsbD k.val := sorry
lemma InvWitness.digit_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {k : Fin 64} {j : Fin (digitWidth rs)} (h : c.outputs k = .input (Fin.natAdd 64 j))
    (w : u64) : W.digit w j = w.getLsbD k.val := sorry
lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := sorry
lemma inputWires_guess_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod)
    (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd 64 j) = digitBits rs g j := sorry
lemma inputWires_guess_indep_obs (rs : List ℕ) (o o' : u64) (g : Fin rs.prod)
    (i : Fin (64 + digitWidth rs)) (hi : 64 ≤ i.val) :
    inputWires rs o g i = inputWires rs o' g i := sorry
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
    (v : Wire (64 + D) c.size) (he : c.program.wireSupport v = ∅)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := sorry
lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := sorry
lemma S_guess_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .guess, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
      ∃ r ∈ gatesOf c .guess, c.outputs k = .gate r := sorry
lemma S_obs_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .obs, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
      ∃ r ∈ gatesOf c .obs, c.outputs k = .gate r := sorry
lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := sorry
lemma output_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (outputsOf c .obs).card + (outputsOf c .guess).card + (outputsOf c .mix).card = 64 := sorry
lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := sorry
lemma S_mix_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (outputsOf c .mix).card ≤ (gatesOf c .mix).card := sorry
lemma S_guess_is_guess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hG : gatesOf c .guess = ∅) :
    ∀ k ∈ outputsOf c .guess, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j) := sorry
lemma guessInput_cover_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
    (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    T.card ≤ (Finset.univ.filter (fun j : Fin D =>
      ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))).card := sorry
lemma S_guess_covers_guess_inputs_of_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : (outputsOf c .guess).card = D)
    (hSin : ∀ k ∈ outputsOf c .guess, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    ∀ j : Fin D, ∃ m ∈ outputsOf c .guess, c.outputs m = .input (Fin.natAdd 64 j) := sorry
lemma S_guess_covers_guess_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hG : (gatesOf c .guess).card = 0) (hcard : (outputsOf c .guess).card = D) :
    ∀ j : Fin D, ∃ m ∈ outputsOf c .guess, c.outputs m = .input (Fin.natAdd 64 j) := sorry
lemma guessInIndices_card_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hGguess : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := sorry
lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := sorry
lemma high_obs_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ∀ k ∈ (outputsOf c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf c .obs, c.outputs k = Wire.gate r := sorry
lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := sorry
lemma mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : c.size ≤ (outputsOf c .mix).card) :
    ∀ r : Fin c.size, ∃ x ∈ outputsOf c .mix, c.outputs x = Wire.gate r := sorry
lemma S_guess_eval_surjective {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Surjective fun (g : Fin rs.prod) (k : outputsOf c .guess) =>
      c.program.trace gf2Interp (inputWires rs 0#64 g) (c.outputs k.val) := sorry
lemma circuitInverts_basic {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (outputsOf c .guess).card ≤ rs.prod := sorry
lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := sorry
lemma program_trace_gate {σ : Signature} {U : Type*} {n g : ℕ} (p : Program σ n g)
    (I : Interpretation σ U) (x : Fin n → U) (r : Fin g) :
    p.trace I x (Wire.gate r) =
      I (p.lines r).op (fun a => p.trace I x ((p.lines r).wires a)) := sorry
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
lemma gf2_gate_cases {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) = b) ∨
    Nonempty (BinGate p r) := sorry
lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireClass c (.gate r) ≠ .const) :
    Nonempty (BinGate c.program r) := sorry
lemma obsFree_guessWire_false_of_guess_zero {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hpos : 0 < rs.prod) (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅)
    (o : u64) (v : Wire (64 + digitWidth rs) c.size)
    (hv : wireClass c v = .guess) :
    c.program.trace gf2Interp (inputWires rs o ⟨0, hpos⟩) v = false := sorry
lemma S_guess_clear_forces_guess_zero {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinv : CircuitInverts obs rs c) (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅) :
    ∀ w : u64, (∀ k ∈ outputsOf c .guess, w.getLsbD k.val = false) →
      (W.guess w).val = 0 ∧
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧
      (∀ v : Wire (64 + digitWidth rs) c.size,
        wireClass c v = .guess → W.tr w v = false) := sorry
lemma guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : (wireClass c (Wire.gate r)).hasGuess = false) :
    (c.program.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ G : BinGate c.program r,
      ((∃ i : Fin 64, G.lhs = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, G.lhs = Wire.gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) ∧
      ((∃ i : Fin 64, G.rhs = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, G.rhs = Wire.gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) := sorry
inductive ObsAtom (hasConst : Prop) where
  | affine (f : ObsAffine) (hw : f.maskWeight ≤ 2) (hchi : f.chi = false)
      (hc : f.c1 = true → hasConst)
  | and (i j : Fin 64)

def ObsAtom.MatchesOn {hasConst : Prop} (obs : u64 → u64) (F : u64 → Bool) :
    ObsAtom hasConst → Prop
  := sorry
lemma guessFree_cone_atom {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r s : Fin c.size)
    (hs : s ∈ (gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r))
    (hsmall : ((gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r)).card ≤ 1) :
    ∃ a : ObsAtom (s ∈ gatesOf c .const), a.MatchesOn obs (fun w => W.tr w (.gate s)) := sorry
lemma obsGate_obsSimple_of_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r : Fin c.size)
    (hr : r ∈ gatesOf c .obs)
    (hsmall : ((gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < r)).card ≤ 1) :
    ObsSimple obs (∃ s ∈ gatesOf c .const, s < r) (fun w => W.tr w (.gate r)) := sorry
lemma obsCone_card_le_one_of_lt_three {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hr : r ∈ gatesOf c .obs) (hlt : (gatesOf c .const).card + (gatesOf c .obs).card < 3) :
    ((gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < r)).card ≤ 1 := sorry
lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := sorry
abbrev Gate1MixedShape {D s : ℕ} (r₀ : Fin s) (u u' : Wire (64 + D) s) : Prop :=
  (u = .gate r₀ ∧ u' = .gate r₀) ∨
  (∃ i : Fin 64, u = .gate r₀ ∧ u' = .input (Fin.castAdd D i)) ∨
  (∃ j : Fin D, u = .gate r₀ ∧ u' = .input (Fin.natAdd 64 j)) ∨
  (∃ (i : Fin 64) (j : Fin D),
    u = .input (Fin.castAdd D i) ∧ u' = .input (Fin.natAdd 64 j))

lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := sorry
lemma gate1_extra_wire {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {J : Finset (Fin (digitWidth rs))}
    {r₀ r₁ : Fin c.size} {a b : Fin 64} (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hoa : c.outputs a = .gate r₀) (hob : c.outputs b = .gate r₁)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (G : BinGate c.program r₁) (hshape : Gate1MixedShape r₀ G.lhs G.rhs) :
    ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := sorry
lemma gate1_covered_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {r₀ r₁ : Fin c.size} {a : Fin 64} (ha : 4 ≤ a.val)
    (hoa : c.outputs a = .gate r₁)
    (hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    {isXor₀ : Bool} {i₀ : Fin 64} {j₀ : Fin (digitWidth rs)}
    (hg0 : ∀ w : u64, W.tr w (.gate r₀) = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀))
    (G : BinGate c.program r₁) (hshape : Gate1MixedShape r₀ G.lhs G.rhs) :
    False := sorry
lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hr₀ : r₀ ∈ gatesOf c .mix) (hmin : ∀ r ∈ gatesOf c .mix, r₀ ≤ r) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := sorry
lemma obsGate_size1_ne_xor_highSeedBits {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {r' : Fin c.size} (hr'O : r' ∈ gatesOf c .obs)
    (hGo : (gatesOf c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, W.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := sorry
lemma obsInput_output_lt_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} {i : Fin (64 + digitWidth rs)}
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4 := sorry
lemma obsGates_three_high_card_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) :
    ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card ≤ 1 := sorry
inductive Regime (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop where
  | covered
      (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
      (hcount : (outputsOf c .obs).card + (outputsOf c .mix).card = 6)
      (hobsHigh : ∀ k ∈ outputsOf c .obs, 4 ≤ k.val → k.val = 4 ∧ 1 ≤ (gatesOf c .const).card)
  | oneSlack
      (hprod : rs.prod ≤ 2 ^ ((outputsOf c .guess).card + 1))
      (hobsSet : outputsOf c .obs = lowBits 4)
      (hmix : (outputsOf c .mix).card = 3)

lemma classify_circuit {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hle : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧ Regime rs c := sorry
lemma earliestMixedOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hGobs : (gatesOf c .obs).card ≤ 1)
    (hGobsGg : (gatesOf c .obs).card = 1 → (gatesOf c .guess).card = 0)
    (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅)
    (hlowPair : ∀ a m : Fin 64, a ∉ outputsOf c .obs → m ∉ outputsOf c .obs → a ≠ m → 4 ≤ a.val ∨ 4 ≤ m.val)
    (hge4 : 1 ≤ (gatesOf c .obs).card + (gatesOf c .guess).card → ∀ k : Fin 64, k ∉ outputsOf c .obs → 4 ≤ k.val)
    {r₀ : Fin c.size} (hleast : r₀ ∈ gatesOf c .mix ∧ ∀ r ∈ gatesOf c .mix, r₀ ≤ r)
    {a : Fin 64} (ha : c.outputs a = .gate r₀) : False := sorry
lemma covered_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hcount : (outputsOf c .obs).card + (outputsOf c .mix).card = 6)
    (hobsHigh : ∀ k ∈ outputsOf c .obs, 4 ≤ k.val → k.val = 4 ∧ 1 ≤ (gatesOf c .const).card) : False := sorry
lemma oneSlack_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod ≤ 2 ^ ((outputsOf c .guess).card + 1))
    (hobsSet : outputsOf c .obs = lowBits 4)
    (hmixCard : (outputsOf c .mix).card = 3) : False := sorry
public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := sorry

