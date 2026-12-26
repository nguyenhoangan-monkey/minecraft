module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Init.Data.Vector.Lemmas

open Cslib.Circuits

def boolBin (isXor x y : Bool) : Bool := if isXor then (x ^^ y) else (x && y)
@[simp] lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := sorry
@[simp] lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := sorry
lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := sorry
lemma bool_eq_xor_of_xor3_false {a b c : Bool}
    (h : ((a ^^ b) ^^ c) = false) : a = (b ^^ c) := sorry
lemma bool_xor_eq_right {a b c : Bool} (h : a = (b ^^ c)) : c = (a ^^ b) := sorry
lemma bool_xor_eq_left {a b c : Bool} (h : a = (b ^^ c)) : b = (a ^^ c) := sorry
lemma bool_xor_eq_xor_iff {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (b ^^ d) = (a ^^ c) := sorry
lemma bool_xor_cancel_left {a b c : Bool} (h : (a ^^ b) = (a ^^ c)) : b = c := sorry
lemma bool_xor_swap_mid {a b c d : Bool} (h : a = ((b ^^ c) ^^ d)) :
    (b ^^ d) = (a ^^ c) := sorry
lemma ofNat_getLsbD_false_of_lt_two_pow {w n k e : ℕ} (hn : n < 2 ^ e) (hk : e ≤ k) :
    (BitVec.ofNat w n).getLsbD k = false := sorry
lemma ofNat_two_pow_add_getLsbD_true {w n e : ℕ} (he : e < w) (hn : n < 2 ^ e) :
    (BitVec.ofNat w (2 ^ e + n)).getLsbD e = true := sorry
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
lemma mem_fin64_lt4_iff (k : Fin 64) :
    k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) ↔ k.val < 4 := sorry
lemma mem_fin64_lt5_iff (k : Fin 64) :
    k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := sorry
lemma card_fin64_lt4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := sorry
lemma card_fin64_lt5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := sorry
lemma ge_four_of_notMem_lt4 {k : Fin 64} (hk : k ∉ ({0, 1, 2, 3} : Finset (Fin 64))) :
    4 ≤ k.val := sorry
lemma ge_five_of_notMem_lt5 {k : Fin 64} (hk : k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64))) :
    5 ≤ k.val := sorry
lemma eq_of_two_notMem_of_card_le {D : ℕ} {J : Finset (Fin D)} {α₀ α₁ : Fin D}
    (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J) (hD : D ≤ J.card + 1) : α₀ = α₁ := sorry
def obsMask (L : List (Fin 64)) : u64 := sorry
lemma obsMask_nil : obsMask [] = 0#64 := sorry
lemma obsMask_cons (i : Fin 64) (L : List (Fin 64)) :
    obsMask (i :: L) = BitVec.twoPow 64 i.val ^^^ obsMask L := sorry
lemma gf2Dot_obsMask (L : List (Fin 64)) (b : Bool) (v : u64) :
    (gf2InnerProduct (obsMask L) v ^^ b) =
      L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := sorry
lemma obsMask_weight_le (L : List (Fin 64)) :
    (Finset.univ.filter (fun t : Fin 64 => (obsMask L).getLsbD t.val = true)).card ≤
      L.length := sorry
inductive Gate1Arg (D : ℕ) where
  | gate0
  | obs (i : Fin 64)
  | guess (j : Fin D)

def Gate1Arg.eval {D : ℕ} (g0 : u64 → Bool) (obs : u64 → u64) (U : u64 → Fin D → Bool)
    (w : u64) : Gate1Arg D → Bool
  := sorry
def Gate1Arg.mayUseObs {D : ℕ} : Gate1Arg D → Prop
  := sorry
def Gate1Arg.mayUseGuess {D : ℕ} : Gate1Arg D → Prop
  := sorry
structure Gate1Pair (D : ℕ) where
  arg0 : Gate1Arg D
  arg1 : Gate1Arg D
  obsUse : arg0.mayUseObs ∨ arg1.mayUseObs
  guessUse : arg0.mayUseGuess ∨ arg1.mayUseGuess

lemma Gate1Pair.cases_symm {D : ℕ} (P : Gate1Pair D) {motive : Prop}
    (gg : P.arg0 = .gate0 → P.arg1 = .gate0 → motive)
    (go : ∀ i, (P.arg0 = .gate0 ∧ P.arg1 = .obs i) ∨
               (P.arg0 = .obs i ∧ P.arg1 = .gate0) → motive)
    (gj : ∀ j, (P.arg0 = .gate0 ∧ P.arg1 = .guess j) ∨
               (P.arg0 = .guess j ∧ P.arg1 = .gate0) → motive)
    (oj : ∀ i j, (P.arg0 = .obs i ∧ P.arg1 = .guess j) ∨
                 (P.arg0 = .guess j ∧ P.arg1 = .obs i) → motive) : motive := sorry
lemma two_pow_factor_of_mul_eq {r P M : ℕ} (h : r * P = 2 ^ M) :
    ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M := sorry
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := sorry
lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
      d % 2 ^ c + 1 := sorry
lemma digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
    2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
      ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < Nat.clog 2 r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < r) := sorry
lemma digitBits_trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    (Finset.univ.filter
        (fun e : Fin (digitWidth (r :: rs)) => digitBits (r :: rs) g e = true)).card =
      (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card +
        (Finset.univ.filter
          (fun j : Fin (digitWidth rs) =>
            digitBits rs (Fin.modNat (m := r) g) j = true)).card := sorry
lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
        ≤ rs.prod ∧
      ((Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < digitWidth rs →
        2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < rs.prod) := sorry
lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := sorry
def seed64 (r : Fin 64) : u64 := sorry
lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := sorry
structure DecObsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 (16 + r.val))).getLsbD i.val = false
  ne_w4_B0 : ∀ i : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val ≠ (BitVec.ofNat 64 r.val).getLsbD 4
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true

def obsTable : Vector u64 64 := sorry
def dualRows : Vector u64 64 := sorry
def u62Cert : u64 := sorry
def u65Cert : u64 := sorry
def obsVHi : u64 := sorry
def obsDualPiv (j : Fin 64) : u64 := sorry
def obsRowCombAux (d : u64) : ℕ → List u64 → u64 → u64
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
lemma seed64_of_lt32 (r : Fin 64) (hr : r.val < 32) :
    BitVec.ofNat 64 r.val = seed64 r := sorry
lemma seed64_of_ge32 (r : Fin 64) (hr : 32 ≤ r.val) :
    BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r := sorry
lemma decorationObs_xor16_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    ((decorationObs 1 0 w).getLsbD j ^^ (16#64 : u64).getLsbD j) = w.getLsbD j := sorry
lemma mask16_getLsbD : ∀ j : Fin 5, (16#64 : u64).getLsbD j.val = decide (j.val = 4) := sorry
lemma decorationObs_low_lt4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := sorry
lemma decorationObs_low_eq4 (w : u64) :
    (decorationObs 1 0 w).getLsbD 4 = !(w.getLsbD 4) := sorry
def orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64
  := sorry
lemma exists_of_getLsbD_orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (i : ℕ) (r : ℕ) (xs : List u64)
    (h : (orMaskList p f r xs).getLsbD i = true) :
    ∃ (k : ℕ) (x : u64), xs[k]? = some x ∧ p (r + k) x = true ∧
      (f (r + k) x).getLsbD i = true := sorry
lemma obsTable_toList_length : obsTable.toList.length = 64 := sorry
lemma obsTable_toList_getElem? (k : Fin 64) :
    obsTable.toList[k.val]? = some obsTable[k] := sorry
def obsTableLo32 : List u64 := sorry
lemma obsTableLo32_length : obsTableLo32.length = 32 := sorry
lemma obsTableLo32_getElem? (k : ℕ) (hk : k < 32) :
    obsTableLo32[k]? =
      some obsTable[(⟨k, Nat.lt_of_lt_of_le hk (by decide : (32 : ℕ) ≤ 64)⟩ : Fin 64)] := sorry
lemma exists_of_orMask_eq_allOnes (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (h : orMaskList p f 0 obsTable.toList = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r.val obsTable[r] = true ∧
      (f r.val obsTable[r]).getLsbD i.val = true := sorry
lemma seed64_getLsbD_4 :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := sorry
lemma obsTable_mask_not_imp_hi :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_mask_not_imp_w4 :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_mask_and_B0 :
    ∀ i : Fin 64,
      orMaskList (fun _ x => x.getLsbD i.val) (fun _ x => x)
        0 obsTableLo32 = BitVec.allOnes 64 := sorry
lemma obsTable_mask_B0_16 :
    orMaskList (fun r _ => decide (r < 16)) (fun _ x => x)
      0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_mask_not_B1_16 :
    orMaskList (fun r _ => decide (32 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_mask_not_B0_hi16 :
    orMaskList (fun r _ => decide (16 ≤ r ∧ r < 32)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_mask_ne_w4_B0 :
    orMaskList (fun r _ => decide (r < 32))
      (fun r x => if 16 ≤ r then ~~~x else x)
      0 obsTable.toList = BitVec.allOnes 64 := sorry
lemma obsTable_not_zero_B0_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD i.val = true := sorry
lemma obsTable_not_one_B1_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 32 ≤ r.val ∧ r.val < 48 ∧
      (obsTable[r]).getLsbD i.val = false := sorry
lemma obsTable_not_one_B0_hi16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 16 ≤ r.val ∧ r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = false := sorry
lemma obsTable_ne_w4_B0 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val ≠ (seed64 r).getLsbD 4 := sorry
lemma obsTable_pair_not_imp_hi :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
        (obsTable[r]).getLsbD i.val = false := sorry
lemma obsTable_pair_not_imp_w4 :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
        (obsTable[r]).getLsbD i.val = false := sorry
lemma exists_of_orMaskLo32_eq_allOnes (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (h : orMaskList p f 0 obsTableLo32 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, r.val < 32 ∧ p r.val obsTable[r] = true ∧
      (f r.val obsTable[r]).getLsbD i.val = true := sorry
lemma obsTable_pair_and_not_zero_B0 :
    ∀ i j : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = true ∧ (obsTable[r]).getLsbD j.val = true := sorry
lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := sorry
lemma obs_gf2Dot_ite_right (m a : u64) (b : Bool) :
    gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := sorry
lemma obsDual_rowComb :
    ∀ j : Fin 64, obsRowCombAux dualRows[j] 0 obsTable.toList 0#64 =
      obsDualPiv j ^^^ (if u62Cert.getLsbD j.val then BitVec.twoPow 64 62 else 0#64) := sorry
lemma obsDual_allOnes :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) := sorry
lemma obsDual_vHi :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] obsVHi = u65Cert.getLsbD j.val := sorry
lemma obsDualPiv_62 : obsDualPiv 62 = BitVec.twoPow 64 63 := sorry
lemma obsDualPiv_63 : obsDualPiv 63 = 0#64 := sorry
lemma weight_lo62_of_witness (v : u64) (t : Finset (Fin 64)) (hcard : t.card = 7)
    (h : ∀ x ∈ t, x.val < 62 ∧ v.getLsbD x.val = true) :
    7 ≤ (Finset.univ.filter (fun x : Fin 64 => x.val < 62 ∧ v.getLsbD x.val = true)).card := sorry
lemma u65Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u65Cert.getLsbD t.val = true)).card := sorry
lemma u62Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u62Cert.getLsbD t.val = true)).card := sorry
lemma u62_xor_u65_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 =>
      t.val < 62 ∧ (u62Cert ^^^ u65Cert).getLsbD t.val = true)).card := sorry
lemma obsLin_swap_step (A B C D E c1 chi h : Bool)
    (ih : (A ^^ (c1 && B) ^^ (chi && C)) = false)
    (hrow : (E ^^ c1 ^^ (chi && h)) = false) :
    ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := sorry
lemma obsLin_swap_list (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (d : u64) :
    ∀ (r : ℕ) (xs : List u64) (acc : u64),
      r + xs.length = 64 →
      xs = obsTable.toList.drop r →
      (gf2InnerProduct mask acc ^^ (c1 && gf2DotAux r d (BitVec.allOnes 64)) ^^
        (chi && gf2DotAux r d obsVHi)) = false →
      (gf2InnerProduct mask (obsRowCombAux d r xs acc) ^^
        (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
        (chi && gf2DotAux 64 d obsVHi)) = false := sorry
lemma obsLin_swap (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (d : u64) :
    (gf2InnerProduct mask (obsRowCombAux d 0 obsTable.toList 0#64) ^^
      (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
      (chi && gf2DotAux 64 d obsVHi)) = false := sorry
lemma obsLin_key (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (j : Fin 64) :
    ((gf2InnerProduct mask (obsDualPiv j) ^^ (u62Cert.getLsbD j.val && mask.getLsbD 62)) ^^
      (c1 && decide (j.val = 63)) ^^ (chi && u65Cert.getLsbD j.val)) = false := sorry
lemma obsLin_mask_lo (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (t : Fin 64) (ht : t.val < 62) :
    mask.getLsbD t.val =
      ((u62Cert.getLsbD t.val && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD t.val)) := sorry
lemma obsLin_mask_63 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask.getLsbD 63 =
      ((u62Cert.getLsbD 62 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 62)) := sorry
lemma obsLin_c1 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    c1 = ((u62Cert.getLsbD 63 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 63)) := sorry
lemma obsLin_weight_of_lo62 (mask V : u64)
    (hV : 7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ V.getLsbD t.val = true)).card)
    (hm : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) :
    7 ≤ (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card := sorry
lemma obsTable_lin_indep (mask : u64) (c1 chi : Bool)
    (hcard :
      (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
        c1.toNat + chi.toNat ≤ 6)
    (h : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask = 0 ∧ c1 = false ∧ chi = false := sorry
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) := sorry
lemma obs_exists_highZeros_set {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true := sorry
lemma obs_exists_highOnes_clear {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false := sorry
lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := sorry
lemma obs_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i p : Fin 64) (hp : 4 ≤ p.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val := sorry
lemma obs_ne_xor_low_high {obs : u64 → u64} (hobs : DecObsProps obs)
    (i l h : Fin 64) (hl : l.val < 4) (hh : 4 ≤ h.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD l.val ^^ w.getLsbD h.val) := sorry
lemma obs_xor_ne_bits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val) := sorry
lemma obs_pair_xor_ne_w4_hi {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ p q : Fin 64) (hp4 : p.val = 4) (hq5 : 5 ≤ q.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD p.val ^^ w.getLsbD q.val) := sorry
lemma obs_pair_xor_ne_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := sorry
lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := sorry
lemma obs_and_xor_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j l k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val) =
      w.getLsbD k.val := sorry
lemma obs_affine_ne_bit {obs : u64 → u64} (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
    k.val = 4 ∧ b = true := sorry
lemma atom_obs_affine {obs : u64 → u64} (hobs : DecObsProps obs) (A : u64 → Bool)
    (hA : (∃ i : Fin 64, ∀ w : u64, A w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A w = b) :
    ∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 1 ∧
      ∀ w : u64, A w = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b := sorry
lemma obs_affine_xor (obs : u64 → u64)
    (L₀ L₁ : List (Fin 64)) (b₀ b₁ : Bool) (h₀ : L₀.length ≤ 1) (h₁ : L₁.length ≤ 1) :
    (L₀ ++ L₁).length ≤ 2 ∧
      ∀ w : u64,
        ((L₀.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₀) ^^
          (L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₁)) =
        (L₀ ++ L₁).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b₀ ^^ b₁) := sorry
lemma gf2Gate_atoms_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (k : Fin 64) (hk : 5 ≤ k.val) (op : Gf2Op) (A : Fin (gf2Sig.Arity op) → u64 → Bool)
    (hA : ∀ a, (∃ i : Fin 64, ∀ w : u64, A a w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b)
    (h : ∀ w : u64, gf2Interp op (fun a => A a w) = w.getLsbD k.val) : False := sorry
lemma highBit_ne_bin_obs_or_w4 {obs : u64 → u64} (hobs : DecObsProps obs)
    {b m : Fin 64} (hb : 5 ≤ b.val) (hmb : m ≠ b)
    (isXor : Bool) (Y : u64 → Bool)
    (hY : (∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨
      ∀ w : u64, Y w = w.getLsbD 4) :
    ¬ ∀ w : u64, w.getLsbD b.val = boolBin isXor (w.getLsbD m.val) (Y w) := sorry
lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (S : Finset (Fin 64)) {a i : Fin 64} (ha : 4 ≤ a.val)
    (hS : ∀ k ∈ S, 4 ≤ k.val ∧ k ≠ a) (isXor : Bool) (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := sorry
lemma gate0_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (U w j)) :
    j ∉ J ∧ ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) := sorry
lemma gate1_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a b : Fin 64}
    (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (P : Gate1Pair D)
    (hval : ∀ w : u64, w.getLsbD b.val =
      boolBin isXor (P.arg0.eval (fun w => w.getLsbD a.val) obs U w)
        (P.arg1.eval (fun w => w.getLsbD a.val) obs U w)) :
    ∃ α₁ : Fin D, α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := sorry
lemma obs_extra_wire_pair_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {a b i₀ : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (u : u64 → Bool)
    (h0 : ∀ w : u64, u w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, u w = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, u w = (w.getLsbD b.val ^^ w.getLsbD a.val))) : False := sorry
lemma gate1_covered_and_impossible {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D) (d d' : Gate1Arg D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (d.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w &&
       d'.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w)) :
    False := sorry
lemma gate1_covered_xor_impossible {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D) (P : Gate1Pair D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (P.arg0.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w ^^
       P.arg1.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w)) :
    False := sorry
abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) := sorry
def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) := sorry
def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) := sorry
def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) := sorry
def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) := sorry
def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) := sorry
def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) := sorry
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
lemma inputIndex_obs_or_guess {D : ℕ} (ι : Fin (64 + D)) :
    (∃ i : Fin 64, ι = Fin.castAdd D i) ∨
      ∃ j : Fin D, ι = Fin.natAdd 64 j := sorry
lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : ¬ wireUsesObs c v)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := sorry
lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (he : c.program.wireSupport v = ∅)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := sorry
lemma wireUsesObs_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesObs c (Wire.input idx) ↔ idx.val < 64 := sorry
lemma wireUsesGuess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesGuess c (Wire.input idx) ↔ 64 ≤ idx.val := sorry
lemma not_wireUsesGuess_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    ¬ wireUsesGuess c (.input (Fin.castAdd D i)) := sorry
lemma not_wireUsesObs_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    ¬ wireUsesObs c (.input (Fin.natAdd 64 j)) := sorry
lemma wireUsesGuess_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireUsesGuess c (.input (Fin.natAdd 64 j)) := sorry
lemma wireUsesObs_empty_false {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v : Wire (64 + D) c.size} (he : c.program.wireSupport v = ∅)
    (h : wireUsesObs c v) : False := sorry
lemma wireUsesGuess_empty_false {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v : Wire (64 + D) c.size} (he : c.program.wireSupport v = ∅)
    (h : wireUsesGuess c v) : False := sorry
lemma wireUsesObs_union_iff {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v u u' : Wire (64 + D) c.size}
    (hsupp : c.program.wireSupport v = c.program.wireSupport u ∪ c.program.wireSupport u') :
    wireUsesObs c v ↔ wireUsesObs c u ∨ wireUsesObs c u' := sorry
lemma wireUsesGuess_union_iff {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v u u' : Wire (64 + D) c.size}
    (hsupp : c.program.wireSupport v = c.program.wireSupport u ∪ c.program.wireSupport u') :
    wireUsesGuess c v ↔ wireUsesGuess c u ∨ wireUsesGuess c u' := sorry
lemma mem_G_const {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_const c ↔ ¬ wireUsesObs c (.gate r) ∧ ¬ wireUsesGuess c (.gate r) := sorry
lemma mem_G_obs {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_obs c ↔ wireUsesObs c (.gate r) ∧ ¬ wireUsesGuess c (.gate r) := sorry
lemma mem_G_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_guess c ↔ ¬ wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r) := sorry
lemma mem_G_mix {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_mix c ↔ wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r) := sorry
lemma mem_S_obs {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_obs c ↔ wireUsesObs c (c.outputs k) ∧ ¬ wireUsesGuess c (c.outputs k) := sorry
lemma mem_S_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_guess c ↔ ¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) := sorry
lemma mem_S_mix {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_mix c ↔ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) := sorry
lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r := sorry
lemma S_guess_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
      ∃ r ∈ G_guess c, c.outputs k = .gate r := sorry
lemma S_obs_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
      ∃ r ∈ G_obs c, c.outputs k = .gate r := sorry
lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := sorry
lemma output_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := sorry
lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ G_mix c) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (S_mix c).card + R.card ≤ (G_mix c).card := sorry
lemma S_mix_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (S_mix c).card ≤ (G_mix c).card := sorry
lemma S_guess_is_guess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hG : G_guess c = ∅) :
    ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j) := sorry
lemma guessInput_cover_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
    (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    T.card ≤ (Finset.univ.filter (fun j : Fin D =>
      ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))).card := sorry
lemma S_guess_covers_guess_inputs_of_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : (S_guess c).card = D)
    (hSin : ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = .input (Fin.natAdd 64 j) := sorry
lemma S_guess_covers_guess_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hG : (G_guess c).card = 0) (hcard : (S_guess c).card = D) :
    ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = .input (Fin.natAdd 64 j) := sorry
lemma guessInIndices_card_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hGguess : (G_guess c).card = 0) :
    (guessInIndices c).card = (S_guess c).card := sorry
lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := sorry
lemma high_obs_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Wire.gate r := sorry
lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card := sorry
lemma mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : c.size ≤ (S_mix c).card) :
    ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = Wire.gate r := sorry
lemma circuitInverts_basic {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod := sorry
lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := sorry
lemma program_trace_gate {n g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool) (r : Fin g) :
    p.trace gf2Interp x (Wire.gate r) =
      gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a)) := sorry
lemma program_wireSupport_gate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) := sorry
lemma gf2_gate_cases {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire n g),
      (∀ k : Fin g, v = Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (p.trace gf2Interp x v) (p.trace gf2Interp x v') := sorry
lemma gf2_gate_nonempty_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)) :
    ∃ (isXor : Bool) (v v' : Wire (64 + D) c.size),
      (∀ k : Fin c.size, v = Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin c.size, v' = Wire.gate k → k.val < r.val) ∧
      c.program.wireSupport (Wire.gate r) =
        c.program.wireSupport v ∪ c.program.wireSupport v' ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v') := sorry
lemma gate_op_const_of_zero_no_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr0 : r.val = 0) (hr : r ∈ G_const c) :
    ∃ b : Bool, (c.program.lines r).op = Gf2Op.const b := sorry
lemma guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Wire.gate r)) :
    (c.program.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire (64 + D) c.size),
      (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v')) ∧
      ((∃ i : Fin 64, v = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) ∧
      ((∃ i : Fin 64, v' = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v' = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) := sorry
lemma guessFree_cone_atom {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r s : Fin c.size)
    (hs : s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1) :
    (s ∈ G_const c ∧ ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) = b) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) ^^ x (Fin.castAdd D j))) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) && x (Fin.castAdd D j))) := sorry
def SmallObsConeShape {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size) : Prop := sorry
lemma obsGate_small_cone_xor_input_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r s : Fin c.size} (hsF : s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1) (l : Fin 64)
    (htr : ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate r) =
        (x (Fin.castAdd D l) ^^ c.program.trace gf2Interp x (.gate s))) :
    SmallObsConeShape c r := sorry
lemma obsGate_small_cone_and {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1)
    {v v' : Wire (64 + D) c.size}
    (hv : (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
      ∃ s : Fin c.size, v = .gate s ∧ s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hv' : (∃ i : Fin 64, v' = .input (Fin.castAdd D i)) ∨
      ∃ s : Fin c.size, v' = .gate s ∧ s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (htr : ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r) =
      (c.program.trace gf2Interp x v && c.program.trace gf2Interp x v')) :
    SmallObsConeShape c r := sorry
lemma obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    SmallObsConeShape c r := sorry
lemma obsCone_card_le_one_of_lt_three {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hr : r ∈ G_obs c) (hlt : (G_const c).card + (G_obs c).card < 3) :
    ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1 := sorry
lemma w4ConstGate_arg_atoms {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (r : Fin c.size) (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b)
    (a : Fin (gf2Sig.Arity (c.program.lines r).op)) :
    (∃ i : Fin 64, ∀ w : u64, W.tr w ((c.program.lines r).wires a) = (obs w).getLsbD i.val) ∨
    (∀ w : u64, W.tr w ((c.program.lines r).wires a) = w.getLsbD 4) ∨
    ∃ b : Bool, ∀ w : u64, W.tr w ((c.program.lines r).wires a) = b := sorry
lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ G_mix c) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := sorry
def Gate1Arg.toWire {D s : ℕ} (r₀ : Fin s) : Gate1Arg D → Wire (64 + D) s
  := sorry
structure Gate1Decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r₀ r₁ : Fin c.size) where
  isXor : Bool
  pair : Gate1Pair D
  trace_eq : ∀ x : Fin (64 + D) → Bool,
    c.program.trace gf2Interp x (.gate r₁) =
      boolBin isXor
        (c.program.trace gf2Interp x (pair.arg0.toWire r₀))
        (c.program.trace gf2Interp x (pair.arg1.toWire r₀))

lemma Gate1Arg.trace_eq_eval {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r₀ : Fin c.size)
    (g0 : u64 → Bool) (hg0 : ∀ w : u64, W.tr w (.gate r₀) = g0 w)
    (d : Gate1Arg (digitWidth rs)) (w : u64) :
    W.tr w (d.toWire r₀) = d.eval g0 obs W.digit w := sorry
lemma Gate1Decomp.eval_eq {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {r₀ r₁ : Fin c.size}
    (decomp : Gate1Decomp c r₀ r₁) (g0 : u64 → Bool) (hg0 : ∀ w : u64, W.tr w (.gate r₀) = g0 w)
    (w : u64) :
    W.tr w (.gate r₁) =
      boolBin decomp.isXor (decomp.pair.arg0.eval g0 obs W.digit w)
        (decomp.pair.arg1.eval g0 obs W.digit w) := sorry
lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ G_mix c) :
    Nonempty (Gate1Decomp c r₀ r₁) := sorry
lemma regimeA_arg_classify {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {rm ro : Fin c.size} (hGg : G_guess c = ∅) (hGm : G_mix c = {rm}) (hGo : G_obs c = {ro})
    (u : Wire (64 + D) c.size) (hu : ∀ j : Fin c.size, u = .gate j → j.val < rm.val) :
    (¬ wireUsesObs c u ∧ ∃ j : Fin D, u = .input (Fin.natAdd 64 j)) ∨
    (¬ wireUsesGuess c u ∧ (wireUsesObs c u →
      (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨ u = .gate ro)) := sorry
lemma earliestMixGate_arg_split {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hr₀O : wireUsesObs c (.gate r₀))
    (hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (.gate k))
    (isXor : Bool) {u u' : Wire (64 + D) c.size}
    (hu : ∀ k : Fin c.size, u = .gate k → k.val < r₀.val)
    (hu' : ∀ k : Fin c.size, u' = .gate k → k.val < r₀.val)
    (hsupp : c.program.wireSupport (.gate r₀) =
      c.program.wireSupport u ∪ c.program.wireSupport u')
    (htr : ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
      boolBin isXor (c.program.trace gf2Interp x u) (c.program.trace gf2Interp x u'))
    (huG : wireUsesGuess c u) :
    ∃ (j : Fin D) (Y : Wire (64 + D) c.size),
      ((∃ i : Fin 64, Y = .input (Fin.castAdd D i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = .gate r') ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor (x (Fin.natAdd 64 j)) (c.program.trace gf2Interp x Y) := sorry
lemma earliestMixGate_shape_noGuessGate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hGg : G_guess c = ∅) (hr₀ : r₀ ∈ G_mix c)
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) :
    ∃ (isXor : Bool) (j : Fin D) (Y : Wire (64 + D) c.size),
      ((∃ i : Fin 64, Y = .input (Fin.castAdd D i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = .gate r') ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor (x (Fin.natAdd 64 j)) (c.program.trace gf2Interp x Y) := sorry
lemma obsGate_before_earliestMix_val_zero {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r' r₀ : Fin c.size} (hGc : G_const c = ∅) (hGg : G_guess c = ∅)
    (hGo : (G_obs c).card = 1) (hr'O : r' ∈ G_obs c) (hr'lt : r' < r₀)
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) : r'.val = 0 := sorry
lemma obsGate_zero_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r' : Fin c.size} (hr'0 : r'.val = 0) (hr'O : r' ∈ G_obs c) :
    ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate r') =
        boolBin isXor (x (Fin.castAdd D p)) (x (Fin.castAdd D q)) := sorry
lemma unique_guessGate_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) {γ : Fin c.size}
    (hGc : G_const c = ∅) (hGg : G_guess c = {γ}) :
    ∃ (isXor : Bool) (p q : Fin D), ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate γ) =
        boolBin isXor (x (Fin.natAdd 64 p)) (x (Fin.natAdd 64 q)) := sorry
lemma oneGuessGate_zero_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    {γ : Fin c.size} (hGg : G_guess c = {γ}) {k₀ : Fin 64} (hk₀ : c.outputs k₀ = .gate γ)
    (isXor : Bool) (p q : Fin (digitWidth rs))
    (hγval : ∀ w : u64, W.tr w (.gate γ) = boolBin isXor (W.digit w p) (W.digit w q)) :
    ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧ W.tr w (.gate γ) = false := sorry
lemma oneGuessGate_zero_on_S_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    {γ : Fin c.size} (hGg : G_guess c = {γ})
    (isXor : Bool) (p q : Fin (digitWidth rs))
    (hγval : ∀ w : u64, W.tr w (.gate γ) = boolBin isXor (W.digit w p) (W.digit w q)) :
    ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧ W.tr w (.gate γ) = false := sorry
lemma earliestMixGate_arg_of_oneGuessGate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {γ r₀ : Fin c.size} (hGc : G_const c = ∅) (hGo : G_obs c = ∅) (hGg : G_guess c = {γ})
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) (u : Wire (64 + D) c.size)
    (hu : ∀ k : Fin c.size, u = .gate k → k.val < r₀.val) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    (¬ wireUsesObs c u ∧ (u = .gate γ ∨ ∃ j : Fin D, u = .input (Fin.natAdd 64 j))) := sorry
lemma obsInput_output_lt_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} {i : Fin (64 + digitWidth rs)}
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4 := sorry
lemma obsGate_cone_output_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 4 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = .gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r := sorry
lemma obsGate_after_w4_not_high {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 5 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = Wire.gate r) (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False := sorry
lemma obsGates_three_high_card_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 := sorry
lemma obsOnly_gate_bounds {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hle : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3)) := sorry
lemma card58_regimeA_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False := sorry
lemma card58_firstMixedOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsize : c.size ≤ 3) (hGguess : (G_guess c).card = 0)
    {r₀ : Fin c.size} (hleast : r₀ ∈ G_mix c ∧ ∀ r ∈ G_mix c, r₀ ≤ r)
    {a : Fin 64} (ha : c.outputs a = .gate r₀) : False := sorry
lemma card58_secondGateOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGmix : G_mix c = Finset.univ) (h1 : 1 < c.size)
    {a : Fin 64} (ha : c.outputs a = .gate ⟨1, h1⟩) : False := sorry
lemma card58_oneGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsize : c.size ≤ 3) (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False := sorry
lemma mixed_regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hw : digitWidth rs = 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg :
      (S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
      (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card)) :
    False := sorry
lemma mixed_allThree_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hprod : rs.prod ≤ 2 ^ ((S_guess c).card + 1)) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 3) : False := sorry
public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := sorry
