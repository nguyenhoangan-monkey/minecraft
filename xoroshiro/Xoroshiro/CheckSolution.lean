module

import Std.Tactic.BVDecide

public import Xoroshiro.PseudoGravity
public import Xoroshiro.WorldToDecoration

@[inline] def carryVec (x y : W) : W :=
  (((0#1 ++ x) + (0#1 ++ y)) ^^^ (0#1 ++ x) ^^^ (0#1 ++ y)).extractLsb' 1 64

structure Trace where
  l : W
  h : W
  a : W
  s : W
  b : W
  ω : W
  L : W
  H : W
  A : W
  S : W
  B : W
  Ω : W

def mkTrace (l h : W) : Trace :=
  let s  := l + h
  let a  := carryVec l h
  let r  := rotl s 17
  let ω  := r + l
  let b  := carryVec r l
  let t  := h ^^^ l
  let L  := rotl l 49 ^^^ t ^^^ (t <<< 21)
  let H  := rotl t 28
  let S  := L + H
  let A  := carryVec L H
  let r' := rotl S 17
  let Ω  := r' + L
  let B  := carryVec r' L
  { l, h, a, s, b, ω, L, H, A, S, B, Ω }

def mkLinTrace (l h a b A B : W) : Trace :=
  let s := l ^^^ h ^^^ (a <<< 1)
  let ω := rotl s 17 ^^^ l ^^^ (b <<< 1)
  let t := h ^^^ l
  let L := rotl l 49 ^^^ t ^^^ (t <<< 21)
  let H := rotl t 28
  let S := L ^^^ H ^^^ (A <<< 1)
  let Ω := rotl S 17 ^^^ L ^^^ (B <<< 1)
  { l, h, a, s, b, ω, L, H, A, S, B, Ω }

def Trace.eval (tr : Trace) : Reg → Nat → Bool
  | .l, i => tr.l.getLsbD i | .h, i => tr.h.getLsbD i
  | .a, i => tr.a.getLsbD i | .s, i => tr.s.getLsbD i
  | .b, i => tr.b.getLsbD i | .ω, i => tr.ω.getLsbD i
  | .L, i => tr.L.getLsbD i | .H, i => tr.H.getLsbD i
  | .A, i => tr.A.getLsbD i | .S, i => tr.S.getLsbD i
  | .B, i => tr.B.getLsbD i | .Ω, i => tr.Ω.getLsbD i

public def forward (l h : W) : W × W :=
  let tr := mkTrace l h
  (tr.ω, tr.Ω)

public def extractGuess (l h : W) : BitVec nGuess :=
  let tr := mkTrace l h
  (BitVec.ofBoolListLE (guessSpec.map fun rb => tr.eval rb.1 rb.2)).cast (by simp)
-- ---------------------------------------------------------------------------
-- One-time algebraic & carry lemmas (no per-step SAT calls)
-- ---------------------------------------------------------------------------

def xnil : Bool := false
def xcons (a b : Bool) : Bool := a ^^ b

theorem xor_eq_xcons {a b : Bool} (h : xcons a xnil = xcons b xnil) : a = b := by
  simpa [xcons, xnil] using h

theorem xcons_xor (a b c : Bool) : xcons (a ^^ b) c = xcons a (xcons b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xcons_left_comm (a b c : Bool) : xcons a (xcons b c) = xcons b (xcons a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xcons_self (a b : Bool) : xcons a (xcons a b) = b := by
  cases a <;> cases b <;> rfl


theorem rotl_17 (x : W) : rotl x 17 = x.rotateLeft 17 := by simp only [rotl];
theorem rotl_28 (x : W) : rotl x 28 = x.rotateLeft 28 := by simp only [rotl];
theorem rotl_49 (x : W) : rotl x 49 = x.rotateLeft 49 := by simp only [rotl];

theorem add_eq_xor_carry (x y : W) :
    x + y = x ^^^ y ^^^ (carryVec x y <<< 1) := by
  simp only [carryVec]; bv_decide

theorem carryVec_zero (x y : W) :
    (x.getLsbD 0 && y.getLsbD 0) = (carryVec x y).getLsbD 0 := by
  simp only [carryVec]; bv_decide

theorem carryVec_word_rec (x y : W) :
    let c := carryVec x y
    let ci := c <<< 1
    c = ((ci &&& x) ||| ((x &&& y) ||| (ci &&& y))) := by
  simp only [carryVec]; bv_decide

theorem carryVec_succ (x y : W) (i : Nat) (hi : i + 1 < 64) :
    maj ((carryVec x y).getLsbD i) (x.getLsbD (i + 1)) (y.getLsbD (i + 1)) =
      (carryVec x y).getLsbD (i + 1) := by
  have h := congrArg (·.getLsbD (i + 1)) (carryVec_word_rec x y)
  have h1 : ¬ (i + 1 < 1) := by omega
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    hi, h1, decide_true, decide_false, Bool.not_false, Bool.true_and,
    Nat.add_sub_cancel] at h
  simpa only [maj, Bool.or_assoc] using h.symm

theorem mkTrace_eq_lin (l h : W) :
    let tr := mkTrace l h
    tr = mkLinTrace l h tr.a tr.b tr.A tr.B := by
  dsimp only [mkTrace, mkLinTrace]
  have hs := add_eq_xor_carry l h
  have hω : rotl (l + h) 17 + l =
      rotl (l ^^^ h ^^^ (carryVec l h <<< 1)) 17 ^^^ l ^^^
      (carryVec (rotl (l + h) 17) l <<< 1) := by
    rw [add_eq_xor_carry (rotl (l + h) 17) l, ← hs]
  let t := h ^^^ l
  let L := rotl l 49 ^^^ t ^^^ (t <<< 21)
  let H := rotl t 28
  have hS := add_eq_xor_carry L H
  have hΩ : rotl (L + H) 17 + L =
      rotl (L ^^^ H ^^^ (carryVec L H <<< 1)) 17 ^^^ L ^^^
      (carryVec (rotl (L + H) 17) L <<< 1) := by
    rw [add_eq_xor_carry (rotl (L + H) 17) L, ← hS]
  congr 1

theorem extractGuess_getLsbD (l h : W) (k : Nat) (hk : k < nGuess) :
    (extractGuess l h).getLsbD k =
      let rb := guessSpec[k]'hk
      (mkTrace l h).eval rb.1 rb.2 := by
  simp only [extractGuess, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [hk]

theorem bindB_eval {α : Type} (eval : Reg → Nat → Bool)
    {r : Reg} {i : Nat} {a : Bool} {k : Bool → α} {res : α}
    (h : a = eval r i) (hk : k (eval r i) = res) : bindB r i a k = res := by
  rw [bindB, h]; exact hk


theorem maj_eq_of_perm {a b c x y z : Bool}
    (h : (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
         (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
         (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)) :
    maj a b c = maj x y z := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> simp_all [maj]

theorem pack8_eq_extract (x : W) (k0 k1 k2 k3 k4 k5 k6 k7 : Nat)
    (h1 : k1 = k0 + 1 := by rfl) (h2 : k2 = k0 + 2 := by rfl)
    (h3 : k3 = k0 + 3 := by rfl) (h4 : k4 = k0 + 4 := by rfl)
    (h5 : k5 = k0 + 5 := by rfl) (h6 : k6 = k0 + 6 := by rfl)
    (h7 : k7 = k0 + 7 := by rfl) :
    pack8 (x.getLsbD k0) (x.getLsbD k1) (x.getLsbD k2) (x.getLsbD k3)
          (x.getLsbD k4) (x.getLsbD k5) (x.getLsbD k6) (x.getLsbD k7) =
      x.extractLsb' k0 8 := by
  subst h1 h2 h3 h4 h5 h6 h7
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cons]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hi => omega

-- ---------------------------------------------------------------------------
-- Completeness proof
-- ---------------------------------------------------------------------------
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
public theorem reconstruct_eq (l h : W) :
    reconstruct (forward l h).1 (forward l h).2 (extractGuess l h) = (l, h) := by
  let tr := mkTrace l h
  let a₀ := tr.a
  let b₀ := tr.b
  let A₀ := tr.A
  let B₀ := tr.B
  have htr : tr = mkLinTrace l h a₀ b₀ A₀ B₀ := mkTrace_eq_lin l h
  change reconstruct tr.ω tr.Ω (extractGuess l h) = (l, h)
  unfold reconstruct
  repeat (
    refine bindB_eval tr.eval (by
      first
      | (rw [extractGuess_getLsbD _ _ _ (by decide)]; rfl)
      | (rw [htr]
         apply xor_eq_xcons
         simp only [mkLinTrace, Trace.eval, rotl_17, rotl_28, rotl_49,
           BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateLeft,
           Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceLT,
           decide_true, decide_false, Bool.not_true, Bool.not_false,
           Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
           Bool.xor_false, xcons_xor, xcons_left_comm, xcons_self]
         done)
      | (simp only [Trace.eval, tr, mkTrace, rotl_17]
         first
         | (refine Eq.trans ?_ (carryVec_zero _ _)
            simp only [BitVec.getLsbD_rotateLeft, Nat.reduceAdd, Nat.reduceSub,
              Nat.reduceMod, Nat.reduceLT, decide_true, Bool.true_and]
            first | rfl | exact Bool.and_comm _ _)
         | (refine Eq.trans ?_ (carryVec_succ _ _ _ (by decide))
            simp only [BitVec.getLsbD_rotateLeft, Nat.reduceAdd, Nat.reduceSub,
              Nat.reduceMod, Nat.reduceLT, decide_true, Bool.true_and]
            first | rfl | (apply maj_eq_of_perm; simp)))
      | (simp only [Trace.eval, tr, mkTrace, rotl, carryVec, maj]; bv_decide)) ?_)
  with_reducible apply Prod.ext
  all_goals
    have htr_l (i : Nat) : tr.eval .l i = l.getLsbD i := rfl
    have htr_h (i : Nat) : tr.eval .h i = h.getLsbD i := rfl
    simp only [htr_l, htr_h]
    rw [pack8_eq_extract _ 0 1 2 3 4 5 6 7,
        pack8_eq_extract _ 8 9 10 11 12 13 14 15,
        pack8_eq_extract _ 16 17 18 19 20 21 22 23,
        pack8_eq_extract _ 24 25 26 27 28 29 30 31,
        pack8_eq_extract _ 32 33 34 35 36 37 38 39,
        pack8_eq_extract _ 40 41 42 43 44 45 46 47,
        pack8_eq_extract _ 48 49 50 51 52 53 54 55,
        pack8_eq_extract _ 56 57 58 59 60 61 62 63]
    bv_decide

-- ---------------------------------------------------------------------------
-- Equivalence with Xoroshiro.WorldToDecoration
-- ---------------------------------------------------------------------------

public theorem forward_eq_xoroshiro (l h : W) :
    forward l h = «Xoroshiro128++» l h := by
  first
  | rfl
  | (simp only [forward, mkTrace, «Xoroshiro128++», rotl_17, rotl_28, rotl_49]; rfl)
  | (simp only [forward, mkTrace, «Xoroshiro128++», rotl]; bv_decide)

public theorem next64Twice_eq_forward (s) :
    next64Twice s = forward s.lo s.hi := by
  rw [«next64Twice_iff_Xoroshiro128++», forward_eq_xoroshiro]
