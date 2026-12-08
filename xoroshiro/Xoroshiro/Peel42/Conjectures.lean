import Xoroshiro.SATProber
import Xoroshiro.Peel42.Predicates

/-!
## 1.1 Generalized 28-Pair Sweep & Cube Pruning

Existing `of_pair` only eliminates cubes when the *first two* tags `(t₀, t₁)` collide.
Generalizing to any pair among `{t₀, t₁, t₂}` lets any UNSAT opposite-parity pair delete
6 cubes across the cover immediately.
-/

/-- 2-state pair UNSAT predicate (run with a 5–10s SAT timeout per pair).
Note: `{0,4}`, `{2,6}`, `{1,5}`, `{3,7}` are GUARANTEED SAT (they host `(44,1)` witnesses),
so only test the 8 remaining same-parity pairs and 16 opposite-parity pairs. -/

-- **Can't import Peel42.Cubes without crashing**
def Cube42 (t₀ t₁ t₂ : BitVec 3) : Prop :=
  NoTagCollisionsFast 42 peel42 t₀ [t₁, t₂]

def Pair42UNSAT (t₀ t₁ : BitVec 3) : Prop :=
  NoTagCollisionsFast 42 peel42 t₀ [t₁]

theorem cube42_of_pair_01 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₀ t₁) : Cube42 t₀ t₁ t₂ := sorry

theorem cube42_of_pair_02 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₀ t₂) : Cube42 t₀ t₁ t₂ := sorry

theorem cube42_of_pair_12 {t₀ t₁ t₂ : BitVec 3}
    (h : Pair42UNSAT t₁ t₂) : Cube42 t₀ t₁ t₂ := sorry

-- 8 non-44-bit same-parity candidates (each UNSAT eliminates 4 cubes)
theorem pair42_02_unsat? : Pair42UNSAT 0#3 2#3 := sorry
theorem pair42_06_unsat? : Pair42UNSAT 0#3 6#3 := sorry
theorem pair42_24_unsat? : Pair42UNSAT 2#3 4#3 := sorry
theorem pair42_46_unsat? : Pair42UNSAT 4#3 6#3 := sorry
theorem pair42_13_unsat? : Pair42UNSAT 1#3 3#3 := sorry
theorem pair42_17_unsat? : Pair42UNSAT 1#3 7#3 := sorry
theorem pair42_35_unsat? : Pair42UNSAT 3#3 5#3 := sorry
theorem pair42_57_unsat? : Pair42UNSAT 5#3 7#3 := sorry

-- 16 opposite-parity candidates: `Pair42UNSAT e o` for `e ∈ {0,2,4,6}`, `o ∈ {1,3,5,7}`
-- (each UNSAT eliminates 6 cubes via `cube42_of_pair_02` and `cube42_of_pair_12`)
theorem pair42_01_unsat? : Pair42UNSAT 0#3 1#3 := sorry
theorem pair42_07_unsat? : Pair42UNSAT 0#3 7#3 := sorry

/-!
## 1.2 Anchor-Only `Cube42Lean` (Dropping Duplicate `s₁` in `hp21`)

Every `Cube42` goal currently carries `peel42 base u₁ u₂ tLo low`, forcing `bv_decide` to
bitblast a second 64-bit adder `s₁`. Anchoring both `u₁` and `u₂` strictly to `u₀`
eliminates `s₁`.
-/

def Cube42Lean (t₀ t₁ t₂ : BitVec 3) : Prop :=
  ∀ (base : BitVec 22) (v₀ v₁ v₂ : BitVec 19) (tLo low : BitVec 42),
    let u₀ := mkU 42 v₀ t₀
    let u₁ := mkU 42 v₁ t₁
    let u₂ := mkU 42 v₂ t₂
    secondOut (recoverStateFast 42 base u₁ tLo low) =
      secondOut (recoverStateFast 42 base u₀ tLo low) →
    secondOut (recoverStateFast 42 base u₂ tLo low) =
      secondOut (recoverStateFast 42 base u₀ tLo low) →
    peel42 base u₀ u₁ tLo low →
    peel42 base u₀ u₂ tLo low →
    False

theorem cube42_of_lean {t₀ t₁ t₂ : BitVec 3} (h : Cube42Lean t₀ t₁ t₂) :
    Cube42 t₀ t₁ t₂ := sorry

/-!
## 1.3 Low-Cone Projection: Pre-Substituted `d`, Canceled `c_out25`, and Split-`S2` Adder

This replaces the 64-bit circuits with their non-trivial 39/40/17-bit slices, pre-substitutes
`d = base - u` (avoiding duplicate 22-bit subtractors), merges `s2_8_46` and `carry47` into
a single 40-bit adder, cancels `c_out25` mod `2^39`, and includes the `low0_14` isolation
truncation (`w = 24`).
-/

/-- Exact split of `base - mkU 42 v t` into a 19-bit subtractor with 1-bit borrow and 3-bit tag diff. -/
theorem sub_mkU_split (baseHi v : BitVec 19) (baseLo t : BitVec 3) :
    let b : BitVec 1 := if baseLo.ult t then 1#1 else 0#1
    mkU 42 baseHi baseLo - mkU 42 v t =
      mkU 42 (baseHi - v - b.setWidth 19) (baseLo - t) := sorry

@[inline] def lo25_63 (u : BitVec 22) (low23_41 : BitVec 19) : BitVec 39 :=
  (u.setWidth 39 <<< 17) ||| (BitVec.extractLsb' 2 17 low23_41).setWidth 39

/-- Reduced `S1[25..63]` taking pre-reduced `d = base - u` directly. -/
@[inline] def s1_25_63_ofDiff (d : BitVec 22) (tLo0_16 : BitVec 17) : BitVec 39 :=
  (tLo0_16.setWidth 39 <<< 22) ||| d.setWidth 39

@[inline] def hi25_63_ofDiff (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low23_41 : BitVec 19) (borrow25 : BitVec 1) : BitVec 39 :=
  s1_25_63_ofDiff d tLo0_16 - lo25_63 u low23_41 - borrow25.setWidth 39

@[inline] def t25_63_ofDiff (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low23_41 : BitVec 19) (borrow25 : BitVec 1) : BitVec 39 :=
  hi25_63_ofDiff d u tLo0_16 low23_41 borrow25 ^^^ lo25_63 u low23_41

@[inline] def newLo8_63_ofDiff (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low0_14 : BitVec 15) (low23_41 : BitVec 19) (t0_24 : BitVec 25)
    (borrow25 : BitVec 1) : BitVec 56 :=
  let tHi := t25_63_ofDiff d u tLo0_16 low23_41 borrow25
  let rotLo : BitVec 56 :=
    (low0_14.setWidth 56 <<< 41) ||| (u.setWidth 56 <<< 19) ||| low23_41.setWidth 56
  let t8_63 : BitVec 56 :=
    (tHi.setWidth 56 <<< 17) ||| (BitVec.extractLsb' 8 17 t0_24).setWidth 56
  let tShl21 : BitVec 56 :=
    ((BitVec.extractLsb' 0 18 tHi).setWidth 56 <<< 38) ||| (t0_24.setWidth 56 <<< 13)
  rotLo ^^^ t8_63 ^^^ tShl21

@[inline] def newHi8_63_ofDiff (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low23_41 : BitVec 19) (t0_24 : BitVec 25) (borrow25 : BitVec 1) : BitVec 56 :=
  let tHi := t25_63_ofDiff d u tLo0_16 low23_41 borrow25
  ((BitVec.extractLsb' 0 11 tHi).setWidth 56 <<< 45) |||
    (t0_24.setWidth 56 <<< 20) |||
    (BitVec.extractLsb' 19 20 tHi).setWidth 56

/-- Single 40-bit lower `S2` adder: bits `0..38` are `S2[8..46]`, bit `39` is `carry47`.
Note: `low0_14` sits at bits `41..55` of `newLo8_63` and drops out of this adder completely. -/
@[inline] def s2_8_46_and_c47 (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low0_14 : BitVec 15) (low23_41 : BitVec 19) (t0_24 : BitVec 25)
    (borrow25 c_s2_8 : BitVec 1) : BitVec 40 :=
  let nLo := newLo8_63_ofDiff d u tLo0_16 low0_14 low23_41 t0_24 borrow25
  let nHi := newHi8_63_ofDiff d u tLo0_16 low23_41 t0_24 borrow25
  (BitVec.extractLsb' 0 39 nLo).setWidth 40 +
    (BitVec.extractLsb' 0 39 nHi).setWidth 40 +
    c_s2_8.setWidth 40

/-- Reduced 17-bit upper `S2[47..63]` with `t₀[36..42]` and `t19_25_exp` substituted. -/
@[inline] def peeledS47_63_red (d₀ u₀ d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low0_14 : BitVec 15) (low23_41 : BitVec 19) (borrow25 : BitVec 1)
    (t19_25_exp : BitVec 7) (c47 : BitVec 1) : BitVec 17 :=
  let tHi  := t25_63_ofDiff d u tLo0_16 low23_41 borrow25
  let tHi₀ := t25_63_ofDiff d₀ u₀ tLo0_16 low23_41 borrow25
  let t26_42 : BitVec 17 :=
    ((BitVec.extractLsb' 11 7 tHi₀).setWidth 17 <<< 10) |||
    (BitVec.extractLsb' 1 10 tHi).setWidth 17
  let nLo47_63 : BitVec 17 :=
    (((BitVec.extractLsb' 20 2 u).setWidth 17 <<< 15) ||| low0_14.setWidth 17) ^^^
    BitVec.extractLsb' 22 17 tHi ^^^
    t26_42
  let nHi47_63 : BitVec 17 :=
    ((BitVec.extractLsb' 1 10 tHi).setWidth 17 <<< 7) |||
    t19_25_exp.setWidth 17
  nLo47_63 + nHi47_63 + c47.setWidth 17

/-- Reduced `output2[25..63]` with shared carry-in `c_out25` canceled mod `2^39`. -/
@[inline] def out2_25_63_noCarry (d u : BitVec 22) (tLo0_16 : BitVec 17)
    (low0_14 : BitVec 15) (low23_41 : BitVec 19) (t0_24 : BitVec 25)
    (borrow25 : BitVec 1) (lo40 : BitVec 40) : BitVec 39 :=
  let nLo := newLo8_63_ofDiff d u tLo0_16 low0_14 low23_41 t0_24 borrow25
  BitVec.extractLsb' 0 39 lo40 + BitVec.extractLsb' 17 39 nLo

/-- Cancellation of shared `c_out25` mod `2^39`. -/
theorem out2_25_63_eq_iff (a₀ b₀ a₁ b₁ : BitVec 39) (c : BitVec 1) :
    (a₁ + b₁ + c.setWidth 39 = a₀ + b₀ + c.setWidth 39) ↔ (a₁ + b₁ = a₀ + b₀) := sorry

/-- Full low-cone + split-adder soundness theorem at `k = 42`. -/
public theorem cone_projection_sound_42 (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low)) :
    let tLo0_16  := BitVec.extractLsb' 0 17 tLo
    let low0_14  := BitVec.extractLsb' 0 15 low
    let low23_41 := BitVec.extractLsb' 23 19 low
    let t0_24    := BitVec.extractLsb' 0 25 (stateT base u₀ tLo low)
    let b25      := BitVec.extractLsb' 25 1
      ((BitVec.extractLsb' 17 25 tLo).setWidth 26 - (BitVec.extractLsb' 0 25 low).setWidth 26)
    let c8       := BitVec.extractLsb' 8 1
      ((BitVec.extractLsb' 0 8 (stateNextLo base u₀ tLo low)).setWidth 9 +
       (BitVec.extractLsb' 0 8 (stateNextHi base u₀ tLo low)).setWidth 9)
    let lo40₀    := s2_8_46_and_c47 (base - u₀) u₀ tLo0_16 low0_14 low23_41 t0_24 b25 c8
    let lo40     := s2_8_46_and_c47 (base - u) u tLo0_16 low0_14 low23_41 t0_24 b25 c8
    t25_63_ofDiff (base - u) u tLo0_16 low23_41 b25 =
      BitVec.extractLsb' 25 39 (stateT base u tLo low) ∧
    BitVec.extractLsb' 39 1 lo40 = carry47 base u tLo low ∧
    out2_25_63_noCarry (base - u) u tLo0_16 low0_14 low23_41 t0_24 b25 lo40 =
      out2_25_63_noCarry (base - u₀) u₀ tLo0_16 low0_14 low23_41 t0_24 b25 lo40₀ := sorry

/-- Truncated `output2` probe (`w ≤ 39`; at `w = 24`, `low0_14` disappears from all adders). -/
def Cube42TruncOut (w : Nat) (t₀ t₁ t₂ : BitVec 3) : Prop :=
  ∀ (baseHi v₀ v₁ v₂ : BitVec 19) (baseLo : BitVec 3)
    (tLo0_16 : BitVec 17) (low0_14 : BitVec 15) (low23_41 : BitVec 19)
    (t0_24 : BitVec 25) (borrow25 c_s2_8 : BitVec 1),
    let b₀ : BitVec 1 := if baseLo.ult t₀ then 1#1 else 0#1
    let b₁ : BitVec 1 := if baseLo.ult t₁ then 1#1 else 0#1
    let b₂ : BitVec 1 := if baseLo.ult t₂ then 1#1 else 0#1
    let d₀ := mkU 42 (baseHi - v₀ - b₀.setWidth 19) (baseLo - t₀)
    let d₁ := mkU 42 (baseHi - v₁ - b₁.setWidth 19) (baseLo - t₁)
    let d₂ := mkU 42 (baseHi - v₂ - b₂.setWidth 19) (baseLo - t₂)
    let u₀ := mkU 42 v₀ t₀
    let u₁ := mkU 42 v₁ t₁
    let u₂ := mkU 42 v₂ t₂
    let lo40₀ := s2_8_46_and_c47 d₀ u₀ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let lo40₁ := s2_8_46_and_c47 d₁ u₁ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let lo40₂ := s2_8_46_and_c47 d₂ u₂ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let o₀ := out2_25_63_noCarry d₀ u₀ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₀
    let o₁ := out2_25_63_noCarry d₁ u₁ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₁
    let o₂ := out2_25_63_noCarry d₂ u₂ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₂
    BitVec.extractLsb' 0 w o₁ = BitVec.extractLsb' 0 w o₀ →
    BitVec.extractLsb' 0 w o₂ = BitVec.extractLsb' 0 w o₀ →
    False

theorem cube42_of_truncOut {w : Nat} (hw : w ≤ 39) {t₀ t₁ t₂ : BitVec 3}
    (h : Cube42TruncOut w t₀ t₁ t₂) : Cube42 t₀ t₁ t₂ := sorry

/-!
## 1.4 Targeted Decomposition for `cube42_02_7` (and Slow Cubes)

Combines 3-regime tag borrows, `(t[42], t[43])` carry-disconnect splitting, and `carry47`
pigeonholing on top of the zero-duplicate `dᵢ` / split-`S2` encoding.
-/

/-- Carry-disconnect law: whenever `t[i] = false`, carry `c_{i+1} = lo[i]`, severing `borrow36`. -/
theorem carry_disconnect_bit (lo hi : Word) (i : Nat) (hi_lt : i < 63)
    (ht : (lo ^^^ hi).getLsbD i = false) :
    let c_next :=
      BitVec.extractLsb' (i + 1) 1
        ((BitVec.extractLsb' 0 (i + 1) hi).setWidth (i + 2) +
         (BitVec.extractLsb' 0 (i + 1) lo).setWidth (i + 2))
    c_next = if lo.getLsbD i then 1#1 else 0#1 := sorry

inductive BorrowRegime027 where
  | r01  -- `baseLo ∈ {0, 1}` → borrows `(0, 1, 1)`
  | r26  -- `baseLo ∈ {2..6}` → borrows `(0, 0, 1)`
  | r7   -- `baseLo = 7`      → borrows `(0, 0, 0)`

@[inline] def BorrowRegime027.cond (r : BorrowRegime027) (baseLo : BitVec 3) : Prop :=
  match r with
  | .r01 => baseLo.ult 2#3 = true
  | .r26 => baseLo.ult 2#3 = false ∧ baseLo.ult 7#3 = true
  | .r7  => baseLo = 7#3

@[inline] def BorrowRegime027.borrows : BorrowRegime027 → BitVec 1 × BitVec 1 × BitVec 1
  | .r01 => (0#1, 1#1, 1#1)
  | .r26 => (0#1, 0#1, 1#1)
  | .r7  => (0#1, 0#1, 0#1)

inductive Carry47Pigeon where
  | allEq    -- `c₁ = c₀` and `c₂ = c₀`
  | match01  -- `c₁ = c₀` and `c₂ = c₀ ^^^ 1#1`
  | match02  -- `c₁ = c₀ ^^^ 1#1` and `c₂ = c₀`
  | match12  -- `c₁ = c₀ ^^^ 1#1` and `c₂ = c₀ ^^^ 1#1`

@[inline] def Carry47Pigeon.cond (p : Carry47Pigeon) (c₀ c₁ c₂ : BitVec 1) : Prop :=
  match p with
  | .allEq   => c₁ = c₀ ∧ c₂ = c₀
  | .match01 => c₁ = c₀ ∧ c₂ = c₀ ^^^ 1#1
  | .match02 => c₁ = c₀ ^^^ 1#1 ∧ c₂ = c₀
  | .match12 => c₁ = c₀ ^^^ 1#1 ∧ c₂ = c₀ ^^^ 1#1

/-- Fully reduced 3-state leaf for `cube42_02_7`: zero 64-bit circuits, zero duplicate
22-bit subtractors, single 40-bit `S2` adder per state, peeled 17-bit upper wall, and no `c_out25`. -/
def Cube027Leaf (r : BorrowRegime027) (t42 t43 : Bool) (p : Carry47Pigeon) : Prop :=
  let (b₀, b₁, b₂) := r.borrows
  ∀ (baseHi v₀ v₁ v₂ : BitVec 19) (baseLo : BitVec 3)
    (tLo0_16 : BitVec 17) (low0_14 : BitVec 15) (low23_41 : BitVec 19)
    (t0_24 : BitVec 25) (borrow25 c_s2_8 : BitVec 1),
    r.cond baseLo →
    let d₀ := mkU 42 (baseHi - v₀ - b₀.setWidth 19) (baseLo - 0#3)
    let d₁ := mkU 42 (baseHi - v₁ - b₁.setWidth 19) (baseLo - 2#3)
    let d₂ := mkU 42 (baseHi - v₂ - b₂.setWidth 19) (baseLo - 7#3)
    let u₀ := mkU 42 v₀ 0#3
    let u₁ := mkU 42 v₁ 2#3
    let u₂ := mkU 42 v₂ 7#3
    let tHi₀ := t25_63_ofDiff d₀ u₀ tLo0_16 low23_41 borrow25
    let tHi₁ := t25_63_ofDiff d₁ u₁ tLo0_16 low23_41 borrow25
    let tHi₂ := t25_63_ofDiff d₂ u₂ tLo0_16 low23_41 borrow25
    let lo40₀ := s2_8_46_and_c47 d₀ u₀ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let lo40₁ := s2_8_46_and_c47 d₁ u₁ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let lo40₂ := s2_8_46_and_c47 d₂ u₂ tLo0_16 low0_14 low23_41 t0_24 borrow25 c_s2_8
    let c₀ := BitVec.extractLsb' 39 1 lo40₀
    let c₁ := BitVec.extractLsb' 39 1 lo40₁
    let c₂ := BitVec.extractLsb' 39 1 lo40₂
    let s47₀ := peeledS47_63_red d₀ u₀ d₀ u₀ tLo0_16 low0_14 low23_41 borrow25
      (BitVec.extractLsb' 19 7 t0_24) c₀
    let s47₁ := peeledS47_63_red d₀ u₀ d₁ u₁ tLo0_16 low0_14 low23_41 borrow25
      (BitVec.extractLsb' 19 7 t0_24) c₁
    let s47₂ := peeledS47_63_red d₀ u₀ d₂ u₂ tLo0_16 low0_14 low23_41 borrow25
      (BitVec.extractLsb' 19 7 t0_24 ^^^ (1#7 <<< 6)) c₂
    tHi₀.getLsbD 17 = t42 →
    tHi₀.getLsbD 18 = t43 →
    p.cond c₀ c₁ c₂ →
    -- `tight43` on `(u₀, u₁)`
    BitVec.extractLsb' 11 9 tHi₁ = BitVec.extractLsb' 11 9 tHi₀ →
    BitVec.extractLsb' 0 1 tHi₁ = BitVec.extractLsb' 0 1 tHi₀ →
    s47₁ = s47₀ →
    out2_25_63_noCarry d₁ u₁ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₁ =
      out2_25_63_noCarry d₀ u₀ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₀ →
    -- `tight42` on `(u₀, u₂)`
    BitVec.extractLsb' 11 9 tHi₂ = (BitVec.extractLsb' 11 9 tHi₀ ^^^ (1#9 <<< 8)) →
    BitVec.extractLsb' 0 1 tHi₂ = (BitVec.extractLsb' 0 1 tHi₀ ^^^ 1#1) →
    s47₂ = s47₀ →
    out2_25_63_noCarry d₂ u₂ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₂ =
      out2_25_63_noCarry d₀ u₀ tLo0_16 low0_14 low23_41 t0_24 borrow25 lo40₀ →
    False

theorem cube42_02_7_of_leaves
    (h : ∀ r t42 t43 p, Cube027Leaf r t42 t43 p) :
    Cube42 0#3 2#3 7#3 := sorry
