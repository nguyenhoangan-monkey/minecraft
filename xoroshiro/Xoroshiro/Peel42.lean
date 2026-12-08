import Std.Tactic.BVDecide
import Xoroshiro.SATProber  -- adjust to your module path

/-! ## 1. State Slice Helpers at k = 42 -/

@[inline] def stateLo42 (u : BitVec 22) (low : BitVec 42) : Word :=
  combine 42 u low

@[inline] def stateDiff42 (base u : BitVec 22) (tLo : BitVec 42) : Word :=
  combine 42 (base - u) tLo

@[inline] def stateHi42 (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  rotl (stateDiff42 base u tLo) 47 - stateLo42 u low

@[inline] def stateT42 (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  stateHi42 base u tLo low ^^^ stateLo42 u low

@[inline] def stateNextLo42 (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  let lo := stateLo42 u low
  let t  := stateT42 base u tLo low
  rotl lo 49 ^^^ t ^^^ (t <<< 21)

@[inline] def stateNextHi42 (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  rotl (stateT42 base u tLo low) 28

/-- 1-bit borrow into bit 36 of `rotl(diff, 47) - lo` (= carry out of bit 35 of `hi + lo`). -/
@[inline] def borrow36_42 (base u : BitVec 22) (tLo low : BitVec 42) : BitVec 1 :=
  let lo := stateLo42 u low
  let hi := stateHi42 base u tLo low
  BitVec.extractLsb' 36 1
    ((BitVec.extractLsb' 0 36 hi).setWidth 37 + (BitVec.extractLsb' 0 36 lo).setWidth 37)

/-- 1-bit carry into bit 47 of `nextLo + nextHi`. -/
@[inline] def carry47_42 (base u : BitVec 22) (tLo low : BitVec 42) : BitVec 1 :=
  let nLo := stateNextLo42 base u tLo low
  let nHi := stateNextHi42 base u tLo low
  BitVec.extractLsb' 47 1
    ((BitVec.extractLsb' 0 47 nLo).setWidth 48 + (BitVec.extractLsb' 0 47 nHi).setWidth 48)

/-- Upper-half sum `S[47..63] = (nextLo + nextHi)[47..63]` with `t[36..42]` and `t[19..25]`
    already substituted from `t₀`, severing the wire dependency on `hi[36..42]`. -/
@[inline] def peeledS47_63 (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (t19_25 : BitVec 7) : BitVec 17 :=
  let lo  := stateLo42 u low
  let t   := stateT42 base u tLo low
  let t₀  := stateT42 base u₀ tLo low
  let t26_42 : BitVec 17 :=
    ((BitVec.extractLsb' 36 7 t₀).setWidth 17 <<< 10) |||
    (BitVec.extractLsb' 26 10 t).setWidth 17
  let nLo47_63 : BitVec 17 :=
    BitVec.extractLsb' 47 17 (rotl lo 49) ^^^
    BitVec.extractLsb' 47 17 t ^^^
    t26_42
  let nHi47_63 : BitVec 17 :=
    ((BitVec.extractLsb' 26 10 t).setWidth 17 <<< 7) |||
    t19_25.setWidth 17
  nLo47_63 + nHi47_63 + (carry47_42 base u tLo low).setWidth 17

/-! ## 2. Three-Tier Peel Predicates (`peel44Tight`, `peel43Tight`, `peel42Tight`) -/

/-- Used when `u` and `u₀` share tag bits 0..1 (`lo[42..43]` match): locks 10 bits `(base - u)[11..20]`. -/
def peel44Tight (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo   := stateLo42 u low
  let t    := stateT42 base u tLo low
  let t₀   := stateT42 base u₀ tLo low
  let s₀   := stateNextLo42 base u₀ tLo low + stateNextHi42 base u₀ tLo low
  let hi10 := BitVec.extractLsb' 36 10 t₀ ^^^ BitVec.extractLsb' 36 10 lo
  BitVec.extractLsb' 36 10 t = BitVec.extractLsb' 36 10 t₀ ∧
  BitVec.extractLsb' 19 8 t  = BitVec.extractLsb' 19 8 t₀ ∧
  BitVec.extractLsb' 11 10 (base - u) =
    hi10 + BitVec.extractLsb' 36 10 lo + (borrow36_42 base u tLo low).setWidth 10 ∧
  peeledS47_63 base u₀ u tLo low (BitVec.extractLsb' 19 7 t₀) = BitVec.extractLsb' 47 17 s₀

/-- Used when `u` and `u₀` share tag bit 0 (`lo[42]` matches): locks 9 bits `(base - u)[11..19]`. -/
def peel43Tight (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo  := stateLo42 u low
  let t   := stateT42 base u tLo low
  let t₀  := stateT42 base u₀ tLo low
  let s₀  := stateNextLo42 base u₀ tLo low + stateNextHi42 base u₀ tLo low
  let hi9 := BitVec.extractLsb' 36 9 t₀ ^^^ BitVec.extractLsb' 36 9 lo
  BitVec.extractLsb' 36 9 t = BitVec.extractLsb' 36 9 t₀ ∧
  BitVec.extractLsb' 19 7 t = BitVec.extractLsb' 19 7 t₀ ∧
  BitVec.extractLsb' 11 9 (base - u) =
    hi9 + BitVec.extractLsb' 36 9 lo + (borrow36_42 base u tLo low).setWidth 9 ∧
  peeledS47_63 base u₀ u tLo low (BitVec.extractLsb' 19 7 t₀) = BitVec.extractLsb' 47 17 s₀

/-- Used when `u` and `u₀` have opposite parity on tag bit 0 (`lo[42]` flips):
    `t[44]` and `t[25]` deterministically flip, locking 9 bits `(base - u)[11..19]`. -/
def peel42Tight (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo   := stateLo42 u low
  let t    := stateT42 base u tLo low
  let t₀   := stateT42 base u₀ tLo low
  let s₀   := stateNextLo42 base u₀ tLo low + stateNextHi42 base u₀ tLo low
  let t36_44_exp := BitVec.extractLsb' 36 9 t₀ ^^^ (1#9 <<< 8)
  let t19_25_exp := BitVec.extractLsb' 19 7 t₀ ^^^ (1#7 <<< 6)
  let hi9  := t36_44_exp ^^^ BitVec.extractLsb' 36 9 lo
  BitVec.extractLsb' 36 9 t = t36_44_exp ∧
  BitVec.extractLsb' 19 7 t = t19_25_exp ∧
  BitVec.extractLsb' 11 9 (base - u) =
    hi9 + BitVec.extractLsb' 36 9 lo + (borrow36_42 base u tLo low).setWidth 9 ∧
  peeledS47_63 base u₀ u tLo low t19_25_exp = BitVec.extractLsb' 47 17 s₀

/-- Adaptive pair predicate: dispatches to the tightest valid peel per pair in `WithAllP`. -/
def peel42 (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  if BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀ then
    peel44Tight base u₀ u tLo low
  else if BitVec.extractLsb' 0 1 u = BitVec.extractLsb' 0 1 u₀ then
    peel43Tight base u₀ u tLo low
  else
    peel42Tight base u₀ u tLo low

/-! ## 3. Soundness Proofs -/

private theorem peel44Tight_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h44 : BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀) :
    peel44Tight base u₀ u tLo low := by
  dsimp only [peel44Tight, peeledS47_63, borrow36_42, carry47_42,
    stateLo42, stateDiff42, stateHi42, stateT42, stateNextLo42, stateNextHi42,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

private theorem peel43Tight_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h43 : BitVec.extractLsb' 0 1 u = BitVec.extractLsb' 0 1 u₀) :
    peel43Tight base u₀ u tLo low := by
  dsimp only [peel43Tight, peeledS47_63, borrow36_42, carry47_42,
    stateLo42, stateDiff42, stateHi42, stateT42, stateNextLo42, stateNextHi42,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

private theorem peel42Tight_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h42 : BitVec.extractLsb' 0 1 u ≠ BitVec.extractLsb' 0 1 u₀) :
    peel42Tight base u₀ u tLo low := by
  dsimp only [peel42Tight, peeledS47_63, borrow36_42, carry47_42,
    stateLo42, stateDiff42, stateHi42, stateT42, stateNextLo42, stateNextHi42,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

theorem peel42_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low)) :
    peel42 base u₀ u tLo low := by
  unfold peel42
  split_ifs with h44 h43
  · exact peel44Tight_sound base u₀ u tLo low hout h44
  · exact peel43Tight_sound base u₀ u tLo low hout h43
  · exact peel42Tight_sound base u₀ u tLo low hout h43

/-! ## 4. Concrete Tag Simplification & `probe_cube_42_2` Execution Macro -/

theorem mkU42_bits01_0 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 0#3) = 0#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_1 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 1#3) = 1#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_2 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 2#3) = 2#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_3 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 3#3) = 3#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_4 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 4#3) = 0#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_5 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 5#3) = 1#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_6 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 6#3) = 2#2 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bits01_7 (v : BitVec 19) : BitVec.extractLsb' 0 2 (mkU 42 v 7#3) = 3#2 := by
  dsimp only [mkU]; bv_decide

theorem mkU42_bit0_0 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 0#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_1 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 1#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_2 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 2#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_3 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 3#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_4 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 4#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_5 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 5#3) = 1#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_6 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 6#3) = 0#1 := by
  dsimp only [mkU]; bv_decide
theorem mkU42_bit0_7 (v : BitVec 19) : BitVec.extractLsb' 0 1 (mkU 42 v 7#3) = 1#1 := by
  dsimp only [mkU]; bv_decide

theorem bv2_0_ne_1 : (0#2 = 1#2) = False := by decide
theorem bv2_0_ne_2 : (0#2 = 2#2) = False := by decide
theorem bv2_0_ne_3 : (0#2 = 3#2) = False := by decide
theorem bv2_1_ne_0 : (1#2 = 0#2) = False := by decide
theorem bv2_1_ne_2 : (1#2 = 2#2) = False := by decide
theorem bv2_1_ne_3 : (1#2 = 3#2) = False := by decide
theorem bv2_2_ne_0 : (2#2 = 0#2) = False := by decide
theorem bv2_2_ne_1 : (2#2 = 1#2) = False := by decide
theorem bv2_2_ne_3 : (2#2 = 3#2) = False := by decide
theorem bv2_3_ne_0 : (3#2 = 0#2) = False := by decide
theorem bv2_3_ne_1 : (3#2 = 1#2) = False := by decide
theorem bv2_3_ne_2 : (3#2 = 2#2) = False := by decide

/-- Specialized 42-bit cube/pair macro with 3-tier `peel42` dispatch and concrete tag simplification. -/
macro "probe_cube_42_2" : tactic => `(tactic| {
  dsimp only [NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  simp only [Nat.reduceSub]
  intros
  unfold peel42 at *
  simp only [mkU42_bits01_0, mkU42_bits01_1, mkU42_bits01_2, mkU42_bits01_3,
             mkU42_bits01_4, mkU42_bits01_5, mkU42_bits01_6, mkU42_bits01_7,
             mkU42_bit0_0, mkU42_bit0_1, mkU42_bit0_2, mkU42_bit0_3,
             mkU42_bit0_4, mkU42_bit0_5, mkU42_bit0_6, mkU42_bit0_7,
             eq_self, ite_true, ite_false,
             bv1_0_ne_1, bv1_1_ne_0,
             bv2_0_ne_1, bv2_0_ne_2, bv2_0_ne_3,
             bv2_1_ne_0, bv2_1_ne_2, bv2_1_ne_3,
             bv2_2_ne_0, bv2_2_ne_1, bv2_2_ne_3,
             bv2_3_ne_0, bv2_3_ne_1, bv2_3_ne_2,
             true_imp_iff, false_imp_iff, and_true, true_and] at *
  dsimp only [peel44Tight, peel43Tight, peel42Tight,
              peeledS47_63, borrow36_42, carry47_42,
              stateLo42, stateDiff42, stateHi42, stateT42, stateNextLo42, stateNextHi42,
              secondOut, recoverStateFast, combine, mkU,
              «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
})

/-- Case-splits a stubborn cube on `borrow36_42(u₁) = borrow36_42(u₀)` so `base - u₁`
    propagates 9 bits linearly with zero carry branching. -/
theorem NoTagCollisionsFast.split_borrow36_1
    {t₀ t₁ t₂ : BitVec 3}
    (h_eq : ∀ base v₀ tLo low v₁,
      borrow36_42 base (mkU 42 v₁ t₁) tLo low = borrow36_42 base (mkU 42 v₀ t₀) tLo low →
      secondOut (recoverStateFast 42 base (mkU 42 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
      WithAllP peel42 base (mkU 42 v₁ t₁) tLo low [mkU 42 v₀ t₀]
        (NoStrictTailFast 42 peel42 base (mkU 42 v₀ t₀) [mkU 42 v₁ t₁, mkU 42 v₀ t₀] tLo low [t₂]))
    (h_ne : ∀ base v₀ tLo low v₁,
      borrow36_42 base (mkU 42 v₁ t₁) tLo low ≠ borrow36_42 base (mkU 42 v₀ t₀) tLo low →
      secondOut (recoverStateFast 42 base (mkU 42 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
      WithAllP peel42 base (mkU 42 v₁ t₁) tLo low [mkU 42 v₀ t₀]
        (NoStrictTailFast 42 peel42 base (mkU 42 v₀ t₀) [mkU 42 v₁ t₁, mkU 42 v₀ t₀] tLo low [t₂])) :
    NoTagCollisionsFast 42 peel42 t₀ [t₁, t₂] := by
  dsimp only [NoTagCollisionsFast, NoStrictTailFast]
  intro base v₀ tLo low v₁ hout₁
  by_cases hc : borrow36_42 base (mkU 42 v₁ t₁) tLo low = borrow36_42 base (mkU 42 v₀ t₀) tLo low
  · exact h_eq base v₀ tLo low v₁ hc hout₁
  · exact h_ne base v₀ tLo low v₁ hc hout₁

macro "probe_cube_42_2_split_c1" : tactic => `(tactic| {
  apply NoTagCollisionsFast.split_borrow36_1
  · probe_cube_42_2
  · probe_cube_42_2
})
/-! ## 5. Factored 48-Cube Cover Reusing `AtMostCollisions 43 2` -/

private lemma withAllP_mono {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u : BitVec (64 - k)} {tLo low : BitVec k} {Q₁ Q₂ : Prop}
    (himp : Q₁ → Q₂) :
    ∀ {seen : List (BitVec (64 - k))},
      WithAllP P base u tLo low seen Q₁ → WithAllP P base u tLo low seen Q₂
  | [], h => himp h
  | _ :: _, h => fun hp => withAllP_mono himp (h hp)

private lemma noStrictTailFast_append {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u₀ : BitVec (64 - k)} {tLo low : BitVec k} {extra : List (BitVec (45 - k))} :
    ∀ {seen : List (BitVec (64 - k))} {ts : List (BitVec (45 - k))},
      NoStrictTailFast k P base u₀ seen tLo low ts →
      NoStrictTailFast k P base u₀ seen tLo low (ts ++ extra)
  | _, [], h => False.elim h
  | _, _ :: _, h => fun v hout =>
      withAllP_mono noStrictTailFast_append (h v hout)

/-- An UNSAT 2-tag pair `(t₀, t₁)` closes any 3-tag cube `(t₀, [t₁, t₂])` for free. -/
theorem NoTagCollisionsFast.of_pair {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {t₀ t₁ t₂ : BitVec (45 - k)}
    (h : NoTagCollisionsFast k P t₀ [t₁]) :
    NoTagCollisionsFast k P t₀ [t₁, t₂] :=
  fun base v₀ tLo low => noStrictTailFast_append (extra := [t₂]) (h base v₀ tLo low)

/-- The 4 cubes for a fixed even pair `(t₀, t₁)` (one per parallel file). -/
structure EvenPairCubes
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop)
    (t₀ t₁ : BitVec 3) : Prop where
  c1 : NoTagCollisionsFast 42 P t₀ [t₁, 1#3]
  c3 : NoTagCollisionsFast 42 P t₀ [t₁, 3#3]
  c5 : NoTagCollisionsFast 42 P t₀ [t₁, 5#3]
  c7 : NoTagCollisionsFast 42 P t₀ [t₁, 7#3]

theorem EvenPairCubes.ofPair {P t₀ t₁} (h : NoTagCollisionsFast 42 P t₀ [t₁]) :
    EvenPairCubes P t₀ t₁ :=
  ⟨h.of_pair, h.of_pair, h.of_pair, h.of_pair⟩

/-- The 4 cubes for a fixed odd pair `(t₀, t₁)` (one per parallel file). -/
structure OddPairCubes
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop)
    (t₀ t₁ : BitVec 3) : Prop where
  c0 : NoTagCollisionsFast 42 P t₀ [t₁, 0#3]
  c2 : NoTagCollisionsFast 42 P t₀ [t₁, 2#3]
  c4 : NoTagCollisionsFast 42 P t₀ [t₁, 4#3]
  c6 : NoTagCollisionsFast 42 P t₀ [t₁, 6#3]

theorem OddPairCubes.ofPair {P t₀ t₁} (h : NoTagCollisionsFast 42 P t₀ [t₁]) :
    OddPairCubes P t₀ t₁ :=
  ⟨h.of_pair, h.of_pair, h.of_pair, h.of_pair⟩

/-- All 48 mixed-parity cubes grouped by their 12 same-parity pairs. -/
structure CubeCover42
    (P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop) : Prop where
  p04 : EvenPairCubes P 0#3 4#3
  p26 : EvenPairCubes P 2#3 6#3
  p02 : EvenPairCubes P 0#3 2#3
  p06 : EvenPairCubes P 0#3 6#3
  p24 : EvenPairCubes P 2#3 4#3
  p46 : EvenPairCubes P 4#3 6#3
  p15 : OddPairCubes  P 1#3 5#3
  p37 : OddPairCubes  P 3#3 7#3
  p13 : OddPairCubes  P 1#3 3#3
  p17 : OddPairCubes  P 1#3 7#3
  p35 : OddPairCubes  P 3#3 5#3
  p57 : OddPairCubes  P 5#3 7#3

private lemma odd_bv3_cases (t : BitVec 3) (h : t.getLsbD 0 = true) :
    t = 1#3 ∨ t = 3#3 ∨ t = 5#3 ∨ t = 7#3 := by bv_decide

private lemma even_bv3_cases (t : BitVec 3) (h : t.getLsbD 0 = false) :
    t = 0#3 ∨ t = 2#3 ∨ t = 4#3 ∨ t = 6#3 := by bv_decide

private lemma even_pair_bv3_cases (x y : BitVec 3)
    (hlt : x.ult y = true) (hx : x.getLsbD 0 = false) (hy : y.getLsbD 0 = false) :
    (x = 0#3 ∧ y = 4#3) ∨ (x = 2#3 ∧ y = 6#3) ∨
    (x = 0#3 ∧ y = 2#3) ∨ (x = 0#3 ∧ y = 6#3) ∨
    (x = 2#3 ∧ y = 4#3) ∨ (x = 4#3 ∧ y = 6#3) := by bv_decide

private lemma odd_pair_bv3_cases (x y : BitVec 3)
    (hlt : x.ult y = true) (hx : x.getLsbD 0 = true) (hy : y.getLsbD 0 = true) :
    (x = 1#3 ∧ y = 5#3) ∨ (x = 3#3 ∧ y = 7#3) ∨
    (x = 1#3 ∧ y = 3#3) ∨ (x = 1#3 ∧ y = 7#3) ∨
    (x = 3#3 ∧ y = 5#3) ∨ (x = 5#3 ∧ y = 7#3) := by bv_decide

private lemma bv3_ult_of_not_ult {x y : BitVec 3}
    (hne : x ≠ y) (h : ¬ x.ult y = true) : y.ult x = true := by bv_decide

theorem EvenPairCubes.get {P t₀ t₁} (h : EvenPairCubes P t₀ t₁)
    (t₂ : BitVec 3) (hodd : t₂.getLsbD 0 = true) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  rcases odd_bv3_cases t₂ hodd with rfl | rfl | rfl | rfl
  · exact h.c1
  · exact h.c3
  · exact h.c5
  · exact h.c7

theorem OddPairCubes.get {P t₀ t₁} (h : OddPairCubes P t₀ t₁)
    (t₂ : BitVec 3) (heven : t₂.getLsbD 0 = false) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  rcases even_bv3_cases t₂ heven with rfl | rfl | rfl | rfl
  · exact h.c0
  · exact h.c2
  · exact h.c4
  · exact h.c6

theorem CubeCover42.get {P} (h : CubeCover42 P) (t₀ t₁ t₂ : BitVec 3)
    (hlt : t₀.ult t₁ = true)
    (hsame : t₀.getLsbD 0 = t₁.getLsbD 0)
    (hdiff : t₀.getLsbD 0 ≠ t₂.getLsbD 0) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  cases h0 : t₀.getLsbD 0
  · have h1 : t₁.getLsbD 0 = false := hsame.symm.trans h0
    have h2 : t₂.getLsbD 0 = true := by
      cases ht2 : t₂.getLsbD 0
      · exact False.elim (hdiff (h0.trans ht2.symm))
      · rfl
    rcases even_pair_bv3_cases t₀ t₁ hlt h0 h1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.p04.get t₂ h2
    · exact h.p26.get t₂ h2
    · exact h.p02.get t₂ h2
    · exact h.p06.get t₂ h2
    · exact h.p24.get t₂ h2
    · exact h.p46.get t₂ h2
  · have h1 : t₁.getLsbD 0 = true := hsame.symm.trans h0
    have h2 : t₂.getLsbD 0 = false := by
      cases ht2 : t₂.getLsbD 0
      · rfl
      · exact False.elim (hdiff (h0.trans ht2.symm))
    rcases odd_pair_bv3_cases t₀ t₁ hlt h0 h1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.p15.get t₂ h2
    · exact h.p37.get t₂ h2
    · exact h.p13.get t₂ h2
    · exact h.p17.get t₂ h2
    · exact h.p35.get t₂ h2
    · exact h.p57.get t₂ h2

private lemma mixed_triple_exists_canonical (a b c : BitVec 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmix : ¬ (a.getLsbD 0 = b.getLsbD 0 ∧ b.getLsbD 0 = c.getLsbD 0)) :
    ∃ t₀ t₁ t₂ : BitVec 3,
      (t₀ = a ∨ t₀ = b ∨ t₀ = c) ∧
      (t₁ = a ∨ t₁ = b ∨ t₁ = c) ∧
      (t₂ = a ∨ t₂ = b ∨ t₂ = c) ∧
      t₀.ult t₁ = true ∧
      t₀.getLsbD 0 = t₁.getLsbD 0 ∧
      t₀.getLsbD 0 ≠ t₂.getLsbD 0 := by
  by_cases h01 : a.getLsbD 0 = b.getLsbD 0
  · by_cases hlt : a.ult b = true
    · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
             hlt, h01, fun h => hmix ⟨h01, h01.symm.trans h⟩⟩
    · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl),
             bv3_ult_of_not_ult hab hlt, h01.symm, fun h => hmix ⟨h01, h⟩⟩
  · by_cases h02 : a.getLsbD 0 = c.getLsbD 0
    · by_cases hlt : a.ult c = true
      · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
               hlt, h02, h01⟩
      · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
               bv3_ult_of_not_ult hac hlt, h02.symm, fun h => h01 (h02.trans h)⟩
    · have h12 : b.getLsbD 0 = c.getLsbD 0 := by
        cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0 <;> cases hc : c.getLsbD 0 <;>
          simp_all
      by_cases hlt : b.ult c = true
      · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
               hlt, h12, fun h => h01 h.symm⟩
      · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
               bv3_ult_of_not_ult hbc hlt, h12.symm, fun h => h02 h.symm⟩

private lemma combine42_sub (base u : BitVec 22) (tLo low : BitVec 42) :
    (combine 42 base tLo + low.setWidth 64) - combine 42 u low =
      combine 42 (base - u) tLo := by
  dsimp only [combine]
  bv_decide

private lemma recoverStateFast_42_eq_recoverState
    (base u : BitVec 22) (tLo low : BitVec 42) :
    recoverStateFast 42 base u tLo low =
      recoverState (combine 42 base tLo + low.setWidth 64) (combine 42 u low) := by
  dsimp only [recoverStateFast, recoverState, recoverHi]
  rw [combine42_sub]

private lemma combine42_mkU_extract43
    (v₁ v₂ : BitVec 19) (t₁ t₂ : BitVec 3) (low : BitVec 42)
    (hb : t₁.getLsbD 0 = t₂.getLsbD 0) :
    BitVec.extractLsb' 0 43 (combine 42 (mkU 42 v₁ t₁) low) =
      BitVec.extractLsb' 0 43 (combine 42 (mkU 42 v₂ t₂) low) := by
  dsimp only [combine, mkU]
  bv_decide

private lemma tag_eq_of_combine42_mkU_eq
    (v₁ v₂ : BitVec 19) (t₁ t₂ : BitVec 3) (low : BitVec 42)
    (heq : combine 42 (mkU 42 v₁ t₁) low = combine 42 (mkU 42 v₂ t₂) low) :
    t₁ = t₂ := by
  dsimp only [combine, mkU] at heq
  bv_decide

/-- Any distinct monochromatic triple `(t₀, t₁, t₂)` is closed for free by `AtMostCollisions 43 2`. -/
theorem noTagCollisionsFast_42_of_same_bit0
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    {t₀ t₁ t₂ : BitVec 3}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (hb01 : t₀.getLsbD 0 = t₁.getLsbD 0)
    (hb02 : t₀.getLsbD 0 = t₂.getLsbD 0) :
    NoTagCollisionsFast 42 P t₀ [t₁, t₂] := by
  dsimp only [NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  intro base v₀ tLo low v₁ hout₁ _ v₂ hout₂ _ _
  let o := combine 42 base tLo + low.setWidth 64
  let lo : Fin 3 → Word := fun i =>
    match i.val with
    | 0 => combine 42 (mkU 42 v₀ t₀) low
    | 1 => combine 42 (mkU 42 v₁ t₁) low
    | _ => combine 42 (mkU 42 v₂ t₂) low
  have hmask : ∀ i : Fin 3, BitVec.extractLsb' 0 43 (lo i) = BitVec.extractLsb' 0 43 (lo 0) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact combine42_mkU_extract43 v₁ v₀ t₁ t₀ low hb01.symm
    | 2, _ => exact combine42_mkU_extract43 v₂ v₀ t₂ t₀ low hb02.symm
    | _ + 3, hi => omega
  have hout : ∀ i : Fin 3, secondOut (recoverState o (lo i)) = secondOut (recoverState o (lo 0)) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change secondOut (recoverState (combine 42 base tLo + low.setWidth 64)
               (combine 42 (mkU 42 v₁ t₁) low)) =
             secondOut (recoverState (combine 42 base tLo + low.setWidth 64)
               (combine 42 (mkU 42 v₀ t₀) low))
      rw [← recoverStateFast_42_eq_recoverState, ← recoverStateFast_42_eq_recoverState]
      exact hout₁
    | 2, _ =>
      change secondOut (recoverState (combine 42 base tLo + low.setWidth 64)
               (combine 42 (mkU 42 v₂ t₂) low)) =
             secondOut (recoverState (combine 42 base tLo + low.setWidth 64)
               (combine 42 (mkU 42 v₀ t₀) low))
      rw [← recoverStateFast_42_eq_recoverState, ← recoverStateFast_42_eq_recoverState]
      exact hout₂
    | _ + 3, hi => omega
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, heq⟩ := h43 o lo hmask hout
  match i, hi, j, hj with
  | 0, _, 0, _ => exact hij rfl
  | 1, _, 1, _ => exact hij rfl
  | 2, _, 2, _ => exact hij rfl
  | 0, _, 1, _ => exact h01 (tag_eq_of_combine42_mkU_eq v₀ v₁ t₀ t₁ low heq)
  | 1, _, 0, _ => exact h01 (tag_eq_of_combine42_mkU_eq v₁ v₀ t₁ t₀ low heq).symm
  | 0, _, 2, _ => exact h02 (tag_eq_of_combine42_mkU_eq v₀ v₂ t₀ t₂ low heq)
  | 2, _, 0, _ => exact h02 (tag_eq_of_combine42_mkU_eq v₂ v₀ t₂ t₀ low heq).symm
  | 1, _, 2, _ => exact h12 (tag_eq_of_combine42_mkU_eq v₁ v₂ t₁ t₂ low heq)
  | 2, _, 1, _ => exact h12 (tag_eq_of_combine42_mkU_eq v₂ v₁ t₂ t₁ low heq).symm
  | _ + 3, hi, _, _ => omega
  | _, _, _ + 3, hj => omega

private lemma tag_triple_cover_42
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    (hcover : CubeCover42 P)
    (a b c : BitVec 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t₀ ts, (∀ t ∈ t₀ :: ts, t = a ∨ t = b ∨ t = c) ∧ NoTagCollisionsFast 42 P t₀ ts := by
  by_cases hsame : a.getLsbD 0 = b.getLsbD 0 ∧ b.getLsbD 0 = c.getLsbD 0
  · refine ⟨a, [b, c], ?_,
      noTagCollisionsFast_42_of_same_bit0 h43 hab hac hbc hsame.1 (hsame.1.trans hsame.2)⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    exact ht
  · obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hlt, hsame01, hdiff02⟩ :=
      mixed_triple_exists_canonical a b c hab hac hbc hsame
    refine ⟨t₀, [t₁, t₂], ?_, hcover.get t₀ t₁ t₂ hlt hsame01 hdiff02⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption

/-- Eliminates the 8 monochromatic triples via `AtMostCollisions 43 2` and reduces
    `AtMostCollisions 42 2` to `CubeCover42 P`. -/
theorem atMostCollisions_42_2_of_cover
    (h43 : AtMostCollisions 43 2)
    {P : BitVec 22 → BitVec 22 → BitVec 22 → BitVec 42 → BitVec 42 → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast 42 base u tLo low) =
        secondOut (recoverStateFast 42 base u₀ tLo low) →
      P base u₀ u tLo low)
    (hcover : CubeCover42 P) :
    AtMostCollisions 42 2 := by
  refine atMostCollisions_of_tagCover (by decide) hP fun T hnd hlen => ?_
  match T, hnd, hlen with
  | [], _, hlen => cases hlen
  | [_], _, hlen => cases hlen
  | [_, _], _, hlen => cases hlen
  | _ :: _ :: _ :: _ :: _, _, hlen => cases hlen
  | [a, b, c], hnd, _ =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    rw [List.nodup_cons] at hnd'
    obtain ⟨hb, _⟩ := hnd'
    have hab : a ≠ b := fun h => ha (List.mem_cons.mpr (Or.inl h))
    have hac : a ≠ c := fun h => ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
    have hbc : b ≠ c := fun h => hb (List.mem_cons.mpr (Or.inl h))
    obtain ⟨t₀, ts, hmem, hfast⟩ := tag_triple_cover_42 h43 hcover a b c hab hac hbc
    refine ⟨t₀, ts, fun t ht => ?_, hfast⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hmem t ht


namespace UNSATCube42

-- Group 1: {0, 4} (44-bit pair)
private theorem cube42_04_1 : NoTagCollisionsFast 42 peel42 0#3 [4#3, 1#3] := by probe_cube_42_2
private theorem cube42_04_3 : NoTagCollisionsFast 42 peel42 0#3 [4#3, 3#3] := by probe_cube_42_2
private theorem cube42_04_5 : NoTagCollisionsFast 42 peel42 0#3 [4#3, 5#3] := by probe_cube_42_2
private theorem cube42_04_7 : NoTagCollisionsFast 42 peel42 0#3 [4#3, 7#3] := by probe_cube_42_2
private theorem pair04 : EvenPairCubes peel42 0#3 4#3 :=
  ⟨cube42_04_1, cube42_04_3, cube42_04_5, cube42_04_7⟩

-- Group 2: {2, 6} (44-bit pair)
private theorem cube42_26_1 : NoTagCollisionsFast 42 peel42 2#3 [6#3, 1#3] := by probe_cube_42_2
private theorem cube42_26_3 : NoTagCollisionsFast 42 peel42 2#3 [6#3, 3#3] := by probe_cube_42_2
private theorem cube42_26_5 : NoTagCollisionsFast 42 peel42 2#3 [6#3, 5#3] := by probe_cube_42_2
private theorem cube42_26_7 : NoTagCollisionsFast 42 peel42 2#3 [6#3, 7#3] := by probe_cube_42_2
private theorem pair26 : EvenPairCubes peel42 2#3 6#3 :=
  ⟨cube42_26_1, cube42_26_3, cube42_26_5, cube42_26_7⟩

-- Group 3: {0, 2} (43-bit pair)
private theorem cube42_02_1 : NoTagCollisionsFast 42 peel42 0#3 [2#3, 1#3] := by probe_cube_42_2
private theorem cube42_02_3 : NoTagCollisionsFast 42 peel42 0#3 [2#3, 3#3] := by probe_cube_42_2
private theorem cube42_02_5 : NoTagCollisionsFast 42 peel42 0#3 [2#3, 5#3] := by probe_cube_42_2
private theorem cube42_02_7 : NoTagCollisionsFast 42 peel42 0#3 [2#3, 7#3] := by probe_cube_42_2
private theorem pair02 : EvenPairCubes peel42 0#3 2#3 :=
  ⟨cube42_02_1, cube42_02_3, cube42_02_5, cube42_02_7⟩

-- Group 4: {0, 6} (43-bit pair)
private theorem cube42_06_1 : NoTagCollisionsFast 42 peel42 0#3 [6#3, 1#3] := by probe_cube_42_2
private theorem cube42_06_3 : NoTagCollisionsFast 42 peel42 0#3 [6#3, 3#3] := by probe_cube_42_2
private theorem cube42_06_5 : NoTagCollisionsFast 42 peel42 0#3 [6#3, 5#3] := by probe_cube_42_2
private theorem cube42_06_7 : NoTagCollisionsFast 42 peel42 0#3 [6#3, 7#3] := by probe_cube_42_2
private theorem pair06 : EvenPairCubes peel42 0#3 6#3 :=
  ⟨cube42_06_1, cube42_06_3, cube42_06_5, cube42_06_7⟩

-- Group 5: {2, 4} (43-bit pair)
private theorem cube42_24_1 : NoTagCollisionsFast 42 peel42 2#3 [4#3, 1#3] := by probe_cube_42_2
private theorem cube42_24_3 : NoTagCollisionsFast 42 peel42 2#3 [4#3, 3#3] := by probe_cube_42_2
private theorem cube42_24_5 : NoTagCollisionsFast 42 peel42 2#3 [4#3, 5#3] := by probe_cube_42_2
private theorem cube42_24_7 : NoTagCollisionsFast 42 peel42 2#3 [4#3, 7#3] := by probe_cube_42_2
private theorem pair24 : EvenPairCubes peel42 2#3 4#3 :=
  ⟨cube42_24_1, cube42_24_3, cube42_24_5, cube42_24_7⟩

-- Group 6: {4, 6} (43-bit pair)
private theorem cube42_46_1 : NoTagCollisionsFast 42 peel42 4#3 [6#3, 1#3] := by probe_cube_42_2
private theorem cube42_46_3 : NoTagCollisionsFast 42 peel42 4#3 [6#3, 3#3] := by probe_cube_42_2
private theorem cube42_46_5 : NoTagCollisionsFast 42 peel42 4#3 [6#3, 5#3] := by probe_cube_42_2
private theorem cube42_46_7 : NoTagCollisionsFast 42 peel42 4#3 [6#3, 7#3] := by probe_cube_42_2
private theorem pair46 : EvenPairCubes peel42 4#3 6#3 :=
  ⟨cube42_46_1, cube42_46_3, cube42_46_5, cube42_46_7⟩

-- Group 7: {1, 5} (44-bit pair)
private theorem cube42_15_0 : NoTagCollisionsFast 42 peel42 1#3 [5#3, 0#3] := by probe_cube_42_2
private theorem cube42_15_2 : NoTagCollisionsFast 42 peel42 1#3 [5#3, 2#3] := by probe_cube_42_2
private theorem cube42_15_4 : NoTagCollisionsFast 42 peel42 1#3 [5#3, 4#3] := by probe_cube_42_2
private theorem cube42_15_6 : NoTagCollisionsFast 42 peel42 1#3 [5#3, 6#3] := by probe_cube_42_2
private theorem pair15 : OddPairCubes peel42 1#3 5#3 :=
  ⟨cube42_15_0, cube42_15_2, cube42_15_4, cube42_15_6⟩

-- Group 8: {3, 7} (44-bit pair)
private theorem cube42_37_0 : NoTagCollisionsFast 42 peel42 3#3 [7#3, 0#3] := by probe_cube_42_2
private theorem cube42_37_2 : NoTagCollisionsFast 42 peel42 3#3 [7#3, 2#3] := by probe_cube_42_2
private theorem cube42_37_4 : NoTagCollisionsFast 42 peel42 3#3 [7#3, 4#3] := by probe_cube_42_2
private theorem cube42_37_6 : NoTagCollisionsFast 42 peel42 3#3 [7#3, 6#3] := by probe_cube_42_2
private theorem pair37 : OddPairCubes peel42 3#3 7#3 :=
  ⟨cube42_37_0, cube42_37_2, cube42_37_4, cube42_37_6⟩

-- Group 9: {1, 3} (43-bit pair)
private theorem cube42_13_0 : NoTagCollisionsFast 42 peel42 1#3 [3#3, 0#3] := by probe_cube_42_2
private theorem cube42_13_2 : NoTagCollisionsFast 42 peel42 1#3 [3#3, 2#3] := by probe_cube_42_2
private theorem cube42_13_4 : NoTagCollisionsFast 42 peel42 1#3 [3#3, 4#3] := by probe_cube_42_2
private theorem cube42_13_6 : NoTagCollisionsFast 42 peel42 1#3 [3#3, 6#3] := by probe_cube_42_2
private theorem pair13 : OddPairCubes peel42 1#3 3#3 :=
  ⟨cube42_13_0, cube42_13_2, cube42_13_4, cube42_13_6⟩

-- Group 10: {1, 7} (43-bit pair)
private theorem cube42_17_0 : NoTagCollisionsFast 42 peel42 1#3 [7#3, 0#3] := by probe_cube_42_2
private theorem cube42_17_2 : NoTagCollisionsFast 42 peel42 1#3 [7#3, 2#3] := by probe_cube_42_2
private theorem cube42_17_4 : NoTagCollisionsFast 42 peel42 1#3 [7#3, 4#3] := by probe_cube_42_2
private theorem cube42_17_6 : NoTagCollisionsFast 42 peel42 1#3 [7#3, 6#3] := by probe_cube_42_2
private theorem pair17 : OddPairCubes peel42 1#3 7#3 :=
  ⟨cube42_17_0, cube42_17_2, cube42_17_4, cube42_17_6⟩

-- Group 11: {3, 5} (43-bit pair)
private theorem cube42_35_0 : NoTagCollisionsFast 42 peel42 3#3 [5#3, 0#3] := by probe_cube_42_2
private theorem cube42_35_2 : NoTagCollisionsFast 42 peel42 3#3 [5#3, 2#3] := by probe_cube_42_2
private theorem cube42_35_4 : NoTagCollisionsFast 42 peel42 3#3 [5#3, 4#3] := by probe_cube_42_2
private theorem cube42_35_6 : NoTagCollisionsFast 42 peel42 3#3 [5#3, 6#3] := by probe_cube_42_2
private theorem pair35 : OddPairCubes peel42 3#3 5#3 :=
  ⟨cube42_35_0, cube42_35_2, cube42_35_4, cube42_35_6⟩

-- Group 12: {5, 7} (43-bit pair)
private theorem cube42_57_0 : NoTagCollisionsFast 42 peel42 5#3 [7#3, 0#3] := by probe_cube_42_2
private theorem cube42_57_2 : NoTagCollisionsFast 42 peel42 5#3 [7#3, 2#3] := by probe_cube_42_2
private theorem cube42_57_4 : NoTagCollisionsFast 42 peel42 5#3 [7#3, 4#3] := by probe_cube_42_2
private theorem cube42_57_6 : NoTagCollisionsFast 42 peel42 5#3 [7#3, 6#3] := by probe_cube_42_2
private theorem pair57 : OddPairCubes peel42 5#3 7#3 :=
  ⟨cube42_57_0, cube42_57_2, cube42_57_4, cube42_57_6⟩

private theorem cover42_2 : CubeCover42 peel42 :=
  ⟨pair04, pair26, pair02, pair06, pair24, pair46,
   pair15, pair37, pair13, pair17, pair35, pair57⟩

theorem sufficient : SufficientBits 42 2 :=
  sufficientBits_of_atMostCollisions
    (atMostCollisions_42_2_of_cover
      (atMostCollisions_43_2_of_cubes peel43_sound
        UNSATCube43.cube43_00 UNSATCube43.cube43_01 UNSATCube43.cube43_10 UNSATCube43.cube43_11)
      peel42_sound
      cover42_2)

end UNSATCube42
