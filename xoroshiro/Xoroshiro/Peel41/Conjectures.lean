import Xoroshiro.SATProber
import Xoroshiro.Peel42.Predicates
import Xoroshiro.Peel42.Conjectures

/-!
## 2.1 Exact `k = 41 → k = 42` Lift & 2+1 Reduction

Because `AtMostCollisions 42 2` is proved, no three colliding states at `k = 41`
can share `lo[41]`. Every 3-way collision splits **2+1 on `lo[41]`**: the matched
pair `(u₀, u₁)` lifts to `k = 42` (obeying `peel42`, with distinct 3-bit tags by
`AtMostCollisions 45 1`), while `u₂` sits on the opposite `lo[41]` slice.
(Note: all 28 tag pairs at `k = 42` are SAT—see `Conjecture1_1`—so no pair-level
pruning applies; `TwoPlusOne41` keeps `u42₂ : BitVec 22` unsplit to stay at 56 cubes.)
-/

@[inline] def liftBase41To42 (base41 : BitVec 23) (b41 : BitVec 1) : BitVec 22 :=
  let borrow : BitVec 22 := if (BitVec.extractLsb' 0 1 base41).ult b41 then 1#22 else 0#22
  BitVec.extractLsb' 1 22 base41 - borrow

@[inline] def liftTLo41To42 (base41 : BitVec 23) (b41 : BitVec 1) (tLo41 : BitVec 41) : BitVec 42 :=
  let bit41 := BitVec.extractLsb' 0 1 base41 ^^^ b41
  (bit41.setWidth 42 <<< 41) ||| tLo41.setWidth 42

@[inline] def liftLow41To42 (b41 : BitVec 1) (low41 : BitVec 41) : BitVec 42 :=
  (b41.setWidth 42 <<< 41) ||| low41.setWidth 42

theorem recoverStateFast_41_eq_42 (base41 u : BitVec 23) (tLo41 low41 : BitVec 41) :
    let b41 := BitVec.extractLsb' 0 1 u
    let u42 := BitVec.extractLsb' 1 22 u
    recoverStateFast 41 base41 u tLo41 low41 =
      recoverStateFast 42 (liftBase41To42 base41 b41) u42
        (liftTLo41To42 base41 b41 tLo41) (liftLow41To42 b41 low41) := sorry

def TwoPlusOne41 (b41 : BitVec 1) (t₀ t₁ : BitVec 3) : Prop :=
  ∀ (base41 : BitVec 23) (v₀ v₁ : BitVec 19) (u42₂ : BitVec 22) (tLo41 low41 : BitVec 41),
    let u42₀ := mkU 42 v₀ t₀
    let u42₁ := mkU 42 v₁ t₁
    let u₀ : BitVec 23 := (u42₀.setWidth 23 <<< 1) ||| b41.setWidth 23
    let u₁ : BitVec 23 := (u42₁.setWidth 23 <<< 1) ||| b41.setWidth 23
    let u₂ : BitVec 23 := (u42₂.setWidth 23 <<< 1) ||| (b41 ^^^ 1#1).setWidth 23
    secondOut (recoverStateFast 41 base41 u₁ tLo41 low41) =
      secondOut (recoverStateFast 41 base41 u₀ tLo41 low41) →
    secondOut (recoverStateFast 41 base41 u₂ tLo41 low41) =
      secondOut (recoverStateFast 41 base41 u₀ tLo41 low41) →
    peel42 (liftBase41To42 base41 b41) u42₀ u42₁
      (liftTLo41To42 base41 b41 tLo41) (liftLow41To42 b41 low41) →
    -- Optional once defined: `tight41 base41 u₀ u₂ tLo41 low41 → tight41 base41 u₁ u₂ tLo41 low41 →`
    False

theorem atMostCollisions_41_2_of_twoPlusOne
    (h42 : AtMostCollisions 42 2)
    (h45 : AtMostCollisions 45 1)
    (hcover : ∀ (b41 : BitVec 1) (t₀ t₁ : BitVec 3),
      t₀.ult t₁ = true → TwoPlusOne41 b41 t₀ t₁) :
    AtMostCollisions 41 2 := sorry

/-!
## 2.2 Cross-Parity `tight41` & 41-Bit Cone Invariants
-/

@[irreducible] def tight41 (base41 u₀ u : BitVec 23) (tLo41 low41 : BitVec 41) : Prop :=
  let lo  := combine 41 u low41
  let hi  := rotl (combine 41 (base41 - u) tLo41) 47 - lo
  let t   := hi ^^^ lo
  let lo₀ := combine 41 u₀ low41
  let hi₀ := rotl (combine 41 (base41 - u₀) tLo41) 47 - lo₀
  let t₀  := hi₀ ^^^ lo₀
  let s₀  := (rotl lo₀ 49 ^^^ t₀ ^^^ (t₀ <<< 21)) + rotl t₀ 28
  let s   := (rotl lo 49 ^^^ t ^^^ (t <<< 21)) + rotl t 28
  let t36_43_exp := BitVec.extractLsb' 36 8 t₀ ^^^ (1#8 <<< 7)
  let t19_24_exp := BitVec.extractLsb' 19 6 t₀ ^^^ (1#6 <<< 5)
  let hi8 := t36_43_exp ^^^ BitVec.extractLsb' 36 8 lo
  let b36 := BitVec.extractLsb' 36 1
    ((BitVec.extractLsb' 0 36 hi).setWidth 37 + (BitVec.extractLsb' 0 36 lo).setWidth 37)
  BitVec.extractLsb' 36 8 t = t36_43_exp ∧
  BitVec.extractLsb' 19 6 t = t19_24_exp ∧
  BitVec.extractLsb' 12 8 (base41 - u) =
    hi8 + BitVec.extractLsb' 36 8 lo + b36.setWidth 8 ∧
  BitVec.extractLsb' 47 17 s = BitVec.extractLsb' 47 17 s₀

theorem tight41_sound (base41 u₀ u : BitVec 23) (tLo41 low41 : BitVec 41)
    (hout : secondOut (recoverStateFast 41 base41 u tLo41 low41) =
            secondOut (recoverStateFast 41 base41 u₀ tLo41 low41))
    (hdiff : BitVec.extractLsb' 0 1 u ≠ BitVec.extractLsb' 0 1 u₀) :
    tight41 base41 u₀ u tLo41 low41 := sorry

/-- At `k = 41`, opposite-`lo[41]` collisions match on `S2[0..6]` and `S2[47..63]`,
flip `S2[7]`, and share `carryS2_7` and `carryOut24`. -/
theorem cone_invariants_41 (base41 u₀ u : BitVec 23) (tLo41 low41 : BitVec 41)
    (hout : secondOut (recoverStateFast 41 base41 u tLo41 low41) =
            secondOut (recoverStateFast 41 base41 u₀ tLo41 low41))
    (hdiff : BitVec.extractLsb' 0 1 u ≠ BitVec.extractLsb' 0 1 u₀) :
    let lo₀  := combine 41 u₀ low41
    let t₀   := (rotl (combine 41 (base41 - u₀) tLo41) 47 - lo₀) ^^^ lo₀
    let lo   := combine 41 u low41
    let t    := (rotl (combine 41 (base41 - u) tLo41) 47 - lo) ^^^ lo
    let s2₀  := (rotl lo₀ 49 ^^^ t₀ ^^^ (t₀ <<< 21)) + rotl t₀ 28
    let s2   := (rotl lo 49 ^^^ t ^^^ (t <<< 21)) + rotl t 28
    BitVec.extractLsb' 0 7 s2 = BitVec.extractLsb' 0 7 s2₀ ∧
    BitVec.extractLsb' 7 1 s2 = (BitVec.extractLsb' 7 1 s2₀ ^^^ 1#1) ∧
    BitVec.extractLsb' 47 17 s2 = BitVec.extractLsb' 47 17 s2₀ := sorry

/-!
## 2.3 Contiguous Frontier Conjectures: `(41, 2)` vs. the 2+2 `(41, 3)` Fallback
-/

/-- Primary Contiguous Frontier Conjecture (~65–70% likely TRUE, i.e., `SufficientBits 41 2` is FALSE):
there exists a 2+1 collision at `k = 41` extending a `(42, 1)` pair (`t[25]` unlocks inside `S2[47..63]`). -/
theorem exists_collision_41_3_conjecture :
    ¬ AtMostCollisions 41 2 := sorry

/-- Competing Hypothesis B (~30–35%): `SufficientBits 41 2` holds UNSAT one final time. -/
theorem sufficient_41_2_conjecture :
    SufficientBits 41 2 := sorry

/-- Sub-43 Work-Floor Breaker (`41 + log₂ 3 ≈ 42.58 < 43`):
Given `AtMostCollisions 42 2`, ANY 4-way collision at `k = 41` must split 2+2 on `lo[41]`,
forcing BOTH pairs `(u₀, u₁)` and `(u₂, u₃)` to satisfy `peel42` simultaneously. -/
def TwoPlusTwo41 (t₀ t₁ t₂ t₃ : BitVec 3) : Prop :=
  ∀ (base41 : BitVec 23) (v₀ v₁ v₂ v₃ : BitVec 19) (tLo41 low41 : BitVec 41),
    let u42₀ := mkU 42 v₀ t₀
    let u42₁ := mkU 42 v₁ t₁
    let u42₂ := mkU 42 v₂ t₂
    let u42₃ := mkU 42 v₃ t₃
    let u₀ : BitVec 23 := (u42₀.setWidth 23 <<< 1) ||| 0#23
    let u₁ : BitVec 23 := (u42₁.setWidth 23 <<< 1) ||| 0#23
    let u₂ : BitVec 23 := (u42₂.setWidth 23 <<< 1) ||| 1#23
    let u₃ : BitVec 23 := (u42₃.setWidth 23 <<< 1) ||| 1#23
    secondOut (recoverStateFast 41 base41 u₁ tLo41 low41) =
      secondOut (recoverStateFast 41 base41 u₀ tLo41 low41) →
    secondOut (recoverStateFast 41 base41 u₂ tLo41 low41) =
      secondOut (recoverStateFast 41 base41 u₀ tLo41 low41) →
    secondOut (recoverStateFast 41 base41 u₃ tLo41 low41) =
      secondOut (recoverStateFast 41 base41 u₀ tLo41 low41) →
    peel42 (liftBase41To42 base41 0#1) u42₀ u42₁
      (liftTLo41To42 base41 0#1 tLo41) (liftLow41To42 0#1 low41) →
    peel42 (liftBase41To42 base41 1#1) u42₂ u42₃
      (liftTLo41To42 base41 1#1 tLo41) (liftLow41To42 1#1 low41) →
    tight41 base41 u₀ u₂ tLo41 low41 →
    tight41 base41 u₀ u₃ tLo41 low41 →
    False

theorem atMostCollisions_41_3_of_twoPlusTwo
    (h42 : AtMostCollisions 42 2)
    (hcover : ∀ (t₀ t₁ t₂ t₃ : BitVec 3),
      t₀.ult t₁ = true → t₂.ult t₃ = true → TwoPlusTwo41 t₀ t₁ t₂ t₃) :
    AtMostCollisions 41 3 := sorry

theorem sufficient_41_3_conjecture :
    SufficientBits 41 3 := sorry

/-!
## 2.4 Non-Contiguous 41-Bit Observation Models (`Skip0`, `LoHi`, `Window`)

Any of the four `budget = 2` conjectures below yields the same `2^42` worst-case
brute-force solver as `SufficientBits 41 2` while avoiding the contiguous `lo[41]`
carry-unlock cliff.
-/

-- A. Bit 0 Isolation & `SufficientBitsSkip0 41 2` (strongest 41-bit UNSAT candidate)

theorem lemma0_t0_eq_s1_0 (lo hi : Word) :
    (lo ^^^ hi).getLsbD 0 = (lo + hi).getLsbD 0 := sorry

theorem lemma0_lo0_isolated_in_newLo (lo t : Word) :
    let nextLo (x : Word) := rotl x 49 ^^^ t ^^^ (t <<< 21)
    nextLo (lo ^^^ 1#64) = nextLo lo ^^^ (1#64 <<< 49) := sorry

theorem lemma0_no_carry1_when_s1_odd (lo hi : Word)
    (hodd : (lo + hi).getLsbD 0 = true) :
    let s1 := lo + hi
    let lo' := lo ^^^ 1#64
    let hi' := s1 - lo'
    BitVec.extractLsb' 1 63 (lo' ^^^ hi') = BitVec.extractLsb' 1 63 (lo ^^^ hi) := sorry

def SufficientBitsSkip0 (k budget : Nat) : Prop :=
  ∃ (candidates : BitVec k → Word → Word → List XoroshiroState),
    ∀ s,
      let out := «Xoroshiro128++» s.lo s.hi
      let obs := BitVec.extractLsb' 1 k s.lo
      (candidates obs out.1 out.2).length ≤ budget ∧
      s ∈ candidates obs out.1 out.2

theorem lemma0_drop_bit0_fiber (k budget : Nat) (hk : 1 ≤ k)
    (h : SufficientBits k budget) :
    SufficientBitsSkip0 (k - 1) (2 * budget) := sorry

/-- Target 2.4A: drop `lo[0]` instead of `lo[41]`. Each `lo[0]` fiber fixes all 42 bits `lo[0..41]`,
preserving the full 9-bit Phase 1 lock (`t[36..44]`), keeping `t[25]` pinned, and forcing a 2+1
`peel42` split on `lo[0]`. -/
theorem sufficient_skip0_41_2_conjecture :
    SufficientBitsSkip0 41 2 := sorry


-- B. Joint `(s.lo, s.hi)` Windows (zero-redundancy `(17, 24)` and `(16, 25)` splits)

def SufficientBitsLoHi (kLo kHi budget : Nat) : Prop :=
  ∃ (candidates : BitVec kLo → BitVec kHi → Word → Word → List XoroshiroState),
    ∀ s,
      let out := «Xoroshiro128++» s.lo s.hi
      let obsLo := BitVec.extractLsb' 1 kLo s.lo
      let obsHi := BitVec.extractLsb' 1 kHi s.hi
      (candidates obsLo obsHi out.1 out.2).length ≤ budget ∧
      s ∈ candidates obsLo obsHi out.1 out.2

/-- Requires `17 ≤ kLo` so `lo[0..17]` pins `S1[0] = diff[17]` and forces `hi[0]` via `lemma0_t0_eq_s1_0`,
cascading by `+17` bits per round up to `max (kLo + 1) (18 + kHi)`. -/
theorem conj1_cascade_bootstrap (kLo kHi : Nat) (hkLo : 17 ≤ kLo) (s₀ s₁ : XoroshiroState)
    (hout1 : («Xoroshiro128++» s₀.lo s₀.hi).1 = («Xoroshiro128++» s₁.lo s₁.hi).1)
    (hlo0 : s₀.lo.getLsbD 0 = s₁.lo.getLsbD 0)
    (hlo : BitVec.extractLsb' 1 kLo s₀.lo = BitVec.extractLsb' 1 kLo s₁.lo)
    (hhi : BitVec.extractLsb' 1 kHi s₀.hi = BitVec.extractLsb' 1 kHi s₁.hi) :
    let K := min 64 (max (kLo + 1) (18 + kHi))
    s₀.hi.getLsbD 0 = s₁.hi.getLsbD 0 ∧
    BitVec.extractLsb' 0 K s₀.lo = BitVec.extractLsb' 0 K s₁.lo := sorry

/-- Collapse lemma: any `(kLo, kHi)` split with `kLo > 17` wastes `kLo - 17` overlapping bits
(e.g. `(21, 20)` collapses to `k = 38`, and `(27, 14)` collapses to `k = 32`). -/
theorem sufficientBitsLoHi_implies_contiguous (kLo kHi budget : Nat)
    (hK : max (kLo + 1) (kHi + 18) ≤ 64)
    (h : SufficientBitsLoHi kLo kHi budget) :
    SufficientBits (max (kLo + 1) (kHi + 18)) budget := sorry

/-- Target 2.4B: unique zero-redundancy `kLo ≥ 17` point (lifts to `k = 42` per `lo[0]` fiber). -/
theorem sufficient_lohi_17_24_4 (h42 : SufficientBits 42 2) :
    SufficientBitsLoHi 17 24 4 := sorry

theorem sufficient_lohi_17_24_2_conjecture :
    SufficientBitsLoHi 17 24 2 := sorry

/-- Target 2.4C: zero-redundancy 2-bit fiber point (two-round cascade lifts to `k = 43`
per `(lo[0], hi[0])` fiber). -/
theorem sufficient_lohi_16_25_2_conjecture :
    SufficientBitsLoHi 16 25 2 := sorry


-- C. Two-Sided `s.lo` Windows (tightened `(39, 2)` split)

def SufficientBitsWindow (loW hiW budget : Nat) : Prop :=
  ∃ (candidates : BitVec loW → BitVec hiW → Word → Word → List XoroshiroState),
    ∀ s,
      let out := «Xoroshiro128++» s.lo s.hi
      let obsLo := BitVec.extractLsb' 1 loW s.lo
      let obsHi := BitVec.extractLsb' (64 - hiW) hiW s.lo
      (candidates obsLo obsHi out.1 out.2).length ≤ budget ∧
      s ∈ candidates obsLo obsHi out.1 out.2

theorem conj2_high_window_lock (loW hiW : Nat) (hhi : 2 ≤ hiW) (s₀ s₁ : XoroshiroState)
    (hwinHi : BitVec.extractLsb' (64 - hiW) hiW s₀.lo =
              BitVec.extractLsb' (64 - hiW) hiW s₁.lo) :
    BitVec.extractLsb' 47 2 (rotl s₀.lo 49) = BitVec.extractLsb' 47 2 (rotl s₁.lo 49) := sorry

/-- Target 2.4D: keeps `15 < 17` residual DoF and `t[36..42]` locked per `lo[0]` fiber,
while `lo[62..63]` seals `S1[45..46]` and `newLo[47..48]`. -/
theorem sufficient_window_39_2_2_conjecture :
    SufficientBitsWindow 39 2 2 := sorry
