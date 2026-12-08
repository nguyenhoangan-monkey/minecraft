module

import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Nodup
import Std.Tactic.BVDecide

public import Xoroshiro.WorldToDecoration
import Xoroshiro.ReverseFuncs

open BitVec

/-! ## Part 1: 45 low bits of `lo` uniquely determine the state -/


@[expose] public def maskLow (n : Nat) : Word :=
  ((1 : Word) <<< n) - 1

public theorem maskLow_45 : maskLow 45 = 0x1fffffffffff#64 := by
  unfold maskLow
  decide

@[expose] public def xorDiff (s : XoroshiroState) : Word :=
  s.hi ^^^ s.lo

@[expose] public def nextLo (s : XoroshiroState) : Word :=
  let t := xorDiff s
  rotl s.lo 49 ^^^ t ^^^ (t <<< 21)

@[expose] public def nextHi (s : XoroshiroState) : Word :=
  rotl (xorDiff s) 28

def firstOut (s : XoroshiroState) : Word :=
  rotl (s.lo + s.hi) 17 + s.lo

@[expose] public def secondOut (s : XoroshiroState) : Word :=
  rotl (nextLo s + nextHi s) 17 + nextLo s

theorem firstOut_eq_step (s : XoroshiroState) :
    firstOut s = (next64Twice s).1 := by
  unfold firstOut
  rfl

theorem secondOut_eq_step (s : XoroshiroState) :
    secondOut s = (next64Twice s).2 := by
  unfold secondOut nextLo nextHi xorDiff
  rfl

/-- Rotating left by 47 inverts the scrambler's 17-bit left rotation (`17 + 47 = 64`). -/
@[expose] public def recoverHi (out lo : Word) : Word :=
  rotl (out - lo) 47 - lo

@[expose] public def recoverState (out lo : Word) : XoroshiroState where
  lo := lo
  hi := recoverHi out lo

theorem recoverHi_firstOut (s : XoroshiroState) :
    recoverHi (firstOut s) s.lo = s.hi := by
  unfold firstOut recoverHi rotl
  bv_decide

/-- SAT query on the fiber of states sharing first output `o`. -/
theorem lo_eq_of_shared_out
    (o lo₁ lo₂ : Word)
    (hmask : lo₁ &&& maskLow 45 = lo₂ &&& maskLow 45)
    (hout₂ : secondOut (recoverState o lo₁) = secondOut (recoverState o lo₂)) :
    lo₁ = lo₂ := by
  rw [maskLow_45] at hmask
  unfold secondOut nextLo nextHi xorDiff recoverState recoverHi rotl at hout₂
  bv_decide (timeout := 300)

def uniqueStateGivenMask (m : Word) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo &&& m = s₂.lo &&& m →
    s₁ = s₂

theorem uniqueState_maskLow45 : uniqueStateGivenMask (maskLow 45) := by
  intro ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ hstep hmask
  let s₁ : XoroshiroState := ⟨lo₁, hi₁⟩
  let s₂ : XoroshiroState := ⟨lo₂, hi₂⟩

  -- 1. Extract equality of both 64-bit outputs from `next64Twice`.
  have hout₁ : firstOut s₁ = firstOut s₂ := by
    rw [firstOut_eq_step, firstOut_eq_step]
    exact congrArg Prod.fst hstep
  have hout₂ : secondOut s₁ = secondOut s₂ := by
    rw [secondOut_eq_step, secondOut_eq_step]
    exact congrArg Prod.snd hstep

  -- 2. Express both `hi` components in terms of the shared first output `o`.
  let o := firstOut s₁
  have hhi₁ : hi₁ = recoverHi o lo₁ :=
    (recoverHi_firstOut s₁).symm
  have hhi₂ : hi₂ = recoverHi o lo₂ := by
    rw [show o = firstOut s₂ from hout₁]
    exact (recoverHi_firstOut s₂).symm

  -- 3. Rewrite both states into `recoverState` form and apply the 45-bit SAT theorem.
  have hstate₁ : recoverState o lo₁ = s₁ := by
    dsimp [recoverState, s₁]
    rw [← hhi₁]
  have hstate₂ : recoverState o lo₂ = s₂ := by
    dsimp [recoverState, s₂]
    rw [← hhi₂]
  have hlo : lo₁ = lo₂ := by
    apply lo_eq_of_shared_out o lo₁ lo₂ hmask
    rw [hstate₁, hstate₂]
    exact hout₂

  -- 4. Equal `lo` components imply equal `hi` components, completing state equality.
  have hhi : hi₁ = hi₂ := by
    rw [hhi₁, hhi₂, hlo]
  rw [hlo, hhi]



/-! ## Part 2: Ablation proof, dropping any bit `x < 45` allows collisions -/
-- i lo₁ hi₁ lo₂ hi₂
@[expose] public def ablationCounterexamples : List (Nat × Word × Word × Word × Word) := [
  (0,  8950732263141256917,  9815270573203259391,  1422824748503117524, 17343376258706178048),
  (1,  9915771009739834323,  8530931212483174302, 17077796239026209745,  1369132816257392545),
  (2,   590592029872495829, 17779721390959624190, 17424765962006699217,   945981974224306178),
  (3,  1946197171633756597, 16501404036174991304,  4425921347710458301, 14020675778885734335),
  (4,  5033361160478673139, 14108009906976063482,  5471441777356720355, 13672177747621838858),
  (5, 11724677229120824373,  6718917699806953439,  6882779864116208661, 11565355605184217088),
  (6,   386238949236271094, 18056582122281369535,  3749266786603100086, 14702676563791446016),
  (7,  8679200783667368898,  9765544462647074783,  4797731223571600194, 13664917297026605152),
  (8, 12328997116400248985,  6134593713193222272, 17432842131606219161,   994680961721040767),
  (9,  4062365707567050662,   178978379063869344, 14410617304473873830,  8349449499010384288),
  (10, 10085802274771797632,  8350758610267930111,  4686162243415016064, 13894555025684693504),
  (11,  1232940851323230954, 17170552484903516415, 16873027563506651882,  1818717561968132352),
  (12,  6528499418377653611, 12345775032885054051,  8701838082304810347,  9595959035396356706),
  (13,   113383356204303048,   780956986060578816, 15402611509917901512,  2785575491384377343),
  (14, 14430504510985637483,  5300867680171992918,  5659638683565346411, 11765816677286012757),
  (15,  8421385121073649519,  5804693717907636223,  6735455563693053807, 12102322156337364992),
  (16,  2418998996794394705,  3728102034283618304,  3844634569461844049, 11525827621734703103),
  (17,  5604216698595873434, 17796586715593105599,  2352441845773800090,  2601642303778906304),
  (18,  6802610331258875036,  7377221824505948879,  2385775365459176604, 11793949750593825489),
  (19,  2017435609709411276,  9691219656529615825, 16472196010592697292, 13683093048285928397),
  (20,  2930497079534938966, 15127654415761145855, 17510408291936627542,   547631967464587271),
  (21,  8479784448247203199,  1742917743528640508,   894702328962614655,  9327916994908913676),
  (22,  7088104528842843400,  4786751195803295756, 11982356239519835400, 18339206218658619372),
  (23, 15277766810954300213,   264806062342832660, 13545816094889933621,  1996769992142520788),
  (24,  3489570229188308257,  9829560566770827202, 18370800404143025441, 13395101668237901890),
  (25, 12259619694146936338, 16728523272177582010,  9217543698940878354,  1323878402872049850),
  (26, 14089125585127457573,  9218989593623883239,  9471141564163277605, 13837008847010098151),
  (27, 17408047906742231642,  9014516486672220185,  9728495748535444058, 16693986497723890713),
  (28,  9647105164879854496, 16341204967371048737,  8081717266544065440, 17906604808668708641),
  (29,  2532131029414655454,  9158842845707107193, 10847499975236072926,   843551196143684473),
  (30,  8164575481160516709,  8218674307883069497,  6821975025549034597,  9561144269234769977),
  (31,  4259404388867078178, 11110183962658472858, 17183644606033131554, 16632729952562693018),
  (32, 14133181621467078168,  8953143450134353225,  4521972246782139928,   117682078817981769),
  (33,   891772630993515550,   437844396293990012,  6541995751777023006, 13234322241438656124),
  (34, 16170479077773743414, 16828094090347369164, 13246200377534518582,  1305510289864610508),
  (35, 13690931951584255271,  7164680718428172283, 15217194862785436967,  5638546900253437947),
  (36,  8182066677753016696,  9372995020124086825,  8490000370993951096,  9065058977535517225),
  (37, 14351478796582469775,  9660057529839862691, 13450477258692706447, 10561065941825831843),
  (38,  6844876883323053727,  8935034695394890727, 15346757911246333599,   433229540755346407),
  (39,  9655712893247298275,  8230570886288543434,  8935804906181892835,  8950484365816008394),
  (40, 14771358404552247518,  8669949366855486227, 13042575381479114974, 10398745579496360723),
  (41,  8643534939308516157,  1974295143414179055,   577801311943746365, 10040090307442975983),
  (42,  6921347895498767219,  3762280164149706755, 13831668524908149619, 15298650886887456771),
  (43,  2302136826584828845,  3715101355401924291, 13836779062048000941, 10627255928800267971),
  (44,  6924065234078939308, 14771697183996347724,  2305535855280273580,   943517725668246860),
]

@[expose] public def checkAblation (x : Nat) : Bool :=
  match ablationCounterexamples[x]? with
  | none => false
  | some (i, lo₁, hi₁, lo₂, hi₂) =>
    let m := maskLow 45 ^^^ (1#64 <<< x)
    (i == x) &&
    (next64Twice ⟨lo₁, hi₁⟩ == next64Twice ⟨lo₂, hi₂⟩) &&
    (lo₁ &&& m == lo₂ &&& m) && !(lo₁ == lo₂)

def removeBit (m : Word) (x : Nat) : Word :=
  m &&& ~~~(1#64 <<< x)

public theorem ablation_all_ok : (List.range 45).all checkAblation = true := by
  decide

/-- Backward/contrapositive direction: dropping any bit `x < 45` yields a collision. -/
theorem not_uniqueState_removeBit {x : Nat} (hx : x < 45) :
    ¬ uniqueStateGivenMask (removeBit (maskLow 45) x) := by
  have hmask : removeBit (maskLow 45) x = maskLow 45 ^^^ (1#64 <<< x) := by
    rw [removeBit, maskLow_45]
    interval_cases x <;> decide
  rw [hmask]
  have h := List.all_eq_true.1 ablation_all_ok x (List.mem_range.2 hx)
  unfold checkAblation at h
  split at h
  · contradiction
  · next i lo₁ hi₁ lo₂ hi₂ _ =>
    intro hd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact h.2 (congrArg XoroshiroState.lo (hd ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ h.1.1.2 h.1.2))



/-! ## Part 3: Exact Optimality Within the Low-45-Bit Window -/

def SubmaskOf (m₁ m₂ : Word) : Prop :=
  m₁ &&& m₂ = m₁

/-- Observing strictly more bits preserves state uniqueness. -/
theorem uniqueState_of_submask {m₁ m₂ : Word}
    (hsub : SubmaskOf m₁ m₂) (hu : uniqueStateGivenMask m₁) :
    uniqueStateGivenMask m₂ := by
  intro s₁ s₂ hstep hm₂
  apply hu s₁ s₂ hstep
  calc s₁.lo &&& m₁
      = s₁.lo &&& (m₁ &&& m₂) := by rw [hsub]
    _ = (s₁.lo &&& m₂) &&& m₁ := by bv_decide
    _ = (s₂.lo &&& m₂) &&& m₁ := by rw [hm₂]
    _ = s₂.lo &&& (m₁ &&& m₂) := by bv_decide
    _ = s₂.lo &&& m₁          := by rw [hsub]

/-- A submask of `maskLow 45` equals `maskLow 45` iff none of bits `0..44` are missing. -/
theorem eq_maskLow45_of_all_low_bits {m : Word}
    (hsub : SubmaskOf m (maskLow 45))
    (hall : ∀ i < 45, m.getLsbD i = true) :
    m = maskLow 45 := by
  rw [SubmaskOf, maskLow_45] at *
  have h0  := hall 0  (by decide); have h1  := hall 1  (by decide); have h2  := hall 2  (by decide)
  have h3  := hall 3  (by decide); have h4  := hall 4  (by decide); have h5  := hall 5  (by decide)
  have h6  := hall 6  (by decide); have h7  := hall 7  (by decide); have h8  := hall 8  (by decide)
  have h9  := hall 9  (by decide); have h10 := hall 10 (by decide); have h11 := hall 11 (by decide)
  have h12 := hall 12 (by decide); have h13 := hall 13 (by decide); have h14 := hall 14 (by decide)
  have h15 := hall 15 (by decide); have h16 := hall 16 (by decide); have h17 := hall 17 (by decide)
  have h18 := hall 18 (by decide); have h19 := hall 19 (by decide); have h20 := hall 20 (by decide)
  have h21 := hall 21 (by decide); have h22 := hall 22 (by decide); have h23 := hall 23 (by decide)
  have h24 := hall 24 (by decide); have h25 := hall 25 (by decide); have h26 := hall 26 (by decide)
  have h27 := hall 27 (by decide); have h28 := hall 28 (by decide); have h29 := hall 29 (by decide)
  have h30 := hall 30 (by decide); have h31 := hall 31 (by decide); have h32 := hall 32 (by decide)
  have h33 := hall 33 (by decide); have h34 := hall 34 (by decide); have h35 := hall 35 (by decide)
  have h36 := hall 36 (by decide); have h37 := hall 37 (by decide); have h38 := hall 38 (by decide)
  have h39 := hall 39 (by decide); have h40 := hall 40 (by decide); have h41 := hall 41 (by decide)
  have h42 := hall 42 (by decide); have h43 := hall 43 (by decide); have h44 := hall 44 (by decide)
  bv_decide


theorem uniqueState_iff_eq_maskLow45 {m : Word}
    (hwin : SubmaskOf m (maskLow 45)) :
    uniqueStateGivenMask m ↔ m = maskLow 45 := by
  constructor
  · intro hu
    apply eq_maskLow45_of_all_low_bits hwin
    intro x hx
    by_contra hnot
    have hbit : m.getLsbD x = false := Bool.eq_false_iff.mpr hnot
    have hsub : SubmaskOf m (removeBit (maskLow 45) x) := by
      rw [SubmaskOf, removeBit, maskLow_45] at *
      interval_cases x <;> bv_decide
    exact not_uniqueState_removeBit hx (uniqueState_of_submask hsub hu)
  · rintro rfl
    exact uniqueState_maskLow45

theorem upper_bit_redundant {x : Nat} (hx_lo : 45 ≤ x) (hx_hi : x < 64) :
    uniqueStateGivenMask (maskLow 45 ||| (1#64 <<< x)) ∧
    uniqueStateGivenMask (removeBit (maskLow 45 ||| (1#64 <<< x)) x) := by
  have h_add : SubmaskOf (maskLow 45) (maskLow 45 ||| (1#64 <<< x)) := by
    rw [SubmaskOf, maskLow_45]
    interval_cases x <;> bv_decide
  have h_rem : removeBit (maskLow 45 ||| (1#64 <<< x)) x = maskLow 45 := by
    rw [removeBit, maskLow_45]
    interval_cases x <;> bv_decide
  exact ⟨uniqueState_of_submask h_add uniqueState_maskLow45,
         h_rem.symm ▸ uniqueState_maskLow45⟩



-- # but we can make a prober!
@[expose] public def AtMostCollisions (k B : Nat) : Prop :=
  ∀ (o : Word) (lo : Fin (B + 1) → Word),
    (∀ i : Fin (B + 1), BitVec.extractLsb' 0 k (lo i) = BitVec.extractLsb' 0 k (lo 0)) →
    (∀ i : Fin (B + 1), secondOut (recoverState o (lo i)) = secondOut (recoverState o (lo 0))) →
    ∃ i j : Fin (B + 1), i ≠ j ∧ lo i = lo j

theorem recoverState_firstOut (s : XoroshiroState) :
    recoverState («Xoroshiro128++» s.lo s.hi).1 s.lo = s := by
  cases s with
  | mk lo hi =>
    dsimp only [recoverState, recoverHi, «Xoroshiro128++», rotl]
    congr 1
    bv_decide

-- 1. Factored QF_BV form (`NoStrictCollisionsFast`)

@[expose] public def combine (k : Nat) (u : BitVec (64 - k)) (low : BitVec k) : Word :=
  (u.setWidth 64 <<< k) ||| low.setWidth 64

@[expose] public def recoverStateFast (k : Nat) (base u : BitVec (64 - k)) (tLo low : BitVec k) : XoroshiroState :=
  let lo := combine k u low
  let diff := combine k (base - u) tLo
  ⟨lo, rotl diff 47 - lo⟩

@[expose] public def WithAllP {k : Nat}
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop)
    (base u : BitVec (64 - k)) (tLo low : BitVec k) :
    List (BitVec (64 - k)) → Prop → Prop
  | [], Q => Q
  | v :: vs, Q => P base v u tLo low → WithAllP P base u tLo low vs Q

/-- Combine the 19 free high bits `v` with a fixed `(45 - k)`-bit tag (`lo[k..44]`). -/
@[expose] public def mkU (k : Nat) (v : BitVec 19) (tag : BitVec (45 - k)) : BitVec (64 - k) :=
  (v.setWidth (64 - k) <<< (45 - k)) ||| tag.setWidth (64 - k)

/-- Tag-indexed tail: quantifies over `BitVec 19` with zero `<` comparators. -/
@[expose] public def NoStrictTailFast (k : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop)
    (base u₀ : BitVec (64 - k)) (seen : List (BitVec (64 - k)))
    (tLo low : BitVec k) : List (BitVec (45 - k)) → Prop
  | [] => False
  | t :: ts =>
    ∀ v : BitVec 19,
      let u := mkU k v t
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      WithAllP P base u tLo low seen
        (NoStrictTailFast k P base u₀ (u :: seen) tLo low ts)

/-- Single tag-cube statement for a concrete starting tag `t₀` and tail `ts`. -/
@[expose] public def NoTagCollisionsFast (k : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop)
    (t₀ : BitVec (45 - k)) (ts : List (BitVec (45 - k))) : Prop :=
  ∀ (base : BitVec (64 - k)) (v₀ : BitVec 19) (tLo low : BitVec k),
    let u₀ := mkU k v₀ t₀
    NoStrictTailFast k P base u₀ [u₀] tLo low ts

theorem shiftLeft_toNat_of_le {k : Nat} (hk : k ≤ 64) (x : BitVec (64 - k)) :
    (x.setWidth 64 <<< k).toNat = x.toNat * 2 ^ k := by
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hle : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : x.toNat * 2 ^ k < 2 ^ 64 := by
    calc x.toNat * 2 ^ k
      _ < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right x.isLt (Nat.pow_pos (by decide))
      _ = 2 ^ 64 := hpow
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle), Nat.mod_eq_of_lt hmul]

theorem combine_toNat {k : Nat} (hk : k ≤ 64) (u : BitVec (64 - k)) (low : BitVec k) :
    (combine k u low).toNat = u.toNat * 2 ^ k + low.toNat := by
  have hle : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hlow : (low.setWidth 64).toNat = low.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low.isLt hle)]
  unfold combine
  rw [BitVec.toNat_or, shiftLeft_toNat_of_le hk, hlow, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt low.isLt u.toNat).symm

theorem combine_extract {k : Nat} (hk : k ≤ 64) (w : Word) :
    combine k (BitVec.extractLsb' k (64 - k) w) (BitVec.extractLsb' 0 k w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [combine_toNat hk]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  have hdiv : w.toNat / 2 ^ k < 2 ^ (64 - k) :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_of_le hk]; exact w.isLt)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mul_comm, Nat.div_add_mod]

theorem shiftLeft_add {k : Nat} (hk : k ≤ 64) (x y : BitVec (64 - k)) :
    ((x + y).setWidth 64 <<< k) = (x.setWidth 64 <<< k) + (y.setWidth 64 <<< k) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [shiftLeft_toNat_of_le hk, BitVec.toNat_add, BitVec.toNat_add,
      shiftLeft_toNat_of_le hk, shiftLeft_toNat_of_le hk]
  rw [← Nat.mul_mod_mul_right, Nat.add_mul, hpow]

theorem word_eq_sub_of_add_eq (x y z : Word) (h : x + y = z) : x = z - y := by
  bv_decide

theorem shiftLeft_sub {k : Nat} (hk : k ≤ 64) (a b : BitVec (64 - k)) :
    ((a - b).setWidth 64 <<< k) = (a.setWidth 64 <<< k) - (b.setWidth 64 <<< k) := by
  have h : ((a - b).setWidth 64 <<< k) + (b.setWidth 64 <<< k) = (a.setWidth 64 <<< k) := by
    rw [← shiftLeft_add hk, BitVec.sub_add_cancel]
  exact word_eq_sub_of_add_eq _ _ _ h

theorem recoverState_eq_mk (o lo : Word) :
    recoverState o lo = ⟨lo, rotl (o - lo) 47 - lo⟩ := by
  dsimp only [recoverState, recoverHi, rotl]

theorem word_sub_combine (o l s tLo u : Word)
    (ht : o - l = s + tLo) : o - (u + l) = (s - u) + tLo := by
  bv_decide

theorem combine_eq_add {k : Nat} (hk : k ≤ 64) (u : BitVec (64 - k)) (low : BitVec k) :
    combine k u low = (u.setWidth 64 <<< k) + low.setWidth 64 := by
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hle : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hsum : u.toNat * 2 ^ k + low.toNat < 2 ^ 64 := by
    calc u.toNat * 2 ^ k + low.toNat
      _ < u.toNat * 2 ^ k + 2 ^ k := Nat.add_lt_add_left low.isLt _
      _ = (u.toNat + 1) * 2 ^ k := (Nat.succ_mul u.toNat (2 ^ k)).symm
      _ ≤ 2 ^ (64 - k) * 2 ^ k := Nat.mul_le_mul_right _ u.isLt
      _ = 2 ^ 64 := hpow
  apply BitVec.eq_of_toNat_eq
  rw [combine_toNat hk, BitVec.toNat_add, shiftLeft_toNat_of_le hk, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low.isLt hle), Nat.mod_eq_of_lt hsum]

public theorem recoverStateFast_eq_recoverState {k : Nat} (hk : k ≤ 64)
    (o w : Word) {low : BitVec k} (hlow : BitVec.extractLsb' 0 k w = low) :
    recoverStateFast k
      (BitVec.extractLsb' k (64 - k) (o - low.setWidth 64))
      (BitVec.extractLsb' k (64 - k) w)
      (BitVec.extractLsb' 0 k (o - low.setWidth 64))
      low = recoverState o w := by
  rw [recoverState_eq_mk]
  dsimp only [recoverStateFast]
  have hw : combine k (BitVec.extractLsb' k (64 - k) w) low = w := by
    rw [← hlow]; exact combine_extract hk w
  have ht : o - low.setWidth 64 =
      ((BitVec.extractLsb' k (64 - k) (o - low.setWidth 64)).setWidth 64 <<< k) +
      (BitVec.extractLsb' 0 k (o - low.setWidth 64)).setWidth 64 :=
    (combine_extract hk (o - low.setWidth 64)).symm.trans (combine_eq_add hk _ _)
  have hdiff : combine k
      (BitVec.extractLsb' k (64 - k) (o - low.setWidth 64) - BitVec.extractLsb' k (64 - k) w)
      (BitVec.extractLsb' 0 k (o - low.setWidth 64)) = o - w := by
    conv_rhs => rw [← hw]
    rw [combine_eq_add hk, combine_eq_add hk, shiftLeft_sub hk]
    exact (word_sub_combine _ _ _ _ _ ht).symm
  rw [hw, hdiff]

theorem withAllP_apply {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u : BitVec (64 - k)} {tLo low : BitVec k} {Q : Prop} :
    ∀ {seen : List (BitVec (64 - k))},
      (∀ v ∈ seen, P base v u tLo low) →
      WithAllP P base u tLo low seen Q → Q
  | [], _, hQ => hQ
  | v :: _, hall, hQ =>
      withAllP_apply (fun w hw => hall w (List.mem_cons.mpr (Or.inr hw)))
        (hQ (hall v (List.mem_cons.mpr (Or.inl rfl))))

theorem mkU_toNat {k : Nat} (hk : k ≤ 45) (v : BitVec 19) (tag : BitVec (45 - k)) :
    (mkU k v tag).toNat = v.toNat * 2 ^ (45 - k) + tag.toNat := by
  have hadd : 19 + (45 - k) = 64 - k := by omega
  have hpow : 2 ^ 19 * 2 ^ (45 - k) = 2 ^ (64 - k) := by
    rw [← Nat.pow_add, hadd]
  have hle19 : 2 ^ 19 ≤ 2 ^ (64 - k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle45 : 2 ^ (45 - k) ≤ 2 ^ (64 - k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : v.toNat * 2 ^ (45 - k) < 2 ^ (64 - k) := by
    calc v.toNat * 2 ^ (45 - k)
      _ < 2 ^ 19 * 2 ^ (45 - k) := Nat.mul_lt_mul_of_pos_right v.isLt (Nat.pow_pos (by decide))
      _ = 2 ^ (64 - k) := hpow
  have hv : (v.setWidth (64 - k) <<< (45 - k)).toNat = v.toNat * 2 ^ (45 - k) := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt hle19), Nat.mod_eq_of_lt hmul]
  have htag : (tag.setWidth (64 - k)).toNat = tag.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le tag.isLt hle45)]
  unfold mkU
  rw [BitVec.toNat_or, hv, htag, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt tag.isLt v.toNat).symm

theorem mkU_extract {k : Nat} (hk : k ≤ 45) (u : BitVec (64 - k)) :
    mkU k (BitVec.extractLsb' (45 - k) 19 u) (BitVec.extractLsb' 0 (45 - k) u) = u := by
  apply BitVec.eq_of_toNat_eq
  rw [mkU_toNat hk]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  have hdiv : u.toNat / 2 ^ (45 - k) < 2 ^ 19 :=
    Nat.div_lt_of_lt_mul (by
      rw [← Nat.pow_add, show (45 - k) + 19 = 64 - k by omega]
      exact u.isLt)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mul_comm, Nat.div_add_mod]

theorem mod_45_eq {k : Nat} (hk : k ≤ 45) (n : Nat) :
    n % 2 ^ 45 = ((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k := by
  have hpow : 2 ^ k * 2 ^ (45 - k) = 2 ^ 45 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hpow' : 2 ^ (45 - k) * 2 ^ k = 2 ^ 45 := by
    rw [Nat.mul_comm, hpow]
  have hlt : ((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k < 2 ^ 45 := by
    have h1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h2 : (n / 2 ^ k) % 2 ^ (45 - k) < 2 ^ (45 - k) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    calc ((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k
      _ < ((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + 2 ^ k := Nat.add_lt_add_left h1 _
      _ = ((n / 2 ^ k) % 2 ^ (45 - k) + 1) * 2 ^ k := (Nat.succ_mul _ _).symm
      _ ≤ 2 ^ (45 - k) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 ^ 45 := hpow'
  have hdecomp : n = 2 ^ 45 * ((n / 2 ^ k) / 2 ^ (45 - k)) +
      (((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k) := by
    have hd1 := Nat.div_add_mod n (2 ^ k)
    have hd2 := Nat.div_add_mod (n / 2 ^ k) (2 ^ (45 - k))
    calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hd1.symm
      _ = 2 ^ k * (2 ^ (45 - k) * ((n / 2 ^ k) / 2 ^ (45 - k)) +
            (n / 2 ^ k) % 2 ^ (45 - k)) + n % 2 ^ k := by rw [hd2]
      _ = (2 ^ k * 2 ^ (45 - k)) * ((n / 2 ^ k) / 2 ^ (45 - k)) +
            (((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) ((n / 2 ^ k) % 2 ^ (45 - k)),
              Nat.add_assoc]
      _ = 2 ^ 45 * ((n / 2 ^ k) / 2 ^ (45 - k)) +
            (((n / 2 ^ k) % 2 ^ (45 - k)) * 2 ^ k + n % 2 ^ k) := by rw [hpow]
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem extractLsb'_0_45_eq_of_low_tag {k : Nat} (hk : k ≤ 45) (w₁ w₂ : Word)
    (hlow : BitVec.extractLsb' 0 k w₁ = BitVec.extractLsb' 0 k w₂)
    (htag : BitVec.extractLsb' 0 (45 - k) (BitVec.extractLsb' k (64 - k) w₁) =
            BitVec.extractLsb' 0 (45 - k) (BitVec.extractLsb' k (64 - k) w₂)) :
    BitVec.extractLsb' 0 45 w₁ = BitVec.extractLsb' 0 45 w₂ := by
  have hdiv : ∀ w : Word, w.toNat / 2 ^ k < 2 ^ (64 - k) := fun w =>
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]; exact w.isLt)
  have hlowN : w₁.toNat % 2 ^ k = w₂.toNat % 2 ^ k := by
    have h := congrArg BitVec.toNat hlow
    simpa [BitVec.extractLsb', Nat.shiftRight_eq_div_pow] using h
  have htagN : (w₁.toNat / 2 ^ k) % 2 ^ (45 - k) = (w₂.toNat / 2 ^ k) % 2 ^ (45 - k) := by
    have h := congrArg BitVec.toNat htag
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_zero, Nat.div_one] at h
    rwa [Nat.mod_eq_of_lt (hdiv w₁), Nat.mod_eq_of_lt (hdiv w₂)] at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  rw [mod_45_eq hk w₁.toNat, mod_45_eq hk w₂.toNat, hlowN, htagN]

theorem lo_eq_of_tag_eq {k : Nat} (hk : k ≤ 45) (o lo₁ lo₂ : Word)
    (hlow : BitVec.extractLsb' 0 k lo₁ = BitVec.extractLsb' 0 k lo₂)
    (htag : BitVec.extractLsb' 0 (45 - k) (BitVec.extractLsb' k (64 - k) lo₁) =
            BitVec.extractLsb' 0 (45 - k) (BitVec.extractLsb' k (64 - k) lo₂))
    (hout : secondOut (recoverState o lo₁) = secondOut (recoverState o lo₂)) :
    lo₁ = lo₂ := by
  have hrec : ∀ x : Word, TreeSearch.recoverHi o x = (recoverState o x).hi := by
    clear hk hlow htag hout lo₁ lo₂
    intro x
    dsimp only [TreeSearch.recoverHi, recoverState, recoverHi, rotl]
  apply TreeSearch.lo_eq_of_o2 o lo₁ lo₂ (extractLsb'_0_45_eq_of_low_tag hk lo₁ lo₂ hlow htag)
  rw [hrec lo₁, hrec lo₂]
  exact hout

theorem noStrictTailFast_false_of_mem {k : Nat} (hk : k ≤ 45)
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u₀ : BitVec (64 - k)} {tLo low : BitVec k}
    {L : List (BitVec (64 - k))}
    (hout : ∀ u ∈ L, secondOut (recoverStateFast k base u tLo low) =
                     secondOut (recoverStateFast k base u₀ tLo low))
    (hPL : ∀ v ∈ L, ∀ u ∈ L, P base v u tLo low) :
    ∀ (seen : List (BitVec (64 - k))) (ts : List (BitVec (45 - k))),
      (∀ v ∈ seen, v ∈ L) →
      (∀ t ∈ ts, ∃ u ∈ L, BitVec.extractLsb' 0 (45 - k) u = t) →
      NoStrictTailFast k P base u₀ seen tLo low ts →
      False
  | _, [], _, _, h => h
  | seen, t :: ts, hseen, hex, hno => by
      obtain ⟨u, hu_mem, htag⟩ := hex t (List.mem_cons.mpr (Or.inl rfl))
      let v : BitVec 19 := BitVec.extractLsb' (45 - k) 19 u
      have hu_eq : mkU k v t = u := by
        rw [← htag]; exact mkU_extract hk u
      have hnext := withAllP_apply
        (fun w hw => by rw [hu_eq]; exact hPL w (hseen w hw) u hu_mem)
        (hno v (by rw [hu_eq]; exact hout u hu_mem))
      exact noStrictTailFast_false_of_mem hk hout hPL (mkU k v t :: seen) ts
        (fun w hw => by
          rcases List.mem_cons.mp hw with hweq | hw'
          · rw [hweq, hu_eq]; exact hu_mem
          · exact hseen w hw')
        (fun t' ht' => hex t' (List.mem_cons.mpr (Or.inr ht')))
        hnext

/-- General bridge: any cover of `(B + 1)`-element tag sets implies `AtMostCollisions k B`. -/
public theorem atMostCollisions_of_tagCover {k B : Nat} (hk : k ≤ 45)
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      P base u₀ u tLo low)
    (hcover : ∀ T : List (BitVec (45 - k)), T.Nodup → T.length = B + 1 →
      ∃ t₀ ts, (∀ t ∈ t₀ :: ts, t ∈ T) ∧ NoTagCollisionsFast k P t₀ ts) :
    AtMostCollisions k B := by
  have hk64 : k ≤ 64 := by omega
  intro o lo hmask hout
  exact Classical.byContradiction fun hdist => by
    have hinj : ∀ i j : Fin (B + 1), lo i = lo j → i = j := fun i j heq =>
      Classical.byContradiction fun hij => hdist ⟨i, j, hij, heq⟩
    let low := BitVec.extractLsb' 0 k (lo 0)
    let t := o - low.setWidth 64
    let base := BitVec.extractLsb' k (64 - k) t
    let tLo := BitVec.extractLsb' 0 k t
    let u : Fin (B + 1) → BitVec (64 - k) := fun i => BitVec.extractLsb' k (64 - k) (lo i)
    let tag : Fin (B + 1) → BitVec (45 - k) := fun i => BitVec.extractLsb' 0 (45 - k) (u i)
    have htag_inj : ∀ i j : Fin (B + 1), tag i = tag j → i = j := fun i j heq =>
      hinj i j (lo_eq_of_tag_eq hk o (lo i) (lo j)
        ((hmask i).trans (hmask j).symm) heq
        ((hout i).trans (hout j).symm))
    let L : List (BitVec (64 - k)) := (List.finRange (B + 1)).map u
    let T : List (BitVec (45 - k)) := (List.finRange (B + 1)).map tag
    have hT_nd : T.Nodup := (List.nodup_finRange _).map htag_inj
    have hT_len : T.length = B + 1 := by simp [T]
    obtain ⟨t₀, ts, hsub, hfast⟩ := hcover T hT_nd hT_len
    have houtL : ∀ x ∈ L,
        secondOut (recoverStateFast k base x tLo low) = secondOut (recoverState o (lo 0)) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [recoverStateFast_eq_recoverState hk64 o (lo i) (hmask i)]
      exact hout i
    have hexL : ∀ tg ∈ T, ∃ x ∈ L, BitVec.extractLsb' 0 (45 - k) x = tg := by
      intro tg htg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htg
      exact ⟨u i, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨u₀, hu₀_mem, hu₀_tag⟩ := hexL t₀ (hsub t₀ (List.mem_cons.mpr (Or.inl rfl)))
    let v₀ : BitVec 19 := BitVec.extractLsb' (45 - k) 19 u₀
    have hu₀_eq : mkU k v₀ t₀ = u₀ := by
      rw [← hu₀_tag]; exact mkU_extract hk u₀
    have htail := hfast base v₀ tLo low
    dsimp only at htail
    rw [hu₀_eq] at htail
    exact noStrictTailFast_false_of_mem hk
      (fun x hx => (houtL x hx).trans (houtL u₀ hu₀_mem).symm)
      (fun v hv x hx => hP base v x tLo low ((houtL x hx).trans (houtL v hv).symm))
      [u₀] ts
      (fun w hw => by
        rcases List.mem_cons.mp hw with hweq | hw'
        · rw [hweq]; exact hu₀_mem
        · cases hw')
      (fun tg htg => hexL tg (hsub tg (List.mem_cons.mpr (Or.inr htg))))
      htail




--# Regular cases
/-- Tag-ordered tail: quantifies over strictly increasing `(45 - k)`-bit tags and `BitVec 19` high bits. -/
def NoStrictTagsTail (k : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop)
    (base u₀ : BitVec (64 - k)) (prevTag : BitVec (45 - k))
    (seen : List (BitVec (64 - k))) (tLo low : BitVec k) : Nat → Prop
  | 0 => False
  | n + 1 =>
    ∀ (t : BitVec (45 - k)) (v : BitVec 19),
      prevTag < t →
      let u := mkU k v t
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      WithAllP P base u tLo low seen
        (NoStrictTagsTail k P base u₀ t (u :: seen) tLo low n)

/-- Generic tag-ordered QF_BV statement for any `k ≤ 45` and `B`. -/
def NoStrictTagsFast (k B : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop) : Prop :=
  ∀ (base : BitVec (64 - k)) (t₀ : BitVec (45 - k)) (v₀ : BitVec 19) (tLo low : BitVec k),
    let u₀ := mkU k v₀ t₀
    NoStrictTagsTail k P base u₀ t₀ [u₀] tLo low B

theorem bv_lt_of_not_lt_of_ne {w : Nat} {x y : BitVec w}
    (hne : x ≠ y) (hnot : ¬ x < y) : y < x := by
  rw [BitVec.lt_def] at hnot ⊢
  have hnat : x.toNat ≠ y.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

theorem bv_lt_trans {w : Nat} {x y z : BitVec w}
    (h1 : x < y) (h2 : y < z) : x < z := by
  rw [BitVec.lt_def] at h1 h2 ⊢
  omega

def insertSorted {w : Nat} (x : BitVec w) : List (BitVec w) → List (BitVec w)
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSorted x ys

theorem insertSorted_length {w : Nat} (x : BitVec w) :
    ∀ L : List (BitVec w), (insertSorted x L).length = L.length + 1
  | [] => rfl
  | y :: ys => by
      dsimp only [insertSorted]
      split
      · rfl
      · simp [insertSorted_length x ys]

theorem mem_insertSorted {w : Nat} (x : BitVec w) :
    ∀ (L : List (BitVec w)) (z : BitVec w), z ∈ insertSorted x L ↔ z = x ∨ z ∈ L
  | [], z => by simp [insertSorted]
  | y :: ys, z => by
      dsimp only [insertSorted]
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, mem_insertSorted x ys z]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem pairwise_insertSorted {w : Nat} (x : BitVec w) :
    ∀ {L : List (BitVec w)}, L.Pairwise (· < ·) → x ∉ L → (insertSorted x L).Pairwise (· < ·)
  | [], _, _ => by simp [insertSorted]
  | y :: ys, hp, hx => by
      rw [List.pairwise_cons] at hp
      have hxy : x ≠ y := fun h => hx (List.mem_cons.mpr (Or.inl h))
      have hxys : x ∉ ys := fun h => hx (List.mem_cons.mpr (Or.inr h))
      dsimp only [insertSorted]
      split
      · next hlt =>
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hp⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hlt
        · exact bv_lt_trans hlt (hp.1 z hz')
      · next hnot =>
        have hyx : y < x := bv_lt_of_not_lt_of_ne hxy hnot
        rw [List.pairwise_cons]
        refine ⟨?_, pairwise_insertSorted x hp.2 hxys⟩
        intro z hz
        rcases (mem_insertSorted x ys z).mp hz with rfl | hz'
        · exact hyx
        · exact hp.1 z hz'

def sortNodup {w : Nat} : List (BitVec w) → List (BitVec w)
  | [] => []
  | x :: xs => insertSorted x (sortNodup xs)

theorem sortNodup_length {w : Nat} :
    ∀ L : List (BitVec w), (sortNodup L).length = L.length
  | [] => rfl
  | x :: xs => by
      dsimp only [sortNodup]
      rw [insertSorted_length, sortNodup_length xs]
      rfl

theorem mem_sortNodup {w : Nat} :
    ∀ (L : List (BitVec w)) (z : BitVec w), z ∈ sortNodup L ↔ z ∈ L
  | [], _ => Iff.rfl
  | x :: xs, z => by
      dsimp only [sortNodup]
      rw [mem_insertSorted, mem_sortNodup xs, List.mem_cons]

theorem pairwise_sortNodup {w : Nat} :
    ∀ {L : List (BitVec w)}, L.Nodup → (sortNodup L).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      dsimp only [sortNodup]
      apply pairwise_insertSorted x (pairwise_sortNodup hnd.2)
      intro hx
      exact hnd.1 ((mem_sortNodup xs x).mp hx)

theorem withAllP_mono {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u : BitVec (64 - k)} {tLo low : BitVec k} {Q₁ Q₂ : Prop}
    (h : Q₁ → Q₂) :
    ∀ {seen : List (BitVec (64 - k))},
      WithAllP P base u tLo low seen Q₁ → WithAllP P base u tLo low seen Q₂
  | [], hQ => h hQ
  | _ :: _, hQ => fun hp => withAllP_mono h (hQ hp)

theorem noStrictTailFast_of_tags {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u₀ : BitVec (64 - k)} {tLo low : BitVec k} :
    ∀ {t₀ : BitVec (45 - k)} {ts : List (BitVec (45 - k))} {seen : List (BitVec (64 - k))},
      (t₀ :: ts).Pairwise (· < ·) →
      NoStrictTagsTail k P base u₀ t₀ seen tLo low ts.length →
      NoStrictTailFast k P base u₀ seen tLo low ts
  | _, [], _, _, h => h
  | t₀, t :: ts, seen, hp, h => by
      rw [List.pairwise_cons] at hp
      have ht0t : t₀ < t := hp.1 t (List.mem_cons.mpr (Or.inl rfl))
      intro v u hout
      exact withAllP_mono (noStrictTailFast_of_tags hp.2) (h t v ht0t hout)

/-- Generic bridge: strict tag-ordered `NoStrictTagsFast k B P` implies `AtMostCollisions k B`. -/
theorem atMostCollisions_of_noStrictTagsFast {k B : Nat} (hk : k ≤ 45)
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      P base u₀ u tLo low)
    (h : NoStrictTagsFast k B P) :
    AtMostCollisions k B := by
  refine atMostCollisions_of_tagCover hk hP fun T hnd hlen => ?_
  have hslen : (sortNodup T).length = B + 1 := (sortNodup_length T).trans hlen
  have hspw : (sortNodup T).Pairwise (· < ·) := pairwise_sortNodup hnd
  rcases hs : sortNodup T with _ | ⟨t₀, ts⟩
  · simp [hs] at hslen
  · rw [hs] at hslen hspw
    have hts_len : ts.length = B := Nat.succ.inj hslen
    refine ⟨t₀, ts, fun t ht => (mem_sortNodup T t).mp (by rw [hs]; exact ht), ?_⟩
    intro base v₀ tLo low
    have htail := h base t₀ v₀ tLo low
    dsimp only at htail
    rw [← hts_len] at htail
    exact noStrictTailFast_of_tags hspw htail

/-- Generic tag-bit extraction for any `k ≤ 45` and `m ≤ 45 - k`. -/
theorem mkU_extractLsb'_low {k m : Nat} (hk : k ≤ 45) (hm : m ≤ 45 - k)
    (v : BitVec 19) (tag : BitVec (45 - k)) :
    (mkU k v tag).extractLsb' 0 m = tag.extractLsb' 0 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  rw [mkU_toNat hk]
  have hpow : 2 ^ (45 - k) = 2 ^ m * 2 ^ (45 - k - m) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hm]
  rw [hpow, show v.toNat * (2 ^ m * 2 ^ (45 - k - m)) = 2 ^ m * (v.toNat * 2 ^ (45 - k - m)) by
        rw [Nat.mul_left_comm], Nat.mul_add_mod]


-- 2. Route A bridge (`AtMostCollisions → SufficientBits`)

def allWords : List Word :=
  (List.finRange (2 ^ 64)).map BitVec.ofFin

theorem allWords_nodup : allWords.Nodup :=
  (List.nodup_finRange _).map fun _ _ h => by
    simpa using congrArg BitVec.toFin h

theorem mem_allWords (w : Word) : w ∈ allWords := by
  refine List.mem_map.mpr ⟨w.toFin, List.mem_finRange _, ?_⟩
  simp

def matchingLos (k : Nat) (low : BitVec k) (o₁ o₂ : Word) : List Word :=
  allWords.filter fun lo =>
    decide (BitVec.extractLsb' 0 k lo = low ∧ secondOut (recoverState o₁ lo) = o₂)

def probeCandidates (k : Nat) (low : BitVec k) (o₁ o₂ : Word) : List XoroshiroState :=
  (matchingLos k low o₁ o₂).map (recoverState o₁)

theorem length_le_of_atMostCollisions {k B : Nat} {low : BitVec k} {o₁ o₂ : Word}
    (hcol : AtMostCollisions k B)
    (L : List Word) (hnd : L.Nodup)
    (hL : ∀ w ∈ L, BitVec.extractLsb' 0 k w = low ∧ secondOut (recoverState o₁ w) = o₂) :
    L.length ≤ B := by
  exact Nat.le_of_not_lt fun hlt => by
    have hle : B + 1 ≤ L.length := Nat.succ_le_of_lt hlt
    let lo : Fin (B + 1) → Word := fun i => L[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    have hprop : ∀ i : Fin (B + 1),
        BitVec.extractLsb' 0 k (lo i) = low ∧ secondOut (recoverState o₁ (lo i)) = o₂ :=
      fun i => hL (lo i) (List.getElem_mem _)
    obtain ⟨i, j, hij, heq⟩ := hcol o₁ lo
      (fun i => (hprop i).1.trans (hprop 0).1.symm)
      (fun i => (hprop i).2.trans (hprop 0).2.symm)
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))

public theorem sufficientBits_of_atMostCollisions {k B : Nat}
    (hcol : AtMostCollisions k B) : SufficientBits k B := by
  refine ⟨probeCandidates k, fun s => ?_⟩
  dsimp only
  set out := «Xoroshiro128++» s.lo s.hi
  set low := BitVec.extractLsb' 0 k s.lo
  have hrec : recoverState out.1 s.lo = s := recoverState_firstOut s
  constructor
  · simp only [probeCandidates, List.length_map]
    refine length_le_of_atMostCollisions (low := low) (o₁ := out.1) (o₂ := out.2) hcol
      (matchingLos k low out.1 out.2)
      (allWords_nodup.filter _)
      (fun w hw => ?_)
    simpa [decide_eq_true_eq] using (List.mem_filter.mp hw).2
  · refine List.mem_map.mpr ⟨s.lo, ?_, hrec⟩
    refine List.mem_filter.mpr ⟨mem_allWords s.lo, ?_⟩
    rw [decide_eq_true_eq]
    refine ⟨rfl, ?_⟩
    rw [hrec]
    cases s with
    | mk lo hi =>
      dsimp only [out, secondOut, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl]

public theorem bv1_0_ne_1 : (0#1 = 1#1) = False := by decide
public theorem bv1_1_ne_0 : (1#1 = 0#1) = False := by decide

-- # Macros
/-- Generic factored prober without extra peel hints. -/
macro "probe_bits" : tactic => `(tactic| {
  try apply sufficientBits_of_atMostCollisions
  try apply atMostCollisions_of_noStrictTagsFast (by decide)
        (P := fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
  dsimp only [NoTagCollisionsFast, NoStrictTailFast,
              NoStrictTagsFast, NoStrictTagsTail, WithAllP]
  simp only [Nat.reduceSub]
  intros
  dsimp only [secondOut, recoverStateFast, combine, mkU, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
})

/-- Generic factored prober + 2-copy peel hints. -/
macro "probe_bits_with" hP:ident pDef:ident : tactic => `(tactic| {
  try apply sufficientBits_of_atMostCollisions
  try apply atMostCollisions_of_noStrictTagsFast (by decide) \$hP
  dsimp only [NoTagCollisionsFast, NoStrictTailFast,
              NoStrictTagsFast, NoStrictTagsTail, WithAllP]
  simp only [Nat.reduceSub]
  intros
  unfold $pDef at *
  try simp (discharger := decide) only [mkU_extractLsb'_low] at *
  try simp only [eq_self, bv1_0_ne_1, bv1_1_ne_0,
                 true_imp_iff, false_imp_iff, and_true, true_and] at *
  dsimp only [secondOut, recoverStateFast, combine, mkU, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
})
