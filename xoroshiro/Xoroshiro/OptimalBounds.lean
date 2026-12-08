import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Nodup
import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

open BitVec


namespace NaiveOptimal45Bits
/-! ## Part 1: 45 low bits of `lo` uniquely determine the state -/

def maskLow (n : Nat) : Word :=
  ((1 : Word) <<< n) - 1

theorem maskLow_45 : maskLow 45 = 0x1fffffffffff#64 := by
  unfold maskLow
  decide

def xorDiff (s : XoroshiroState) : Word :=
  s.hi ^^^ s.lo

def nextLo (s : XoroshiroState) : Word :=
  let t := xorDiff s
  rotl s.lo 49 ^^^ t ^^^ (t <<< 21)

def nextHi (s : XoroshiroState) : Word :=
  rotl (xorDiff s) 28

def firstOut (s : XoroshiroState) : Word :=
  rotl (s.lo + s.hi) 17 + s.lo

def secondOut (s : XoroshiroState) : Word :=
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
def recoverHi (out lo : Word) : Word :=
  rotl (out - lo) 47 - lo

def recoverState (out lo : Word) : XoroshiroState where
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

  -- 3. Rewrite both states into `recoverState` form and apply the 45-bit SAT lemma.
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
def ablationCounterexamples : List (Nat × Word × Word × Word × Word) := [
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

def checkAblation (x : Nat) : Bool :=
  match ablationCounterexamples[x]? with
  | none => false
  | some (i, lo₁, hi₁, lo₂, hi₂) =>
    let m := maskLow 45 ^^^ (1#64 <<< x)
    (i == x) &&
    (next64Twice ⟨lo₁, hi₁⟩ == next64Twice ⟨lo₂, hi₂⟩) &&
    (lo₁ &&& m == lo₂ &&& m) && !(lo₁ == lo₂)

def removeBit (m : Word) (x : Nat) : Word :=
  m &&& ~~~(1#64 <<< x)

theorem ablation_all_ok : (List.range 45).all checkAblation = true := by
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

-- **It's not true that 0-44 bits given in input, 1 candidate is sufficient**
theorem not_sufficient_lt_45bits_one :
    ∀ a < 45, ¬ SufficientBits a 1 := by
  intro a ha ⟨candidates, hcand⟩
  have h := List.all_eq_true.1 ablation_all_ok a (List.mem_range.2 ha)
  unfold checkAblation at h
  split at h
  · contradiction
  · next i lo₁ hi₁ lo₂ hi₂ _ =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    have hex : BitVec.extractLsb' 0 a lo₁ = BitVec.extractLsb' 0 a lo₂ := by
      have hm := h.1.2
      rw [maskLow_45] at hm
      interval_cases a <;> bv_decide
    have hstep : («Xoroshiro128++» lo₁ hi₁) = («Xoroshiro128++» lo₂ hi₂) := h.1.1.2
    obtain ⟨hlen₁, hmem₁⟩ := hcand ⟨lo₁, hi₁⟩
    obtain ⟨_, hmem₂⟩ := hcand ⟨lo₂, hi₂⟩
    rw [hex, hstep] at hlen₁ hmem₁
    rcases hL : candidates (BitVec.extractLsb' 0 a lo₂) («Xoroshiro128++» lo₂ hi₂).1 («Xoroshiro128++» lo₂ hi₂).2 with
      _ | ⟨s, _ | ⟨t, rest⟩⟩
    · simp [hL] at hmem₁
    · simp [hL] at hmem₁ hmem₂
      exact h.2 (congrArg XoroshiroState.lo (hmem₁.trans hmem₂.symm))
    · simp [hL] at hlen₁

-- ... which is kinda obvious if you look at it the contrapositive way
-- you need at least 1 candidate from 0 to 45
theorem necessary_le_45bits_one :
    ∀ a ≤ 45, NecessaryBits a 1 := by
  intro a ha j candidates hcand
  by_contra h
  exact not_sufficient_lt_45bits_one j (by omega) ⟨candidates, hcand⟩
end NaiveOptimal45Bits





-- # but we can make a prober!
namespace Prober
open NaiveOptimal45Bits

def AtMostCollisions (k B : Nat) : Prop :=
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

def combine (k : Nat) (u : BitVec (64 - k)) (low : BitVec k) : Word :=
  (u.setWidth 64 <<< k) + low.setWidth 64

def recoverStateFast (k : Nat) (base u : BitVec (64 - k)) (tLo low : BitVec k) : XoroshiroState :=
  let lo := combine k u low
  let diff := combine k (base - u) tLo
  ⟨lo, rotl diff 47 - lo⟩

def NoStrictTailFast (k : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop)
    (base u₀ prev : BitVec (64 - k)) (tLo low : BitVec k) : Nat → Prop
  | 0 => False
  | n + 1 =>
    ∀ u : BitVec (64 - k),
      prev < u →
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      P base u₀ u tLo low →
      NoStrictTailFast k P base u₀ u tLo low n

def NoStrictCollisionsFast (k B : Nat)
    (P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop) : Prop :=
  ∀ (base u₀ : BitVec (64 - k)) (tLo low : BitVec k),
    NoStrictTailFast k P base u₀ u₀ tLo low B

private lemma exists_min_mem_bv {m : Nat} :
    ∀ (L : List (BitVec m)), L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, x ≤ y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact BitVec.le_refl _
      · cases hy⟩
  | a :: b :: tl, _ => by
      obtain ⟨x, hx_mem, hx_min⟩ := exists_min_mem_bv (b :: tl) (by simp)
      by_cases h : a ≤ x
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact BitVec.le_refl _
        · exact BitVec.le_trans h (hx_min y hy)
      · refine ⟨x, by simp [hx_mem], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_of_not_le h
        · exact hx_min y hy

private lemma not_mem_erase_of_nodup [BEq α] [LawfulBEq α] {a : α} :
    ∀ {L : List α}, L.Nodup → a ∉ L.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      by_cases h : x = a
      · subst h
        simpa using hnd.1
      · have hbeq : (x == a) = false := beq_false_of_ne h
        simp [hbeq, Ne.symm h, not_mem_erase_of_nodup hnd.2]

private lemma shiftLeft_toNat_of_le {k : Nat} (hk : k ≤ 64) (x : BitVec (64 - k)) :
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

private lemma combine_toNat {k : Nat} (hk : k ≤ 64) (u : BitVec (64 - k)) (low : BitVec k) :
    (combine k u low).toNat = u.toNat * 2 ^ k + low.toNat := by
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hle : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hsum : u.toNat * 2 ^ k + low.toNat < 2 ^ 64 := by
    calc u.toNat * 2 ^ k + low.toNat
      _ < u.toNat * 2 ^ k + 2 ^ k := Nat.add_lt_add_left low.isLt _
      _ = (u.toNat + 1) * 2 ^ k := (Nat.succ_mul u.toNat (2 ^ k)).symm
      _ ≤ 2 ^ (64 - k) * 2 ^ k := Nat.mul_le_mul_right _ u.isLt
      _ = 2 ^ 64 := hpow
  unfold combine
  rw [BitVec.toNat_add, shiftLeft_toNat_of_le hk, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low.isLt hle), Nat.mod_eq_of_lt hsum]

private lemma combine_extract {k : Nat} (hk : k ≤ 64) (w : Word) :
    combine k (BitVec.extractLsb' k (64 - k) w) (BitVec.extractLsb' 0 k w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [combine_toNat hk]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  have hdiv : w.toNat / 2 ^ k < 2 ^ (64 - k) :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_of_le hk]; exact w.isLt)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mul_comm, Nat.div_add_mod]

private lemma shiftLeft_add {k : Nat} (hk : k ≤ 64) (x y : BitVec (64 - k)) :
    ((x + y).setWidth 64 <<< k) = (x.setWidth 64 <<< k) + (y.setWidth 64 <<< k) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [shiftLeft_toNat_of_le hk, BitVec.toNat_add, BitVec.toNat_add,
      shiftLeft_toNat_of_le hk, shiftLeft_toNat_of_le hk]
  rw [← Nat.mul_mod_mul_right, Nat.add_mul, hpow]

private lemma word_eq_sub_of_add_eq (x y z : Word) (h : x + y = z) : x = z - y := by
  bv_decide

private lemma shiftLeft_sub {k : Nat} (hk : k ≤ 64) (a b : BitVec (64 - k)) :
    ((a - b).setWidth 64 <<< k) = (a.setWidth 64 <<< k) - (b.setWidth 64 <<< k) := by
  have h : ((a - b).setWidth 64 <<< k) + (b.setWidth 64 <<< k) = (a.setWidth 64 <<< k) := by
    rw [← shiftLeft_add hk, BitVec.sub_add_cancel]
  exact word_eq_sub_of_add_eq _ _ _ h

private lemma recoverState_eq_mk (o lo : Word) :
    recoverState o lo = ⟨lo, rotl (o - lo) 47 - lo⟩ := by
  dsimp only [recoverState, recoverHi, rotl]

private lemma word_sub_combine (o l s tLo u : Word)
    (ht : o - l = s + tLo) : o - (u + l) = (s - u) + tLo := by
  bv_decide

private lemma recoverStateFast_eq_recoverState {k : Nat} (hk : k ≤ 64)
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
    (combine_extract hk (o - low.setWidth 64)).symm
  have hdiff : combine k
      (BitVec.extractLsb' k (64 - k) (o - low.setWidth 64) - BitVec.extractLsb' k (64 - k) w)
      (BitVec.extractLsb' 0 k (o - low.setWidth 64)) = o - w := by
    conv_rhs => rw [← hw]
    dsimp only [combine]
    rw [shiftLeft_sub hk]
    exact (word_sub_combine _ _ _ _ _ ht).symm
  rw [hw, hdiff]

private lemma noStrictTailFast_false_of_nodup {k : Nat}
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    {base u₀ : BitVec (64 - k)} {tLo low : BitVec k} :
    ∀ (n : Nat) (prev : BitVec (64 - k)) (L : List (BitVec (64 - k))),
      L.Nodup →
      L.length = n →
      (∀ u ∈ L, prev < u) →
      (∀ u ∈ L, secondOut (recoverStateFast k base u tLo low) =
                secondOut (recoverStateFast k base u₀ tLo low)) →
      (∀ u ∈ L, P base u₀ u tLo low) →
      NoStrictTailFast k P base u₀ prev tLo low n →
      False
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, prev, L, hnd, hlen, hlt, hout, hP, hno => by
      have hne : L ≠ [] := by intro h; simp [h] at hlen
      obtain ⟨m, hm_mem, hm_min⟩ := exists_min_mem_bv L hne
      have hnext := hno m (hlt m hm_mem) (hout m hm_mem) (hP m hm_mem)
      refine noStrictTailFast_false_of_nodup n m (L.erase m)
        (hnd.erase m)
        (by rw [List.length_erase_of_mem hm_mem, hlen]; rfl)
        (fun u hu => ?_)
        (fun u hu => hout u (List.mem_of_mem_erase hu))
        (fun u hu => hP u (List.mem_of_mem_erase hu))
        hnext
      have hu_mem : u ∈ L := List.mem_of_mem_erase hu
      have hne_mu : m ≠ u := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hu)
      exact Nat.lt_of_le_of_ne (hm_min u hu_mem) (fun h => hne_mu (BitVec.eq_of_toNat_eq h))

/-- Direct bridge from the factored `(64 - k)`-bit form to `AtMostCollisions`. -/
theorem atMostCollisions_of_noStrictCollisionsFast {k B : Nat} (hk : k ≤ 64)
    {P : BitVec (64 - k) → BitVec (64 - k) → BitVec (64 - k) → BitVec k → BitVec k → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast k base u tLo low) =
        secondOut (recoverStateFast k base u₀ tLo low) →
      P base u₀ u tLo low)
    (hfast : NoStrictCollisionsFast k B P) : AtMostCollisions k B := by
  intro o lo hmask hout
  exact Classical.byContradiction fun hdist => by
    have hinj : ∀ i j : Fin (B + 1), lo i = lo j → i = j := fun i j heq =>
      Classical.byContradiction fun hij => hdist ⟨i, j, hij, heq⟩
    let low := BitVec.extractLsb' 0 k (lo 0)
    let t := o - low.setWidth 64
    let base := BitVec.extractLsb' k (64 - k) t
    let tLo := BitVec.extractLsb' 0 k t
    let u : Fin (B + 1) → BitVec (64 - k) := fun i => BitVec.extractLsb' k (64 - k) (lo i)
    have hlo_eq : ∀ i : Fin (B + 1), combine k (u i) low = lo i := fun i => by
      dsimp only [u, low]; rw [← hmask i]; exact combine_extract hk (lo i)
    have hu_inj : ∀ i j : Fin (B + 1), u i = u j → i = j := fun i j heq =>
      hinj i j (by rw [← hlo_eq i, ← hlo_eq j, heq])
    let L : List (BitVec (64 - k)) := (List.finRange (B + 1)).map u
    have hnd : L.Nodup := (List.nodup_finRange _).map hu_inj
    have hlen : L.length = B + 1 := by simp [L]
    have hne : L ≠ [] := by intro h; simp [h] at hlen
    have houtL : ∀ x ∈ L,
        secondOut (recoverStateFast k base x tLo low) = secondOut (recoverState o (lo 0)) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [recoverStateFast_eq_recoverState hk o (lo i) (hmask i)]
      exact hout i
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := exists_min_mem_bv L hne
    refine noStrictTailFast_false_of_nodup B u₀ (L.erase u₀)
      (hnd.erase u₀)
      (by rw [List.length_erase_of_mem hu₀_mem, hlen]; rfl)
      (fun x hx => ?_)
      (fun x hx => (houtL x (List.mem_of_mem_erase hx)).trans (houtL u₀ hu₀_mem).symm)
      (fun x hx => hP base u₀ x tLo low
        ((houtL x (List.mem_of_mem_erase hx)).trans (houtL u₀ hu₀_mem).symm))
      (hfast base u₀ tLo low)
    have hx_mem : x ∈ L := List.mem_of_mem_erase hx
    have hne_x : u₀ ≠ x := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hx)
    exact Nat.lt_of_le_of_ne (hu₀_min x hx_mem) (fun h => hne_x (BitVec.eq_of_toNat_eq h))

-- 2. Route A bridge (`AtMostCollisions → SufficientBits`)

def allWords : List Word :=
  (List.finRange (2 ^ 64)).map BitVec.ofFin

private lemma allWords_nodup : allWords.Nodup :=
  (List.nodup_finRange _).map fun _ _ h => by
    simpa using congrArg BitVec.toFin h

private lemma mem_allWords (w : Word) : w ∈ allWords := by
  refine List.mem_map.mpr ⟨w.toFin, List.mem_finRange _, ?_⟩
  simp

def matchingLos (k : Nat) (low : BitVec k) (o₁ o₂ : Word) : List Word :=
  allWords.filter fun lo =>
    decide (BitVec.extractLsb' 0 k lo = low ∧ secondOut (recoverState o₁ lo) = o₂)

def probeCandidates (k : Nat) (low : BitVec k) (o₁ o₂ : Word) : List XoroshiroState :=
  (matchingLos k low o₁ o₂).map (recoverState o₁)

private lemma length_le_of_atMostCollisions {k B : Nat} {low : BitVec k} {o₁ o₂ : Word}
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

theorem sufficientBits_of_atMostCollisions {k B : Nat}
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

-- # Hailmary tactics
/-- Fast factored prober without extra peel hints. -/
macro "probe_sufficient_bits" : tactic => `(tactic| {
  apply sufficientBits_of_atMostCollisions
  apply atMostCollisions_of_noStrictCollisionsFast (by decide)
    (P := fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
  dsimp only [NoStrictCollisionsFast, NoStrictTailFast]
  simp only [Nat.reduceSub]
  intros
  dsimp only [secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (config := { timeout := 120 })
})

/-- Fast factored prober + 2-copy peel hints. -/
macro "probe_sufficient_bits_with" hP:ident pDef:ident : tactic => `(tactic| {
  apply sufficientBits_of_atMostCollisions
  apply atMostCollisions_of_noStrictCollisionsFast (by decide) $hP
  dsimp only [NoStrictCollisionsFast, NoStrictTailFast]
  simp only [Nat.reduceSub]
  intros
  unfold $pDef at *
  dsimp only [secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (config := { timeout := 120 })
})

-- # Hailmary

private def peel43_s0 (base u₀ u : BitVec 21) (tLo low : BitVec 43) : Prop :=
  let s₀ := recoverStateFast 43 base u₀ tLo low
  let s  := recoverStateFast 43 base u  tLo low
  BitVec.extractLsb' 0 26 s.hi = BitVec.extractLsb' 0 26 s₀.hi ∧
  BitVec.extractLsb' 36 7 s.hi = BitVec.extractLsb' 36 7 s₀.hi ∧
  BitVec.extractLsb' 0 9 (nextHi s) = BitVec.extractLsb' 0 9 (nextHi s₀)

private theorem peel43_s0_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low)) :
    peel43_s0 base u₀ u tLo low := by
  dsimp only [peel43_s0, secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

private theorem peel43_s1_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low))
    (h0 : peel43_s0 base u₀ u tLo low) :
    BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u tLo low)) =
    BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u₀ tLo low)) := by
  dsimp only [peel43_s0, secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (config := { timeout := 120 })

private theorem peel43_s2a_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hlo : BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u tLo low)) =
           BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u₀ tLo low))) :
    BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀ ∧
    BitVec.extractLsb' 0 28 (recoverStateFast 43 base u tLo low).hi =
    BitVec.extractLsb' 0 28 (recoverStateFast 43 base u₀ tLo low).hi := by
  dsimp only [recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

private theorem peel43_s2b_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hlo : BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u tLo low)) =
           BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u₀ tLo low)))
    (h2a : BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀) :
    BitVec.extractLsb' 0 4 u = BitVec.extractLsb' 0 4 u₀ ∧
    BitVec.extractLsb' 0 30 (recoverStateFast 43 base u tLo low).hi =
    BitVec.extractLsb' 0 30 (recoverStateFast 43 base u₀ tLo low).hi := by
  dsimp only [recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

private theorem peel43_s2c_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hlo : BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u tLo low)) =
           BitVec.extractLsb' 0 32 (nextLo (recoverStateFast 43 base u₀ tLo low)))
    (h2b : BitVec.extractLsb' 0 4 u = BitVec.extractLsb' 0 4 u₀) :
    BitVec.extractLsb' 0 6 u = BitVec.extractLsb' 0 6 u₀ ∧
    BitVec.extractLsb' 0 32 (recoverStateFast 43 base u tLo low).hi =
    BitVec.extractLsb' 0 32 (recoverStateFast 43 base u₀ tLo low).hi := by
  dsimp only [recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

private theorem peel43_s3_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (h0 : peel43_s0 base u₀ u tLo low)
    (h2a : BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀) :
    BitVec.extractLsb' 36 9 (recoverStateFast 43 base u tLo low).hi =
    BitVec.extractLsb' 36 9 (recoverStateFast 43 base u₀ tLo low).hi := by
  dsimp only [peel43_s0, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

def peel43 (base u₀ u : BitVec 21) (tLo low : BitVec 43) : Prop :=
  let s₀ := recoverStateFast 43 base u₀ tLo low
  let s  := recoverStateFast 43 base u  tLo low
  BitVec.extractLsb' 0 6 u = BitVec.extractLsb' 0 6 u₀ ∧
  BitVec.extractLsb' 0 32 s.hi = BitVec.extractLsb' 0 32 s₀.hi ∧
  BitVec.extractLsb' 36 9 s.hi = BitVec.extractLsb' 36 9 s₀.hi ∧
  BitVec.extractLsb' 0 32 (nextLo s) = BitVec.extractLsb' 0 32 (nextLo s₀) ∧
  BitVec.extractLsb' 0 9 (nextHi s) = BitVec.extractLsb' 0 9 (nextHi s₀) ∧
  BitVec.extractLsb' 0 9 (nextLo s + nextHi s) = BitVec.extractLsb' 0 9 (nextLo s₀ + nextHi s₀)

theorem peel43_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low)) :
    peel43 base u₀ u tLo low := by
  have h0 := peel43_s0_sound base u₀ u tLo low hout
  have hlo := peel43_s1_sound base u₀ u tLo low hout h0
  have ⟨hu2, _⟩ := peel43_s2a_sound base u₀ u tLo low hlo
  have ⟨hu4, _⟩ := peel43_s2b_sound base u₀ u tLo low hlo hu2
  have ⟨hu6, hhi32⟩ := peel43_s2c_sound base u₀ u tLo low hlo hu4
  have hhi36 := peel43_s3_sound base u₀ u tLo low h0 hu2
  have hsum : BitVec.extractLsb' 0 9 (nextLo (recoverStateFast 43 base u tLo low) + nextHi (recoverStateFast 43 base u tLo low)) =
              BitVec.extractLsb' 0 9 (nextLo (recoverStateFast 43 base u₀ tLo low) + nextHi (recoverStateFast 43 base u₀ tLo low)) := by
    dsimp only [recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
    bv_decide
  exact ⟨hu6, hhi32, hhi36, hlo, h0.2.2, hsum⟩

-- # Hailmary exhaustive SAT solving
-- slower
theorem generic1 : SufficientBits 43 2 := by
  probe_sufficient_bits

-- faster
theorem generic2 : SufficientBits 43 2 := by
  probe_sufficient_bits_with peel43_sound peel43


end Prober
