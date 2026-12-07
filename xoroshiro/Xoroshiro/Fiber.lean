import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

open BitVec

/-! ## Mask algebra & slice equivalence -/

def maskLow (n : Nat) : Word := ((1 : Word) <<< n) - 1

def maskGetOk : Bool :=
  (List.range 65).all fun n =>
    (List.range 64).all fun i =>
      (maskLow n).getLsbD i == decide (i < n)

theorem maskGetOk_true : maskGetOk = true := by
  native_decide

theorem getLsbD_maskLow {n i : Nat} (hn : n ≤ 64) (hi : i < 64) :
    (maskLow n).getLsbD i = decide (i < n) := by
  have h := maskGetOk_true
  simp only [maskGetOk, List.all_eq_true, List.mem_range] at h
  have h1 := h n (Nat.lt_succ_of_le hn)
  have h2 := h1 i hi
  simpa [beq_iff_eq] using h2

/-- Single bridge between bitmasking `&&& maskLow n`) and slicing `extractLsb' 0 n`). -/
theorem maskLow_eq_iff_extractLsb' {n : Nat} (hn : n ≤ 64) (x y : Word) :
    x &&& maskLow n = y &&& maskLow n ↔ extractLsb' 0 n x = extractLsb' 0 n y := by
  constructor
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi
    have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hn
    have hbit := congrArg (fun w => w.getLsbD i) h
    simp only [getLsbD_and, getLsbD_maskLow hn hi64, hi, decide_true, Bool.and_true] at hbit
    simpa [getLsbD_extractLsb', hi] using hbit
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi64
    simp only [getLsbD_and, getLsbD_maskLow hn hi64]
    by_cases hin : i < n
    · have hbit := congrArg (fun w => w.getLsbD i) h
      simp only [getLsbD_extractLsb', hin, decide_true, Bool.true_and, Nat.zero_add] at hbit
      simp [hin, hbit]
    · simp [hin]

theorem maskLow_45 : maskLow 45 = 0x1fffffffffff#64 := by
  unfold maskLow; native_decide

/-!

```

out₁ = rotl (lo + hi) 17 + lo
t    = hi ^^^ lo
lo'  = rotl lo 49 ^^^ t ^^^ (t <<< 21)
hi'  = rotl t 28
out₂ = rotl (lo' + hi') 17 + lo'

```

-/

def s0 (s : XoroshiroState) : Word := s.lo + s.hi

def o1 (s : XoroshiroState) : Word := rotl (s0 s) 17 + s.lo

def tOf (s : XoroshiroState) : Word := s.hi ^^^ s.lo

def lo2 (s : XoroshiroState) : Word :=
  let t := tOf s
  rotl s.lo 49 ^^^ t ^^^ (t <<< 21)

def hi2 (s : XoroshiroState) : Word := rotl (tOf s) 28

def s1 (s : XoroshiroState) : Word := lo2 s + hi2 s

def o2 (s : XoroshiroState) : Word := rotl (s1 s) 17 + lo2 s

theorem o1_eq_step (s : XoroshiroState) : o1 s = (next64Twice s).1 := by
  unfold o1 s0; rfl

theorem o2_eq_step (s : XoroshiroState) : o2 s = (next64Twice s).2 := by
  unfold o2 s1 lo2 hi2 tOf; rfl

/-! ## Unscramble `hi` from `out₁` and `lo`) -/

def unscramble (out lo : Word) : Word := rotl (out - lo) 47 - lo

/-- Rebuild the state whose low word is known and whose high word matches `out₁`. -/
def unscrambleState (out lo : Word) : XoroshiroState where
  lo := lo
  hi := unscramble out lo

theorem unscramble_spec (lo hi : Word) :
    unscramble (rotl (lo + hi) 17 + lo) lo = hi := by
  unfold unscramble rotl; bv_decide

theorem unscramble_of_real (s : XoroshiroState) :
    unscramble (next64Twice s).1 s.lo = s.hi := by
  rw [← o1_eq_step]
  exact unscramble_spec s.lo s.hi

theorem out1_of_unscramble (out lo : Word) :
    rotl (lo + (rotl (out - lo) 47 - lo)) 17 + lo = out := by
  unfold rotl; bv_decide

theorem unscrambleState_of_real (s : XoroshiroState) :
    unscrambleState (next64Twice s).1 s.lo = s := by
  rcases s with ⟨lo, hi⟩
  unfold unscrambleState
  apply congrArg (XoroshiroState.mk lo)
  exact unscramble_of_real ⟨lo, hi⟩

/-! # Preimage Deduction & Unified Fiber Basis -/

def loOf45 (low : BitVec 45) (h : BitVec 19) : Word :=
  low.zeroExtend 64 ||| (h.zeroExtend 64 <<< 45)

theorem loOf45_low (low : BitVec 45) (h : BitVec 19) : extractLsb' 0 45 (loOf45 low h) = low := by
  unfold loOf45; bv_decide

theorem loOf45_high (low : BitVec 45) (h : BitVec 19) : extractLsb' 45 19 (loOf45 low h) = h := by
  unfold loOf45; bv_decide

theorem lo45_parts (lo : Word) :
    loOf45 (extractLsb' 0 45 lo) (extractLsb' 45 19 lo) = lo := by
  unfold loOf45; bv_decide

def matchesSecond (out1 out2 lo : Word) : Bool :=
  (next64Twice (unscrambleState out1 lo)).2 == out2

theorem matchesSecond_real (s : XoroshiroState) :
    matchesSecond (next64Twice s).1 (next64Twice s).2 s.lo = true := by
  simp [matchesSecond, unscrambleState_of_real]

theorem pair_of_match {out1 out2 lo : Word} (hm : matchesSecond out1 out2 lo = true) :
    next64Twice (unscrambleState out1 lo) = (out1, out2) := by
  refine Prod.ext ?_ (by simpa [matchesSecond, beq_iff_eq] using hm)
  rw [← o1_eq_step, o1, s0, unscrambleState, unscramble]
  exact out1_of_unscramble out1 lo

def high19 (out1 out2 : Word) (low : BitVec 45) : BitVec 19 :=
  BitVec.ofNat 19 <|
    Nat.findGreatest
      (fun c => matchesSecond out1 out2 (loOf45 low (BitVec.ofNat 19 c)) = true)
      (2 ^ 19 - 1)

theorem high19_exists (out1 out2 : Word) (low : BitVec 45)
    (h : ∃ c, c < 2 ^ 19 ∧ matchesSecond out1 out2 (loOf45 low (BitVec.ofNat 19 c)) = true) :
    matchesSecond out1 out2 (loOf45 low (high19 out1 out2 low)) = true := by
  rcases h with ⟨c, hlt, hm⟩
  exact Nat.findGreatest_spec
    (P := fun c => matchesSecond out1 out2 (loOf45 low (BitVec.ofNat 19 c)) = true)
    (Nat.le_sub_one_of_lt hlt) hm

/-- The only SAT query on the two-output fiber. -/
theorem lo_eq_of_shared_out
    (o lo₁ lo₂ : Word)
    (hl : lo₁ &&& maskLow 45 = lo₂ &&& maskLow 45)
    (h2 : o2 (unscrambleState o lo₁) = o2 (unscrambleState o lo₂)) :
    lo₁ = lo₂ := by
  rw [maskLow_45] at hl
  unfold o2 s1 lo2 hi2 tOf unscrambleState unscramble rotl at h2
  bv_decide

theorem lo_eq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hl : s₁.lo &&& maskLow 45 = s₂.lo &&& maskLow 45) :
    s₁.lo = s₂.lo := by
  rcases s₁ with ⟨lo₁, hi₁⟩
  rcases s₂ with ⟨lo₂, hi₂⟩
  have h1 : o1 ⟨lo₁, hi₁⟩ = o1 ⟨lo₂, hi₂⟩ := by
    rw [o1_eq_step, o1_eq_step]; exact congrArg Prod.fst hstep
  have h2 : o2 ⟨lo₁, hi₁⟩ = o2 ⟨lo₂, hi₂⟩ := by
    rw [o2_eq_step, o2_eq_step]; exact congrArg Prod.snd hstep
  have hhi₁ : hi₁ = unscramble (o1 ⟨lo₂, hi₂⟩) lo₁ := by
    rw [← h1]; simpa [o1, s0] using (unscramble_spec lo₁ hi₁).symm
  have hhi₂ : hi₂ = unscramble (o1 ⟨lo₂, hi₂⟩) lo₂ := by
    simpa [o1, s0] using (unscramble_spec lo₂ hi₂).symm
  apply lo_eq_of_shared_out (o1 ⟨lo₂, hi₂⟩) lo₁ lo₂ hl
  dsimp [unscrambleState]; rw [← hhi₁, ← hhi₂]; exact h2

theorem high19_eq_high (s : XoroshiroState) :
    high19 (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo)
      = extractLsb' 45 19 s.lo := by
  let low := extractLsb' 0 45 s.lo
  let lo' := loOf45 low (high19 (next64Twice s).1 (next64Twice s).2 low)
  have hex : ∃ c, c < 2 ^ 19 ∧
      matchesSecond (next64Twice s).1 (next64Twice s).2 (loOf45 low (BitVec.ofNat 19 c)) = true :=
    ⟨(extractLsb' 45 19 s.lo).toNat, (extractLsb' 45 19 s.lo).isLt, by
      simp only [low, BitVec.ofNat_toNat, BitVec.setWidth_eq, lo45_parts, matchesSecond_real]⟩
  have hm : matchesSecond (next64Twice s).1 (next64Twice s).2 lo' = true :=
    high19_exists _ _ _ hex
  have heq := lo_eq_of_low45 s (unscrambleState (next64Twice s).1 lo')
    (pair_of_match hm).symm
    ((maskLow_eq_iff_extractLsb' (by decide) _ _).2 (loOf45_low _ _).symm)
  have hlo : extractLsb' 45 19 lo' = high19 (next64Twice s).1 (next64Twice s).2 low :=
    loOf45_high _ _
  simpa [unscrambleState] using
    (hlo.symm.trans (congrArg (extractLsb' 45 19) heq.symm))


/-- Witness pairs `(lo₁, hi₁, lo₂, hi₂)` showing that dropping any single bit `x < 45`
from `maskLow 45` yields a collision under `next64Twice`. -/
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

theorem ablation_all_ok : (List.range 45).all checkAblation = true := by
  native_decide

/-- `m` includes at least bits `0..44`. -/
def coversLow45bits (m : Word) : Prop :=
  ∀ i < 45, m.getLsbD i = true

/-- Clear bit `x` from mask `m`. -/
def removeBit (m : Word) (x : Nat) : Word :=
  m &&& ~~~(1#64 <<< x)

/-- Given two consecutive outputs, the unmasked bits of `lo` uniquely identify the full state. -/
def uniqueStateGivenMask (m : Word) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo &&& m = s₂.lo &&& m →
    s₁ = s₂

/-- Rebuild the state from the two outputs and bits `0..44` of `maskedLo`. -/
def recoverStateFromLow45 (out1 out2 maskedLo : Word) : XoroshiroState :=
  let low := extractLsb' 0 45 maskedLo
  unscrambleState out1 (loOf45 low (high19 out1 out2 low))

/-! ### Bridge lemmas between high-level predicates and bitmask algebra -/

private theorem maskLow45_val : maskLow 45 = (0x1fffffffffff#64 : Word) := by
  decide

private theorem coversLow45bits_iff_and_maskLow {m : Word} :
    coversLow45bits m ↔ m &&& maskLow 45 = maskLow 45 := by
  rw [maskLow45_val]
  constructor
  · intro h
    -- Extract the 45 concrete hypotheses `m.getLsbD 0 = true, ..., m.getLsbD 44 = true`
    have h0  := h 0  (by decide); have h1  := h 1  (by decide); have h2  := h 2  (by decide)
    have h3  := h 3  (by decide); have h4  := h 4  (by decide); have h5  := h 5  (by decide)
    have h6  := h 6  (by decide); have h7  := h 7  (by decide); have h8  := h 8  (by decide)
    have h9  := h 9  (by decide); have h10 := h 10 (by decide); have h11 := h 11 (by decide)
    have h12 := h 12 (by decide); have h13 := h 13 (by decide); have h14 := h 14 (by decide)
    have h15 := h 15 (by decide); have h16 := h 16 (by decide); have h17 := h 17 (by decide)
    have h18 := h 18 (by decide); have h19 := h 19 (by decide); have h20 := h 20 (by decide)
    have h21 := h 21 (by decide); have h22 := h 22 (by decide); have h23 := h 23 (by decide)
    have h24 := h 24 (by decide); have h25 := h 25 (by decide); have h26 := h 26 (by decide)
    have h27 := h 27 (by decide); have h28 := h 28 (by decide); have h29 := h 29 (by decide)
    have h30 := h 30 (by decide); have h31 := h 31 (by decide); have h32 := h 32 (by decide)
    have h33 := h 33 (by decide); have h34 := h 34 (by decide); have h35 := h 35 (by decide)
    have h36 := h 36 (by decide); have h37 := h 37 (by decide); have h38 := h 38 (by decide)
    have h39 := h 39 (by decide); have h40 := h 40 (by decide); have h41 := h 41 (by decide)
    have h42 := h 42 (by decide); have h43 := h 43 (by decide); have h44 := h 44 (by decide)
    bv_decide
  · intro h i h45
    -- Only 45 possible values for `i < 45`; case-split and solve each with `bv_decide`
    interval_cases i <;> bv_decide

private theorem removeBit_maskLow45_eq_xor {x : Nat} (hx : x < 45) :
    removeBit (maskLow 45) x = maskLow 45 ^^^ (1#64 <<< x) := by
  rw [maskLow45_val]
  interval_cases x <;> decide

/-!
### Low-45 fiber basis

`next64Twice` sends a 128-bit state `(lo, hi)` to a pair of 64-bit outputs.
The *fiber* of a pair is every state that produces it.

Bits `0..44` of `lo` are a basis for that fiber:

- **Enough.** From those 45 bits and the two outputs you can recover the other
  19 bits of `lo`, then `hi`, so the whole state. Any mask that keeps all of
  bits `0..44` therefore separates fibers.
- **Necessary.** Drop any one of those 45 bits and the rest no longer separate
  fibers: two different `lo` values can share the same outputs and still agree
  on every remaining bit.
-/

/-- Recover the full 128-bit state from two outputs and any mask covering bits `0..44` of `lo`. -/
theorem recoverState_of_coversLow45 {m : Word} (hm : coversLow45bits m)
    (s : XoroshiroState) :
    recoverStateFromLow45 (next64Twice s).1 (next64Twice s).2 (s.lo &&& m) = s := by
  have hm' : m &&& maskLow 45 = maskLow 45 := coversLow45bits_iff_and_maskLow.mp hm
  have hsub (x : Word) : extractLsb' 0 45 (x &&& m) = extractLsb' 0 45 x :=
    (maskLow_eq_iff_extractLsb' (by decide) _ _).1 (by rw [BitVec.and_assoc, hm'])
  simp only [recoverStateFromLow45, hsub, high19_eq_high, lo45_parts, unscrambleState_of_real]

/-- Two states with the same two outputs and the same bits `0..44` of `lo` must be equal. -/
theorem uniqueState_of_coversLow45 {m : Word} (hm : coversLow45bits m) :
    uniqueStateGivenMask m := by
  intro s₁ s₂ hstep hmask
  rw [← recoverState_of_coversLow45 hm s₁, ← recoverState_of_coversLow45 hm s₂, hstep, hmask]

/-- Dropping any bit `x < 45` from `maskLow 45` allows distinct states to collide. -/
theorem not_uniqueState_removeBit {x : Nat} (hx : x < 45) :
    ¬ uniqueStateGivenMask (removeBit (maskLow 45) x) := by
  rw [removeBit_maskLow45_eq_xor hx]
  have h := List.all_eq_true.1 ablation_all_ok x (List.mem_range.2 hx)
  unfold checkAblation at h
  split at h
  · contradiction
  · next i lo₁ hi₁ lo₂ hi₂ _ =>
    intro hd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    -- `hd` now gives full state equality `⟨lo₁, hi₁⟩ = ⟨lo₂, hi₂⟩`; project `.lo` via `congrArg`
    exact h.2 (congrArg XoroshiroState.lo (hd ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ h.1.1.2 h.1.2))





/-! ## 8-bit mid-slice recovery

`out2` leaks `t[36:47]`. Guessing `lo[45:53]` (256 candidates) reconstructs every other bit of `lo`. -/

/-- Reconstruct all 64 bits of `lo` from `out1`, `out2`, `lo[0:45]`, and a guess of `lo[45:53]`. -/
def reconstructLo (out1 out2 : Word) (low45 : BitVec 45) (mid8 : BitVec 8) : Word :=
  let lo53   : Word := low45.zeroExtend 64 ||| (mid8.zeroExtend 64 <<< 45)
  let d53    : Word := out1 - lo53
  let r36    : Word := rotl d53 47
  let hi36   : Word := r36 - lo53
  let t36    : Word := hi36 ^^^ lo53
  let lo2_28 : Word := rotl lo53 49 ^^^ t36 ^^^ (t36 <<< 21)
  let q28    : Word := out2 - lo2_28
  let s1_11  : Word := rotl q28 47
  let hi2_11 : Word := s1_11 - lo2_28
  let t36_47 : Word := (extractLsb' 0 11 hi2_11).zeroExtend 64 <<< 36
  let hi47   : Word := (hi36 &&& 0xfffffffff#64) ||| (t36_47 ^^^ (lo53 &&& 0x7ff000000000#64))
  let r47    : Word := hi47 + lo53
  let d_hi11 : Word := (extractLsb' 36 11 r47).zeroExtend 64 <<< 53
  let d_full : Word := (d53 &&& 0x1fffffffffffff#64) ||| d_hi11
  out1 - d_full

/-- `reconstructLo` is exact whenever `mid8 = lo[45:53]`. -/
theorem reconstructLo_real (s : XoroshiroState) :
    reconstructLo (next64Twice s).1 (next64Twice s).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  unfold reconstructLo next64Twice next64 rotl
  bv_decide

/-- Binary-tree search over `2^d` candidates starting at `base` (stack depth = `d = 8`). -/
def findMid8 (out1 out2 : Word) (low45 : BitVec 45) : Nat → Nat → Option Word
  | 0, base =>
    let cand := reconstructLo out1 out2 low45 (BitVec.ofNat 8 base)
    if (extractLsb' 0 45 cand == low45) && matchesSecond out1 out2 cand then
      some cand
    else
      none
  | d + 1, base =>
    let half := 1 <<< d
    match findMid8 out1 out2 low45 d (base + half) with
    | some cand => some cand
    | none      => findMid8 out1 out2 low45 d base

def Solution (out1 out2 maskedLo : Word) : XoroshiroState :=
  let low45 := extractLsb' 0 45 maskedLo
  let lo := (findMid8 out1 out2 low45 8 0).getD (reconstructLo out1 out2 low45 0)
  unscrambleState out1 lo

private theorem findMid8_sound (out1 out2 : Word) (low45 : BitVec 45) :
    ∀ d base {cand : Word},
      findMid8 out1 out2 low45 d base = some cand →
      extractLsb' 0 45 cand = low45 ∧ matchesSecond out1 out2 cand = true
  | 0, base, cand, h => by
    simp only [findMid8] at h
    split at h
    · next hcond =>
      cases h
      simpa [Bool.and_eq_true, beq_iff_eq] using hcond
    · cases h
  | d + 1, base, cand, h => by
    simp only [findMid8] at h
    split at h
    · next cand' hsome =>
      cases h
      exact findMid8_sound out1 out2 low45 d (base + (1 <<< d)) hsome
    · exact findMid8_sound out1 out2 low45 d base h

/-- Any slice in `[base, base + 2^d)` is recovered in `d` stack frames. -/
private theorem findMid8_eq_some (s : XoroshiroState) :
    ∀ d base, base ≤ (extractLsb' 45 8 s.lo).toNat →
      (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) →
      findMid8 (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo) d base = some s.lo
  | 0, base, hlo, hhi => by
    have heq : base = (extractLsb' 45 8 s.lo).toNat := by omega
    simp only [findMid8]
    have hbv : BitVec.ofNat 8 base = extractLsb' 45 8 s.lo := by
      rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hbv, reconstructLo_real s]
    simp [matchesSecond_real]
  | d + 1, base, hlo, hhi => by
    simp only [findMid8]
    have hhalf : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
    split
    · next cand hsome =>
      have hpass := findMid8_sound (next64Twice s).1 (next64Twice s).2
        (extractLsb' 0 45 s.lo) d (base + (1 <<< d)) hsome
      have hlow : s.lo &&& maskLow 45 = cand &&& maskLow 45 :=
        (maskLow_eq_iff_extractLsb' (by decide) _ _).2 hpass.1.symm
      congr 1
      exact (lo_eq_of_low45 s (unscrambleState (next64Twice s).1 cand)
        (pair_of_match hpass.2).symm hlow).symm
    · next hnone =>
      have hlt : (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) := by
        by_contra hge
        have h1 := findMid8_eq_some s d (base + (1 <<< d)) (by omega) (by omega)
        rw [h1] at hnone
        cases hnone
      exact findMid8_eq_some s d base hlo hlt

-- We have three tests here: two on the fibers, one on NOT being as mediocre as the low45
theorem solution_of_coversLow45 {m : Word} (hm : coversLow45bits m)
    (s : XoroshiroState) :
    Solution (next64Twice s).1 (next64Twice s).2 (s.lo &&& m) = s := by
  have hm' : m &&& maskLow 45 = maskLow 45 := coversLow45bits_iff_and_maskLow.mp hm
  have hsub : extractLsb' 0 45 (s.lo &&& m) = extractLsb' 0 45 s.lo :=
    (maskLow_eq_iff_extractLsb' (by decide) _ _).1 (by rw [BitVec.and_assoc, hm'])
  unfold Solution
  have hlt : (extractLsb' 45 8 s.lo).toNat < 0 + (1 <<< 8) := by
    have h := (extractLsb' 45 8 s.lo).isLt
    rw [show 2 ^ 8 = 0 + (1 <<< 8) by decide] at h
    exact h
  dsimp only
  rw [hsub, findMid8_eq_some s 8 0 (Nat.zero_le _) hlt, Option.getD_some]
  exact unscrambleState_of_real s


theorem solution_recovers_unique_fiber {m : Word} (hm : coversLow45bits m)
    (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hmask : s₁.lo &&& m = s₂.lo &&& m) :
    Solution (next64Twice s₁).1 (next64Twice s₁).2 (s₁.lo &&& m) = s₂ := by
  have h_eq : s₁ = s₂ := uniqueState_of_coversLow45 hm s₁ s₂ hstep hmask
  rw [← h_eq]
  exact solution_of_coversLow45 hm s₁

private def benchStates : List XoroshiroState := [
  ⟨0x0123456789abcdef#64, 0xfedcba9876543210#64⟩,
  ⟨0x6a09e667f3bcc909#64, 0x9e3779b97f4a7c15#64⟩,
  ⟨0xdeadbeefcafebabe#64, 0x1337c0d3feedface#64⟩
]

theorem solution_fast :
    (benchStates.all fun s =>
      Solution (next64Twice s).1 (next64Twice s).2 (s.lo &&& maskLow 45) == s) = true := by
  decide
