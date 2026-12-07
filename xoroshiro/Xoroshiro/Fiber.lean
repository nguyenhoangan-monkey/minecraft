import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Std.Tactic.BVDecide

open BitVec

abbrev Word := BitVec 64

def kSilver : Word := 0x6a09e667f3bcc909
def kGolden : Word := 0x9e3779b97f4a7c15
def kMix1   : Word := 0xbf58476d1ce4e5b9
def kMix2   : Word := 0x94d049bb133111eb

structure XoroshiroState where
  lo : Word
  hi : Word
deriving Repr, DecidableEq

def rotl (x : Word) (r : Nat) : Word :=
  x.rotateLeft r

def next64 (s : XoroshiroState) : Word × XoroshiroState :=
  let result := rotl (s.lo + s.hi) 17 + s.lo
  let h'     := s.hi ^^^ s.lo
  let newLo  := rotl s.lo 49 ^^^ h' ^^^ (h' <<< 21)
  let newHi  := rotl h' 28
  (result, { lo := newLo, hi := newHi })

/-- the meat -/
def next64Twice (s : XoroshiroState) : Word × Word :=
  let (out1, s1) := next64 s
  let (out2, _)  := next64 s1
  (out1, out2)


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





/-!
## Portable fiber inverse

`recoverStateFromLow45` is the specification: `Nat.findGreatest` over the high 19 bits of `lo`.
Those are the only unknown bits. `lo[17:24]` and `lo[32:39]` already sit inside the given
low 45, and `t = lo ^^^ hi` is not known until those 19 bits are filled in and
`hi = unscramble out1 lo`. `applyPivots` is the substitution in `(x, t)` coordinates,
where `t` is an input; it does not shrink this fiber.

`liftFrom` runs exactly 40 carry columns, from bit 24 up to bit 63. `simp` unfolds that
fixed recursion and `bv_decide` identifies it with `outputOf`.
-/


/-
The joint modulo-\(2^{24}\) equations determine 14 bits of lo by substitution. In coordinates \(x=\mathrm{lo}\) and \(t=\mathrm{lo}\oplus\mathrm{hi}\), the first output fixes \(x[17:24]\). With that slice filled, the second output fixes \(x[32:39]\). The remaining two 17-bit equations give an exact test for the output pair modulo \(2^{24}\). I implemented this in [Lean (line 712)](~/xrsr-gpt/Xoroshiro128pp.lean:712) and [Python/Z3 (line 62)](~/xrsr-gpt/xoro_lift.py:62).
Operation-aligned decomposition
Write \(w[a:b]\) for bits \(a\) through \(b-1\), and \(A\mathbin\Vert B\) for concatenation with \(A\) high. For \(y=\mathrm{hi}\), the next state \((u,v)\) and output function \(O\) are
\[
\begin{aligned}
t &= x\oplus y,\\
u &= (x[0:15]\mathbin\Vert x[15:64])\oplus t
       \oplus(t[0:43]\mathbin\Vert 0^{21}),\\
v &= t[0:36]\mathbin\Vert t[36:64],\\
s &= (x+y)\bmod 2^{64},\\
O(x,y) &= \big((s[0:47]\mathbin\Vert s[47:64])+x\big)\bmod 2^{64}.
\end{aligned}
\]
The consecutive outputs are \(o_1=O(x,y)\) and \(o_2=O(u,v)\). The input cuts at 15, 43, 36, and 47 account for all four operations. Reference implementation
Exact joint filter at 24 bits
For either state \((a,b)\) and its observed output \(P\), define two carries using unsigned comparisons:
\[
c=\mathbf1\{a[0:47]+b[0:47]\ge 2^{47}\},\qquad
d=\mathbf1\{P[0:17]<a[0:17]\}.
\]
The first is the carry into bit 47 of the inner sum. The second is the carry into bit 17 of the outer sum once its low 17 bits match. With these carries, the arithmetic splits into two linear congruences:
\[
\begin{aligned}
P[0:17] &\equiv a[47:64]+b[47:64]+c+a[0:17] &&\pmod{2^{17}},\\
a[17:24] &\equiv P[17:24]-a[0:7]-b[0:7]-d &&\pmod{128}.
\end{aligned}
\]
Call the seven-bit value on the second line \(F(a,b,P)\). The solver makes two substitutions in order:
1. Set \(x[17:24]=F(x,y,o_1)\), using \(y[0:7]=x[0:7]\oplus t[0:7]\).
2. Compute \(u[0:17]=x[15:32]\oplus t[0:17]\) and \(v[0:7]=t[36:43]\). Then set\[
   x[32:39]=F(u,v,o_2)\oplus t[17:24]\oplus(t[0:3]\ll4).
   \]
The second right-hand side uses the first recovered slice and is independent of \(x[32:39]\). Thus, for each assignment of the other 50 bits of \(x\) and all 64 bits of \(t\), exactly one assignment of the two slices passes these seven-bit equations. Checking the 17-bit congruence at both states completes the exact filter. [Lean equivalence theorem (line 846)](~/xrsr-gpt/Xoroshiro128pp.lean:846)
Exact lift from 24 to 63 bits
Suppose both outputs match through width \(k\), starting at \(k=24\). For each of \((a,b,P)=(x,y,o_1)\) and \((u,v,o_2)\), put \(m=k-17\). The carry into the next column of the upper sum is
\[
C_m=\left\lfloor
\frac{a[0:m]+b[0:m]+a[17:k]+d}{2^m}
\right\rfloor .
\]
To extend from width \(k\) to \(k+1\), compute
\[
z=a_m+b_m+a_k+C_m.
\]
Require \(P_k=z\bmod 2\) at both states, then advance each carry with \(C_{m+1}=\lfloor z/2\rfloor\). The carry can be 2, because this column adds three bit fields. Iterate for \(k=24,\ldots,62\) to obtain residues modulo \(2^{63}\). One further iteration at \(k=63\) verifies both complete outputs. [Lean lift identity (line 811)](~/xrsr-gpt/Xoroshiro128pp.lean:811)

The Python solver keeps unassigned high state bits symbolic throughout. This matters even at width 24, since the first 17 output bits already depend on the high end of the inner sum. To lift a particular state residue, constrain its known low bits and retain extensions having a satisfying full-width completion. For a collision with unknown outputs, instantiate two distinct states against the same symbolic \(o_1,o_2\). [Python solver](~/xrsr-gpt/xoro_lift.py)

Search-size qualification. The 14-bit elimination is exact in the unrestricted \((x,t)\) coordinates. A reduction from \(2^{39}\) to \(2^{25}\) also requires those 14 pivots to be independently enumerable in the specified guess set, with their right-hand sides determined by the remaining guesses. The widths \(28+6+6\) alone give 40 nominal bits. The bit positions and the dependency giving 39 effective bits are needed to establish that restricted count.

Verification. The complete file passed Lean 4.36.0 after small proof repairs in the existing seed-inverse and high19 sections. The Python solver recovered both states of the repository’s known collision. Its complete residue sets also matched direct enumeration on 12 restricted state families at every width from 24 through 64.

 -/

def outputOf (a b : Word) : Word :=
  rotl (a + b) 17 + a

def cong17 (a b P : Word) : Bool :=
  let a47 := extractLsb' 0 47 a
  let b47 := extractLsb' 0 47 b
  let c : BitVec 17 := if a47 + b47 < a47 then 1 else 0
  let rhs := extractLsb' 47 17 a + extractLsb' 47 17 b + c + extractLsb' 0 17 a
  rhs == extractLsb' 0 17 P

def slice7 (a b P : Word) : BitVec 7 :=
  let d : BitVec 7 := if extractLsb' 0 17 P < extractLsb' 0 17 a then 1 else 0
  extractLsb' 17 7 P - extractLsb' 0 7 a - extractLsb' 0 7 b - d

def write7 (x : Word) (start : Nat) (v : BitVec 7) : Word :=
  let mask := (127#64) <<< start
  (x &&& ~~~ mask) ||| ((v.zeroExtend 64) <<< start)

def bit16 (w : Word) (i : Nat) : BitVec 16 :=
  if w.getLsbD i then 1 else 0

/-- Carry into bit 24, from the low 7-bit block plus the borrow at bit 17. -/
def carry24 (a b P : Word) : BitVec 16 :=
  let d : BitVec 16 := if extractLsb' 0 17 P < extractLsb' 0 17 a then 1 else 0
  ((extractLsb' 0 7 a).zeroExtend 16 + (extractLsb' 0 7 b).zeroExtend 16
    + (extractLsb' 17 7 a).zeroExtend 16 + d) >>> 7

/-- Column `k`: bits `k - 17` of `a` and `b`, bit `k` of `a`, plus the incoming carry. -/
def columnAt (a b P : Word) (k : Nat) (C : BitVec 16) : Bool × BitVec 16 :=
  let z := bit16 a (k - 17) + bit16 b (k - 17) + bit16 a k + C
  (z &&& 1 == bit16 P k, z >>> 1)

/-- Exactly 40 columns on a 64-bit word, starting at bit `64 - steps`.
`liftFrom _ _ _ _ 40` is bits `24..63`. The bound is a literal, so `simp` erases the recursion. -/
def liftFrom (a b P : Word) (C : BitVec 16) : Nat → Bool
  | 0 => true
  | steps + 1 =>
    match columnAt a b P (64 - (steps + 1)) C with
    | (ok, C') => ok && liftFrom a b P C' steps

def liftOk (a b P : Word) : Bool :=
  liftFrom a b P (carry24 a b P) 40

def columnAccepts (a b P : Word) : Bool :=
  cong17 a b P && (slice7 a b P == extractLsb' 17 7 a) && liftOk a b P

/-- Erase bits `[17,24)` and `[32,39)`, then write both slices from `(x, t)`. -/
def applyPivots (x t o1v o2v : Word) : Word :=
  let y := x ^^^ t
  let x := write7 x 17 (slice7 x y o1v)
  let u := rotl x 49 ^^^ t ^^^ (t <<< 21)
  let v := rotl t 28
  let corr : BitVec 7 :=
    slice7 u v o2v ^^^ extractLsb' 17 7 t ^^^ ((extractLsb' 0 3 t).zeroExtend 7 <<< 4)
  write7 x 32 corr

def greatestGo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if p i then i else greatestGo p i


/-- The 17-bit head, the forced slice, and the 40 columns `24..63` are `outputOf`. -/
theorem columnAccepts_iff (a b P : Word) :
    columnAccepts a b P = (outputOf a b == P) := by
  simp only [columnAccepts, cong17, slice7, liftOk, liftFrom, columnAt, bit16, carry24,
    outputOf, rotl]
  bv_decide

theorem pivots_restored (lo hi : Word) (g1 g2 : BitVec 7) :
    applyPivots (write7 (write7 lo 17 g1) 32 g2) (lo ^^^ hi) (o1 ⟨lo, hi⟩) (o2 ⟨lo, hi⟩) = lo := by
  unfold applyPivots write7 slice7 o1 o2 s0 s1 lo2 hi2 tOf rotl
  bv_decide

theorem greatestGo_eq_findGreatest (p : Nat → Bool) (n : Nat) :
    greatestGo p (n + 1) = Nat.findGreatest (fun c => p c = true) n := by
  induction n with
  | zero =>
    simp only [Nat.findGreatest_zero]
    cases hp : p 0 <;> simp [greatestGo, hp]
  | succ n ih =>
    rw [show greatestGo p (n + 1 + 1) =
        if p (n + 1) then n + 1 else greatestGo p (n + 1) from rfl]
    rw [Nat.findGreatest_succ (P := fun c => p c = true), ih]

theorem o2_eq_outputOf (s : XoroshiroState) :
    o2 s = outputOf (lo2 s) (hi2 s) := by
  unfold o2 s1 outputOf
  rfl


/-- Same countdown as `Nat.findGreatest`, kept out of the specification. -/
def fiberIndex (out1 out2 : Word) (low : BitVec 45) : Nat :=
  Nat.findGreatest
    (fun c => matchesSecond out1 out2 (loOf45 low (BitVec.ofNat 19 c)) = true)
    (2 ^ 19 - 1)

theorem fiberIndex_spec (out1 out2 : Word) (low : BitVec 45) :
  fiberIndex out1 out2 low =
    Nat.findGreatest
      (fun c => matchesSecond out1 out2 (loOf45 low (BitVec.ofNat 19 c)) = true)
      (2 ^ 19 - 1) := rfl

def Solution (out1 out2 maskedLo : Word) : XoroshiroState :=
  let low := extractLsb' 0 45 maskedLo
  unscrambleState out1 (loOf45 low (BitVec.ofNat 19 (fiberIndex out1 out2 low)))


-- We have three tests here: two on the fibers, one on NOT being as mediocre as the low45
theorem solution_of_coversLow45 {m : Word} (hm : coversLow45bits m)
    (s : XoroshiroState) :
    Solution (next64Twice s).1 (next64Twice s).2 (s.lo &&& m) = s :=
  recoverState_of_coversLow45 hm s

theorem solution_recovers_unique_fiber {m : Word} (hm : coversLow45bits m)
    (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hmask : s₁.lo &&& m = s₂.lo &&& m) :
    Solution (next64Twice s₁).1 (next64Twice s₁).2 (s₁.lo &&& m) = s₂ := by
  have h_eq : s₁ = s₂ := uniqueState_of_coversLow45 hm s₁ s₂ hstep hmask
  rw [← h_eq]
  exact solution_of_coversLow45 hm s₁

theorem o1_recoverStateFromLow45 (out1 out2 maskedLo : Word) :
    o1 (recoverStateFromLow45 out1 out2 maskedLo) = out1 := by
  dsimp only [recoverStateFromLow45, unscrambleState, o1, s0, unscramble]
  exact out1_of_unscramble out1 _

theorem solution_ne_model : Solution ≠ recoverStateFromLow45 := by
  intro h
  have h1 : o1 (Solution 1 1 0) = 1 := by
    rw [congrFun (congrFun (congrFun h 1) 1) 0]
    exact o1_recoverStateFromLow45 1 1 0
  revert h1
  decide
