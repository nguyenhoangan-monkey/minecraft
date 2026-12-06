import Mathlib.Data.Nat.Find
import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

open BitVec

/-! # 1. State Extensionality, Mask & BitVec Helpers -/

theorem XoroshiroState.ext_iff {s₁ s₂ : XoroshiroState} :
    s₁ = s₂ ↔ s₁.lo = s₂.lo ∧ s₁.hi = s₂.hi := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro h
    rcases s₁ with ⟨lo₁, hi₁⟩
    rcases s₂ with ⟨lo₂, hi₂⟩
    obtain ⟨hlo, hhi⟩ := h
    subst hlo
    subst hhi
    rfl

theorem XoroshiroState.ext {s₁ s₂ : XoroshiroState}
    (hlo : s₁.lo = s₂.lo) (hhi : s₁.hi = s₂.hi) : s₁ = s₂ :=
  XoroshiroState.ext_iff.2 ⟨hlo, hhi⟩

/-! ## Mask algebra & slice equivalence -/

def maskLow (n : Nat) : Word := ((1 : Word) <<< n) - 1

def maskLeOk : Bool :=
  (List.range 65).all fun m =>
    (List.range (m + 1)).all fun n => maskLow n &&& maskLow m == maskLow n

theorem maskLeOk_true : maskLeOk = true := by
  native_decide

theorem maskLow_and_of_le {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) :
    maskLow n &&& maskLow m = maskLow n := by
  have h := maskLeOk_true
  simp only [maskLeOk, List.all_eq_true, List.mem_range] at h
  have h1 := h m (Nat.lt_succ_of_le hm)
  have h2 := h1 n (Nat.lt_succ_of_le hn)
  simpa [beq_iff_eq] using h2

theorem and_mask_mono {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (x : Word) :
    x &&& maskLow n = (x &&& maskLow m) &&& maskLow n := by
  have hcomm : maskLow m &&& maskLow n = maskLow n := by
    rw [BitVec.and_comm, maskLow_and_of_le hn hm]
  calc
    x &&& maskLow n = x &&& (maskLow m &&& maskLow n) := by rw [hcomm]
    _ = (x &&& maskLow m) &&& maskLow n := by rw [← BitVec.and_assoc]

theorem low_imp_lower {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (x y : Word)
    (h : x &&& maskLow m = y &&& maskLow m) : x &&& maskLow n = y &&& maskLow n := by
  rw [and_mask_mono hn hm x, and_mask_mono hn hm y, h]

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

/-- Single bridge between bitmasking (`&&& maskLow n`) and slicing (`extractLsb' 0 n`). -/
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

/-! ## Rotation windows -/

theorem extractLsb'_rotl (x : Word) (r n : Nat) (hr : r ≤ 64) (hn : n ≤ r) :
    extractLsb' 0 n (rotl x r) = extractLsb' (64 - r) n x := by
  apply eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi (Nat.le_trans hn hr)
  simp only [rotl, getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_rotateLeft]
  by_cases hfull : r = 64
  · subst hfull
    simp [show ¬ i < (0 : Nat) by omega, hi64]
  · have hlt : r < 64 := Nat.lt_of_le_of_ne hr hfull
    rw [Nat.mod_eq_of_lt hlt]
    have hir : i < r := Nat.lt_of_lt_of_le hi hn
    simp [hir]


def carryInto (x y : Word) (i : Nat) : Bool :=
  ((extractLsb' 0 i x).setWidth (i + 1) + (extractLsb' 0 i y).setWidth (i + 1)).getLsbD i

theorem sum_window_47_17 (x y : Word) :
    extractLsb' 47 17 (x + y)
      = extractLsb' 47 17 x + extractLsb' 47 17 y
        + (if carryInto x y 47 then (1 : BitVec 17) else 0) := by
  unfold carryInto; bv_decide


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

/-- Same state the imported `next64` writes. -/
def xoroState (s : XoroshiroState) : XoroshiroState where
  lo := lo2 s
  hi := hi2 s

theorem xoroState_eq_next64 (s : XoroshiroState) : xoroState s = (next64 s).2 := by
  unfold xoroState lo2 hi2 tOf; rfl

theorem o1_eq_step (s : XoroshiroState) : o1 s = (next64Twice s).1 := by
  unfold o1 s0; rfl

theorem o2_eq_step (s : XoroshiroState) : o2 s = (next64Twice s).2 := by
  unfold o2 s1 lo2 hi2 tOf; rfl

theorem next64Twice_parts (s : XoroshiroState) : next64Twice s = (o1 s, o2 s) :=
  Prod.ext (o1_eq_step s).symm (o2_eq_step s).symm

/-- Anchor: one fully-reduced step, so a later refactor that drifts is caught. -/
theorem anchor_step :
    next64Twice ⟨0x0123456789abcdef, 0xfedcba9876543210⟩
      = (0x0123456789abcdee, 0xa06b17e864202464) := by
  native_decide

theorem step_out1 (s : XoroshiroState) :
    (next64Twice s).1 = rotl (s.lo + s.hi) 17 + s.lo := by
  rw [← o1_eq_step, o1, s0]

theorem step_out2_state (s : XoroshiroState) :
    let t := s.hi ^^^ s.lo
    let newLo := rotl s.lo 49 ^^^ t ^^^ (t <<< 21)
    let newHi := rotl t 28
    (next64Twice s).2 = rotl (newLo + newHi) 17 + newLo := by
  rw [← o2_eq_step]
  simp [o2, s1, lo2, hi2, tOf]

/-! ## Unscramble (`hi` from `out₁` and `lo`) -/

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


/-! # 3. Slice & `d17` Analysis -/

def d17 (s : XoroshiroState) : BitVec 17 := extractLsb' 47 17 (s.lo + s.hi)

theorem rotl17_low (x : Word) : extractLsb' 0 17 (rotl x 17) = extractLsb' 47 17 x :=
  extractLsb'_rotl x 17 17 (by decide) (by decide)

theorem d17_eq (s : XoroshiroState) :
    d17 s = extractLsb' 0 17 (next64Twice s).1 - extractLsb' 0 17 s.lo := by
  rw [← o1_eq_step]
  rcases s with ⟨lo, hi⟩
  unfold d17 o1 s0 rotl; bv_decide

theorem d17_of_out1_low17 (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : extractLsb' 0 17 s₁.lo = extractLsb' 0 17 s₂.lo) :
    d17 s₁ = d17 s₂ := by
  rw [d17_eq, d17_eq, hout, hl]

theorem d17_unique_of_out1 {n : Nat} (hn : 17 ≤ n) (h64 : n ≤ 64)
    (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : s₁.lo &&& maskLow n = s₂.lo &&& maskLow n) :
    d17 s₁ = d17 s₂ := by
  apply d17_of_out1_low17 s₁ s₂ hout
  exact (maskLow_eq_iff_extractLsb' (by decide) _ _).1 (low_imp_lower hn h64 _ _ hl)

theorem d17_carry (s : XoroshiroState) :
    d17 s
      = extractLsb' 47 17 s.lo + extractLsb' 47 17 s.hi
        + (if carryInto s.lo s.hi 47 then (1 : BitVec 17) else 0) := by
  unfold d17
  exact sum_window_47_17 s.lo s.hi

theorem anchor_d17 :
    d17 ⟨0x0123456789abcdef, 0xfedcba9876543210⟩ = 0x1ffff := by
  unfold d17; native_decide


/-! # 4. Preimage Deduction & Unified Fiber Basis -/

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

def MaskDetermines (m : Word) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo &&& m = s₂.lo &&& m →
    s₁.lo = s₂.lo

def recoverState (out1 out2 maskedLo : Word) : XoroshiroState :=
  let low := extractLsb' 0 45 maskedLo
  unscrambleState out1 (loOf45 low (high19 out1 out2 low))

/-!
### Low-45 Fiber Basis
- **Bits `45..63` are redundant:** Keeping bits `0..44` lets you deduce `high19`,
  recover the full state, and separate fibers.
- **Bits `0..44` are essential:** Dropping any single bit `x < 45` creates a collision.
-/

/-- 1. Retaining bits `0..44` recovers the full 128-bit state. -/
theorem recoverState_of_maskLow45 {m : Word} (hm : m &&& maskLow 45 = maskLow 45)
    (s : XoroshiroState) :
    recoverState (next64Twice s).1 (next64Twice s).2 (s.lo &&& m) = s := by
  have hsub (x : Word) : extractLsb' 0 45 (x &&& m) = extractLsb' 0 45 x :=
    (maskLow_eq_iff_extractLsb' (by decide) _ _).1 (by rw [BitVec.and_assoc, hm])
  simp only [recoverState, hsub, high19_eq_high, lo45_parts, unscrambleState_of_real]

/-- 2. Any mask covering bits `0..44` separates fibers. -/
theorem maskDetermines_of_maskLow45 {m : Word} (hm : m &&& maskLow 45 = maskLow 45) :
    MaskDetermines m := by
  intro s₁ s₂ hstep hmask
  rw [← recoverState_of_maskLow45 hm s₁, ← recoverState_of_maskLow45 hm s₂, hstep, hmask]

/-- 3. Dropping any single bit `x < 45` from `maskLow 45` breaks `MaskDetermines`. -/
theorem not_maskDetermines_ablate_maskLow45 {x : Nat} (hx : x < 45) :
    ¬ MaskDetermines (maskLow 45 ^^^ (1#64 <<< x)) := by
  have h := List.all_eq_true.1 ablation_all_ok x (List.mem_range.2 hx)
  unfold checkAblation at h
  split at h
  · contradiction
  · next i lo₁ hi₁ lo₂ hi₂ _ =>
    intro hd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact h.2 (hd ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ h.1.1.2 h.1.2)


def hiCol₁ : XoroshiroState where
  lo := 0xf98d0f5656c92735
  hi := 0xf888a401dc81e5dc

def hiCol₂ : XoroshiroState where
  lo := 0xf98d0f56562b0d22
  hi := 0x05922401dd20003e

def HighDetermines (n : Nat) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo >>> (64 - n) = s₂.lo >>> (64 - n) →
    s₁.lo = s₂.lo

theorem not_HighDetermines_40 : ¬ HighDetermines 40 := by
  intro hd
  have stepEq : next64Twice hiCol₁ = next64Twice hiCol₂ := by native_decide
  have highEq : hiCol₁.lo >>> 24 = hiCol₂.lo >>> 24 := by unfold hiCol₁ hiCol₂; native_decide
  have ne : hiCol₁.lo ≠ hiCol₂.lo := by unfold hiCol₁ hiCol₂; native_decide
  exact ne (hd hiCol₁ hiCol₂ stepEq highEq)

def sparse17₁ : XoroshiroState where
  lo := 11248635376372277944
  hi := 10383088529294729827

def sparse17₂ : XoroshiroState where
  lo := 6882143377098269368
  hi := 14749613842258918411

theorem not_MaskDetermines_low17_or_bit44 :
    ¬ MaskDetermines (0x10000001ffff#64) := by
  intro hd
  have stepEq : next64Twice sparse17₁ = next64Twice sparse17₂ := by native_decide
  have maskEq : sparse17₁.lo &&& 0x10000001ffff#64 = sparse17₂.lo &&& 0x10000001ffff#64 := by
    unfold sparse17₁ sparse17₂; native_decide
  have ne : sparse17₁.lo ≠ sparse17₂.lo := by unfold sparse17₁ sparse17₂; native_decide
  exact ne (hd sparse17₁ sparse17₂ stepEq maskEq)


/-- Agreeing on `lo[0:48)` and on `out₁` does not preserve `out₂`. -/
theorem no_upward_cone :
    let s : XoroshiroState := ⟨0x0123456789abcdef, 0xfedcba9876543210⟩
    let lo' : Word := 0x0122456789abcdef
    let o1v := (next64Twice s).1
    let o2v := (next64Twice s).2
    let s' : XoroshiroState := unscrambleState o1v lo'
    let o2' := (next64Twice s').2
    s.lo &&& maskLow 48 = lo' &&& maskLow 48 ∧ unscramble o1v s.lo = s.hi ∧ o2v &&& 1 ≠ o2' &&& 1 := by
  native_decide

/-- A pure bit-44 differential on `lo` is not a collision. -/
theorem no_delta_only_bit44 (lo hi₁ hi₂ : Word)
    (h1 : o1 ⟨lo, hi₁⟩ = o1 ⟨lo ^^^ 0x100000000000#64, hi₂⟩)
    (h2 : o2 ⟨lo, hi₁⟩ = o2 ⟨lo ^^^ 0x100000000000#64, hi₂⟩) : False := by
  unfold o1 s0 rotl at h1
  unfold o2 s1 lo2 hi2 tOf rotl at h2
  bv_decide (config := { timeout := 60, solverMode := .counterexample, trimProofs := false })


/-! ## SplitMix64 seeding (`unmix64` / `xSetSeedPrev`) -/

def xoroStatePrev (s : XoroshiroState) : XoroshiroState :=
  let t := rotl s.hi 36
  let lo0 := rotl (s.lo ^^^ t ^^^ (t <<< 21)) 15
  ⟨lo0, t ^^^ lo0⟩

theorem xoroStatePrev_left (s : XoroshiroState) :
    xoroStatePrev (xoroState s) = s := by
  rcases s with ⟨lo, hi⟩
  apply XoroshiroState.ext
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_right (s : XoroshiroState) :
    xoroState (xoroStatePrev s) = s := by
  rcases s with ⟨lo, hi⟩
  apply XoroshiroState.ext
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

def kMix2Inv : Word := 0x319642b2d24d8ec3
def kMix1Inv : Word := 0x96de1b173f119089

def invXorShr30 (y : Word) : Word :=
  let y := y ^^^ (y >>> 30)
  y ^^^ (y >>> 60)

def invXorShr27 (y : Word) : Word :=
  let y := y ^^^ (y >>> 27)
  y ^^^ (y >>> 54)

def invXorShr31 (y : Word) : Word :=
  let y := y ^^^ (y >>> 31)
  y ^^^ (y >>> 62)

def unmix64 (y : Word) : Word :=
  let y := invXorShr31 y * kMix2Inv
  invXorShr30 (invXorShr27 y * kMix1Inv)

theorem invXorShr30_spec (x : Word) : invXorShr30 (x ^^^ (x >>> 30)) = x := by
  unfold invXorShr30; bv_decide

theorem invXorShr27_spec (x : Word) : invXorShr27 (x ^^^ (x >>> 27)) = x := by
  unfold invXorShr27; bv_decide

theorem invXorShr31_spec (x : Word) : invXorShr31 (x ^^^ (x >>> 31)) = x := by
  unfold invXorShr31; bv_decide

theorem kMix1_mul_inv : kMix1 * kMix1Inv = 1 := by
  native_decide

theorem kMix2_mul_inv : kMix2 * kMix2Inv = 1 := by
  native_decide

theorem mul_kMix1_inv (z : Word) : (z * kMix1) * kMix1Inv = z := by
  rw [BitVec.mul_assoc, kMix1_mul_inv]; simp

theorem mul_kMix2_inv (z : Word) : (z * kMix2) * kMix2Inv = z := by
  rw [BitVec.mul_assoc, kMix2_mul_inv]; simp

theorem unmix64_mix64 (x : Word) : unmix64 (mix64 x) = x := by
  simp only [unmix64, mix64, invXorShr31_spec, mul_kMix2_inv,
    invXorShr27_spec, mul_kMix1_inv, invXorShr30_spec]

theorem invXorShr30_inv (y : Word) :
    invXorShr30 y ^^^ (invXorShr30 y >>> 30) = y := by
  unfold invXorShr30; bv_decide

theorem invXorShr27_inv (y : Word) :
    invXorShr27 y ^^^ (invXorShr27 y >>> 27) = y := by
  unfold invXorShr27; bv_decide

theorem invXorShr31_inv (y : Word) :
    invXorShr31 y ^^^ (invXorShr31 y >>> 31) = y := by
  unfold invXorShr31; bv_decide

theorem kMix1Inv_mul : kMix1Inv * kMix1 = 1 := by
  rw [BitVec.mul_comm, kMix1_mul_inv]

theorem kMix2Inv_mul : kMix2Inv * kMix2 = 1 := by
  rw [BitVec.mul_comm, kMix2_mul_inv]

theorem mul_inv_kMix1 (z : Word) : (z * kMix1Inv) * kMix1 = z := by
  rw [BitVec.mul_assoc, kMix1Inv_mul]; simp

theorem mul_inv_kMix2 (z : Word) : (z * kMix2Inv) * kMix2 = z := by
  rw [BitVec.mul_assoc, kMix2Inv_mul]; simp

theorem mix64_unmix64 (y : Word) : mix64 (unmix64 y) = y := by
  simp only [mix64, unmix64, invXorShr30_inv, mul_inv_kMix1, invXorShr27_inv,
    mul_inv_kMix2, invXorShr31_inv]

theorem xSetSeed_lo (seed : Word) : unmix64 (xSetSeed seed).lo ^^^ kSilver = seed := by
  simp only [xSetSeed, unmix64_mix64]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def xSetSeedPrev (s : XoroshiroState) : Option Word :=
  let z := unmix64 s.lo
  if mix64 (z + kGolden) = s.hi then some (z ^^^ kSilver) else none

theorem xSetSeedPrev_eq_seed (seed : Word) :
    xSetSeedPrev (xSetSeed seed) = some seed := by
  unfold xSetSeedPrev xSetSeed
  have hunmix := unmix64_mix64 (seed ^^^ kSilver)
  simp only [hunmix]
  split
  · next _h =>
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · next h =>
      contradiction

/-! ## Java `nextLong` packing & decoration hash -/

def packJ (hi32 lo32 : BitVec 32) : Word :=
  hi32.signExtend 64 <<< 32 + lo32.signExtend 64

def unpackHi (res : Word) : BitVec 32 :=
  let lo := extractLsb' 0 32 res
  let raw := extractLsb' 32 32 res
  if lo.getLsbD 31 then raw + 1 else raw

def unpackLo (res : Word) : BitVec 32 := extractLsb' 0 32 res

theorem packJ_lo (h l : BitVec 32) : extractLsb' 0 32 (packJ h l) = l := by
  unfold packJ; bv_decide

theorem packJ_hi (h l : BitVec 32) :
    extractLsb' 32 32 (packJ h l) = h - (if l.getLsbD 31 then 1 else 0) := by
  unfold packJ; bv_decide

theorem unpack_pack_hi (h l : BitVec 32) : unpackHi (packJ h l) = h := by
  unfold unpackHi packJ; bv_decide

theorem unpack_pack_lo (h l : BitVec 32) : unpackLo (packJ h l) = l := by
  unfold unpackLo packJ; bv_decide

theorem nextLongJ_pack (s : XoroshiroState) :
    (nextLongJ s).1
      = packJ ((next64 s).1.extractLsb' 32 32)
          ((next64 (next64 s).2).1.extractLsb' 32 32) := by
  unfold nextLongJ packJ; rfl

theorem nextLongJ_lo (s : XoroshiroState) :
    unpackLo (nextLongJ s).1 = extractLsb' 32 32 (next64 (next64 s).2).1 := by
  rw [nextLongJ_pack, unpackLo, packJ_lo]

theorem nextLongJ_state (s : XoroshiroState) :
    (nextLongJ s).2 = (next64 (next64 s).2).2 := by
  unfold nextLongJ; rfl

theorem nextLongJ_state_twice (s : XoroshiroState) :
    (nextLongJ s).2 = xoroState (xoroState s) := by
  rw [nextLongJ_state, ← xoroState_eq_next64, ← xoroState_eq_next64]

def decorationSeedRaw (worldSeed chunkX chunkZ : Word) : Word :=
  let s := xSetSeed worldSeed
  let (r1, r2) := next64Twice s
  ((16 * chunkX) * (r1 ||| 1) + (16 * chunkZ) * (r2 ||| 1)) ^^^ worldSeed

theorem decoration_chunk_zero (w : Word) : decorationSeedRaw w 0 0 = w := by
  unfold decorationSeedRaw
  simp [BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero, BitVec.zero_xor]
