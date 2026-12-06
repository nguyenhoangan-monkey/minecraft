/-
  Xoroshiro128++ — development on top of `Xoroshiro.WorldToDecoration`.

  State, `rotl`, `mix64`, `xSetSeed`, `next64`, `next64Twice`, `nextLongJ`,
  and `decorationSeed` live in that import. The import's output map takes
  two `Word`s; `next64Twice s` is definitionally that map on `s.lo` and `s.hi`.
  Fiber lemmas below are stated on `next64Twice`.

  Closed here, by slice algebra plus one `bv_decide`:
    * `d17 = (lo + hi)[47:64) = out₁[0:17) - lo[0:17)`
    * therefore `d17_unique` under `maskLow 47`, and it only needs `out₁` and `lo[0:17)`
    * the 44-bit collision agrees on `d17` and does not live in a 47-fiber
    * `xoroState` is a bijection, inverse `xoroStatePrev`
    * SplitMix64 `mix64` / `unmix64` / `xSetSeed`
    * `high19` / `revState19` recover the exact preimage state from the two
      outputs and `lo[0:45)`

  `LowDetermines` is settled: false at `44` (explicit collision), true at `45`
  (`bv_decide` / CaDiCaL, LRAT-checked). `46` and `47` follow by monotonicity.
  No single bit of `maskLow 45` can be dropped: each one-bit deletion is SAT.

  `LowDetermines_45` and `LowDetermines_47` are deprecated. The bitblast is
  sealed in `lo_eq_of_low45`; the statement to use is `stateEq_of_low45`
  (both words of the state) and `stateEq_of_low_ge` for every wider mask.
  See the section "Deprecating the fiber lemmas".

  `hi[0:47)` and `carryInto · · 47` are NOT functions of `out₁` and `lo[0:47)`.
  `unscramble` reads the whole of `lo`. `revState19` searches the unknown 19 bits.
-/
import Xoroshiro.WorldToDecoration
import Std.Tactic.BVDecide

open BitVec

instance : Inhabited XoroshiroState := ⟨⟨0, 0⟩⟩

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


def maskLow (n : Nat) : Word := ((1 : Word) <<< n) - 1

/-! ## Mask algebra -/

def maskLeOk : Bool :=
  (List.range 65).all fun m => (List.range (m + 1)).all fun n => maskLow n &&& maskLow m == maskLow n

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

theorem maskLow_zero : maskLow 0 = 0 := by
  unfold maskLow
  native_decide

theorem maskLow_one : maskLow 1 = 1 := by
  unfold maskLow
  native_decide

theorem maskLow_64 : maskLow 64 = -1 := by
  unfold maskLow
  native_decide

theorem maskLow_and_self (n : Nat) (hn : n ≤ 64) : maskLow n &&& maskLow n = maskLow n :=
  maskLow_and_of_le (Nat.le_refl n) hn

/-! ## Rotation windows

The low `n` bits of `rotl x r` are `x[64 - r, 64 - r + n)` when that window
lies entirely in the bits rotation copied down from the top, i.e. `n ≤ r ≤ 64`.
That is the non-wrapping case of `BitVec.getLsbD_rotateLeft`. The bound
`r + n ≤ 64` is not the right cut: it excludes `rotl x 49` and is false when
the window crosses the seam (`r = 1`, `n = 2`).
-/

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

theorem rotl_64 (x : Word) : rotl x 64 = x := by
  unfold rotl; bv_decide

theorem rotl_0 (x : Word) : rotl x 0 = x := by
  unfold rotl; bv_decide

theorem rotl_rotl_17_47 (x : Word) : rotl (rotl x 17) 47 = x := by
  unfold rotl; bv_decide

theorem rotl_rotl_49_15 (x : Word) : rotl (rotl x 49) 15 = x := by
  unfold rotl; bv_decide

theorem rotl_rotl_28_36 (x : Word) : rotl (rotl x 28) 36 = x := by
  unfold rotl; bv_decide

theorem rotl_add_mod (x : Word) : rotl x 17 = rotl x (17 + 64) := by
  unfold rotl; bv_decide

/-! ## Arithmetic windows

Addition and subtraction on `BitVec` are homomorphisms on a low window:
`(x + y)[0:n) = x[0:n) + y[0:n)` for `n ≤ 64`, carry out of the window
discarded by the truncation. Addition is `BitVec.extractLsb'_add`. Subtraction
is the same fact for negation, via `toNat` modulo `2 ^ n`.
-/

private theorem twoPow_sub_mod {n a : Nat} (hn : n ≤ 64) (ha : a ≤ 2 ^ 64) :
    (2 ^ 64 - a) % 2 ^ n = (2 ^ n - a % 2 ^ n) % 2 ^ n := by
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have hmpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hrlt : a % 2 ^ n < 2 ^ n := Nat.mod_lt _ hmpos
  have hq : a = 2 ^ n * (a / 2 ^ n) + a % 2 ^ n := (Nat.div_add_mod a (2 ^ n)).symm
  by_cases hz : a % 2 ^ n = 0
  · have hdiva : 2 ^ n ∣ a := (Nat.dvd_iff_mod_eq_zero (m := 2 ^ n) (n := a)).2 hz
    have hdiv : 2 ^ n ∣ 2 ^ 64 - a := Nat.dvd_sub hdvd hdiva
    simp [hz, Nat.mod_eq_zero_of_dvd hdiv]
  · have hrpos : 0 < a % 2 ^ n := Nat.pos_of_ne_zero hz
    let q := a / 2 ^ n
    let r := a % 2 ^ n
    have hq' : a = 2 ^ n * q + r := by
      simpa [q, r] using (Nat.div_add_mod a (2 ^ n)).symm
    have hrlt : r < 2 ^ n := by simpa [r] using Nat.mod_lt a hmpos
    have hquot : 1 ≤ 2 ^ 64 / 2 ^ n :=
      Nat.succ_le_of_lt (Nat.div_pos (Nat.pow_le_pow_right (by decide) hn) hmpos)
    have hqr : 2 ^ n * q ≤ 2 ^ 64 - r := by
      have : 2 ^ n * q + r ≤ 2 ^ 64 := by rw [← hq']; exact ha
      omega
    have hsub : 2 ^ 64 - a = 2 ^ 64 - r - 2 ^ n * q := by
      calc
        2 ^ 64 - a = 2 ^ 64 - (2 ^ n * q + r) := by rw [hq']
        _ = 2 ^ 64 - (r + 2 ^ n * q) := by rw [Nat.add_comm]
        _ = 2 ^ 64 - r - 2 ^ n * q := by rw [← Nat.sub_sub]
    have h1 : (2 ^ 64 - r - 2 ^ n * q) % 2 ^ n = (2 ^ 64 - r) % 2 ^ n :=
      Nat.sub_mul_mod (n := 2 ^ n) (k := q) (x := 2 ^ 64 - r) hqr
    have hk : 2 ^ 64 = 2 ^ n * (2 ^ 64 / 2 ^ n) := (Nat.mul_div_cancel' hdvd).symm
    have hsplit : 2 ^ 64 - r = 2 ^ n * (2 ^ 64 / 2 ^ n - 1) + (2 ^ n - r) := by
      calc
        2 ^ 64 - r = 2 ^ n * (2 ^ 64 / 2 ^ n) - r := by rw [← hk]
        _ = 2 ^ n * ((2 ^ 64 / 2 ^ n - 1) + 1) - r := by rw [Nat.sub_add_cancel hquot]
        _ = 2 ^ n * (2 ^ 64 / 2 ^ n - 1) + 2 ^ n - r := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ n * (2 ^ 64 / 2 ^ n - 1) + (2 ^ n - r) := Nat.add_sub_assoc (Nat.le_of_lt hrlt) _
    have hlt : 2 ^ n - r < 2 ^ n := Nat.sub_lt hmpos (by simpa [r] using hrpos)
    have h2 : (2 ^ 64 - r) % 2 ^ n = (2 ^ n - r) % 2 ^ n := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hgoal : (2 ^ 64 - a) % 2 ^ n = (2 ^ n - r) % 2 ^ n := by rw [hsub, h1, h2]
    simpa [r] using hgoal

theorem extractLsb'_neg_low {n : Nat} (hn : n ≤ 64) (y : Word) :
    extractLsb' 0 n (-y) = -extractLsb' 0 n y := by
  apply eq_of_toNat_eq
  simp only [extractLsb'_toNat, toNat_neg, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
  exact twoPow_sub_mod hn (Nat.le_of_lt y.isLt)

theorem extractLsb'_add_low {n : Nat} (hn : n ≤ 64) (x y : Word) :
    extractLsb' 0 n (x + y) = extractLsb' 0 n x + extractLsb' 0 n y :=
  extractLsb'_add hn

theorem extractLsb'_sub_low {n : Nat} (hn : n ≤ 64) (x y : Word) :
    extractLsb' 0 n (x - y) = extractLsb' 0 n x - extractLsb' 0 n y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, extractLsb'_add_low hn, extractLsb'_neg_low hn]

/-! ## Adder -/

def fullAdder (a b cin : Bool) : Bool × Bool :=
  (xor a (xor b cin), (a && b) || (cin && xor a b))

theorem fullAdder_bits (a b cin : Bool) :
    ((fullAdder a b cin).1.toNat + 2 * (fullAdder a b cin).2.toNat)
      = a.toNat + b.toNat + cin.toNat := by
  cases a <;> cases b <;> cases cin <;> decide

def carryInto (x y : Word) (i : Nat) : Bool :=
  ((extractLsb' 0 i x).setWidth (i + 1) + (extractLsb' 0 i y).setWidth (i + 1)).getLsbD i

theorem add_bit0 (x y : Word) : (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  bv_decide

theorem sub_bit0 (x y : Word) : (x - y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  bv_decide

theorem sum_window_47_17 (x y : Word) :
    extractLsb' 47 17 (x + y)
      = extractLsb' 47 17 x + extractLsb' 47 17 y
        + (if carryInto x y 47 then (1 : BitVec 17) else 0) := by
  unfold carryInto; bv_decide

theorem carryInto_zero (x y : Word) : carryInto x y 0 = false := by
  unfold carryInto; bv_decide

theorem carryInto_succ_bit0 (x y : Word) :
    carryInto x y 1 = (x.getLsbD 0 && y.getLsbD 0) := by
  unfold carryInto; bv_decide

/-! ## The step

```
out₁ = rotl (lo + hi) 17 + lo
t    = hi ^^^ lo
lo'  = rotl lo 49 ^^^ t ^^^ (t <<< 21)
hi'  = rotl t 28
out₂ = rotl (lo' + hi') 17 + lo'
```

Every arrow below takes and returns `XoroshiroState`. `rcases` before
`bv_decide`: the bitblaster wants four `Word`s, not structure projections.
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

/-- Same state the imported `next64` writes. Not a second transition. -/
def xoroState (s : XoroshiroState) : XoroshiroState where
  lo := lo2 s
  hi := hi2 s

theorem xoroState_eq_next64 (s : XoroshiroState) : xoroState s = (next64 s).2 := by
  unfold xoroState lo2 hi2 tOf
  rfl

/-- Defeq goes through `«Xoroshiro128++»`, not through unfolding `next64Twice`
(that match does not reduce to `o1`/`o2`). -/
theorem o1_eq_step (s : XoroshiroState) : o1 s = (next64Twice s).1 := by
  unfold o1 s0
  rfl

theorem o2_eq_step (s : XoroshiroState) : o2 s = (next64Twice s).2 := by
  unfold o2 s1 lo2 hi2 tOf
  rfl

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

/-! ## Unscramble

`out₁ = rotl (lo + hi) 17 + lo` solves uniquely for `hi` once `lo` is known:
`hi = rotl (out₁ - lo) 47 - lo`.
The inverse rotation of 17 is 47, and both the outer and the inner addition
cancel. This uses all 64 bits of `lo`.
-/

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
  rcases s with ⟨lo, hi⟩
  rw [«next64Twice_iff_Xoroshiro128++»]
  simpa [«Xoroshiro128++»] using unscramble_spec lo hi

theorem out1_of_unscramble (out lo : Word) :
    rotl (lo + (rotl (out - lo) 47 - lo)) 17 + lo = out := by
  unfold rotl; bv_decide

theorem unscrambleState_of_real (s : XoroshiroState) :
    unscrambleState (next64Twice s).1 s.lo = s := by
  rcases s with ⟨lo, hi⟩
  unfold unscrambleState
  apply congrArg (XoroshiroState.mk lo)
  exact unscramble_of_real ⟨lo, hi⟩

/-! ## State transition, both directions

The output scrambler is not invertible from `out` alone. The underlying
128-bit state map is a bijection, with inverse

```
t   = rotl hi 36
lo₀ = rotl (lo ^^^ t ^^^ (t <<< 21)) 15
hi₀ = t ^^^ lo₀
```

`rotl · 36` inverts `rotl · 28`, and `rotl · 15` inverts `rotl · 49`.
-/

def xoroStatePrev (s : XoroshiroState) : XoroshiroState :=
  let t := rotl s.hi 36
  let lo0 := rotl (s.lo ^^^ t ^^^ (t <<< 21)) 15
  ⟨lo0, t ^^^ lo0⟩

theorem xoroStatePrev_left_lo (s : XoroshiroState) :
    (xoroStatePrev (xoroState s)).lo = s.lo := by
  rcases s with ⟨lo, hi⟩
  unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_left_hi (s : XoroshiroState) :
    (xoroStatePrev (xoroState s)).hi = s.hi := by
  rcases s with ⟨lo, hi⟩
  unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_left (s : XoroshiroState) :
    xoroStatePrev (xoroState s) = s :=
  XoroshiroState.ext (xoroStatePrev_left_lo s) (xoroStatePrev_left_hi s)

theorem xoroStatePrev_right_lo (s : XoroshiroState) :
    (xoroState (xoroStatePrev s)).lo = s.lo := by
  rcases s with ⟨lo, hi⟩
  unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_right_hi (s : XoroshiroState) :
    (xoroState (xoroStatePrev s)).hi = s.hi := by
  rcases s with ⟨lo, hi⟩
  unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_right (s : XoroshiroState) :
    xoroState (xoroStatePrev s) = s :=
  XoroshiroState.ext (xoroStatePrev_right_lo s) (xoroStatePrev_right_hi s)

theorem state_xor_comm (lo hi : Word) :
    rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21)
      = hi ^^^ lo ^^^ (rotl lo 49 ^^^ ((hi ^^^ lo) <<< 21)) := by
  unfold rotl; bv_decide

theorem xoroState_preserves_second_output (s : XoroshiroState) :
    o2 s = o1 (xoroState s) := by
  simp [o2, o1, s1, s0, xoroState]

/-! ## `d17`

The top 17 bits of `lo + hi` are the bottom 17 bits of `rotl (lo + hi) 17`,
and adding `lo` does not let bits above 16 into that window. So

```
d17 s = out₁[0:17) - lo[0:17)
```

depends on `out₁` and `lo[0:17)` only. Bits `lo[17:47)` and the whole second
output are irrelevant. `maskLow 47` is a strictly stronger hypothesis, used
only because that is the fiber `LowDetermines 47` talks about.
-/

def d17 (s : XoroshiroState) : BitVec 17 := extractLsb' 47 17 (s.lo + s.hi)

theorem rotl17_low (x : Word) : extractLsb' 0 17 (rotl x 17) = extractLsb' 47 17 x :=
  extractLsb'_rotl x 17 17 (by decide) (by decide)

theorem d17_eq (s : XoroshiroState) :
    d17 s = extractLsb' 0 17 (next64Twice s).1 - extractLsb' 0 17 s.lo := by
  rcases s with ⟨lo, hi⟩
  rw [«next64Twice_iff_Xoroshiro128++»]
  unfold d17 «Xoroshiro128++» rotl
  bv_decide

theorem d17_eq_o1 (s : XoroshiroState) :
    d17 s = extractLsb' 0 17 (o1 s) - extractLsb' 0 17 s.lo := by
  rcases s with ⟨lo, hi⟩
  unfold d17 o1 s0 rotl; bv_decide

theorem d17_of_out1_low17 (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : extractLsb' 0 17 s₁.lo = extractLsb' 0 17 s₂.lo) :
    d17 s₁ = d17 s₂ := by
  rw [d17_eq, d17_eq, hout, hl]

theorem low47_imp_low17 (x y : Word) (h : extractLsb' 0 47 x = extractLsb' 0 47 y) :
    extractLsb' 0 17 x = extractLsb' 0 17 y := by
  revert h; bv_decide

theorem low_imp_lower {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (x y : Word)
    (h : x &&& maskLow m = y &&& maskLow m) : x &&& maskLow n = y &&& maskLow n := by
  rw [and_mask_mono hn hm x, and_mask_mono hn hm y, h]

theorem mask47_extract {x y : Word} (h : x &&& maskLow 47 = y &&& maskLow 47) :
    extractLsb' 0 47 x = extractLsb' 0 47 y := by
  revert h; unfold maskLow; bv_decide

/-- The milestone. Two-output agreement and `maskLow 47` are more than the
identity needs: the proof throws away `out₂` and bits `[17, 47)`. -/
theorem d17_unique (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hl : s₁.lo &&& maskLow 47 = s₂.lo &&& maskLow 47) :
    d17 s₁ = d17 s₂ := by
  apply d17_of_out1_low17 s₁ s₂ (congrArg Prod.fst hstep)
  apply low47_imp_low17
  exact mask47_extract hl

theorem d17_unique_out1 (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : s₁.lo &&& maskLow 47 = s₂.lo &&& maskLow 47) :
    d17 s₁ = d17 s₂ := by
  apply d17_of_out1_low17 s₁ s₂ hout
  apply low47_imp_low17
  exact mask47_extract hl

theorem d17_carry (s : XoroshiroState) :
    d17 s
      = extractLsb' 47 17 s.lo + extractLsb' 47 17 s.hi
        + (if carryInto s.lo s.hi 47 then (1 : BitVec 17) else 0) := by
  unfold d17
  exact sum_window_47_17 s.lo s.hi

theorem anchor_d17 :
    d17 ⟨0x0123456789abcdef, 0xfedcba9876543210⟩ = 0x1ffff := by
  unfold d17; native_decide

/-! ## LowDetermines

`LowDetermines n` says that on any collision fiber of the two-output map,
the low `n` bits of `lo` determine `lo`. It is monotone in `n`. It is false
for every `n ≤ 44` by one explicit collision whose first differing bit is 44.
That collision agrees on `d17` (the differing bits start at 44, and `d17`
only reads `lo[0:17)`), so `d17` ambiguity is not where the collision comes from.
-/

def LowDetermines (n : Nat) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo &&& maskLow n = s₂.lo &&& maskLow n →
    s₁.lo = s₂.lo

def HighDetermines (n : Nat) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo >>> (64 - n) = s₂.lo >>> (64 - n) →
    s₁.lo = s₂.lo

theorem LowDetermines.of_le {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (h : LowDetermines n) :
    LowDetermines m := by
  intro s₁ s₂ hstep hmask
  apply h s₁ s₂ hstep
  rw [and_mask_mono hn hm s₁.lo, and_mask_mono hn hm s₂.lo, hmask]

def col₁ : XoroshiroState where
  lo := 0x4b014d356a4385a8
  hi := 0x63ef6cf1616f1d28

def col₂ : XoroshiroState where
  lo := 0x8ae6dd356a4385a8
  hi := 0x2409bcfe996f1d28

theorem collision_low44 : col₁.lo &&& maskLow 44 = col₂.lo &&& maskLow 44 := by
  unfold maskLow col₁ col₂; native_decide

theorem collision_not_low47 : col₁.lo &&& maskLow 47 ≠ col₂.lo &&& maskLow 47 := by
  unfold maskLow col₁ col₂; native_decide

theorem collision_ne : col₁ ≠ col₂ := by
  unfold col₁ col₂; native_decide

theorem collision_lo_ne : col₁.lo ≠ col₂.lo := by
  unfold col₁ col₂; native_decide

theorem collision_step :
    next64Twice col₁ = next64Twice col₂ := by
  native_decide

theorem collision_diff_support :
    let d := col₁.lo ^^^ col₂.lo
    d.getLsbD 43 = false ∧ d.getLsbD 44 = true ∧ d.getLsbD 47 = true ∧ d.getLsbD 63 = true := by
  unfold col₁ col₂; native_decide

theorem collision_same_d17 : d17 col₁ = d17 col₂ := by
  apply d17_of_out1_low17 col₁ col₂
  · exact congrArg Prod.fst collision_step
  · unfold col₁ col₂; native_decide

theorem not_LowDetermines_44 : ¬ LowDetermines 44 := fun hd =>
  collision_lo_ne (hd col₁ col₂ collision_step collision_low44)

theorem not_LowDetermines_of_ge {n : Nat} (hn : n ≤ 44) : ¬ LowDetermines n := fun h =>
  not_LowDetermines_44 (LowDetermines.of_le hn (by decide) h)

theorem not_LowDetermines_0 : ¬ LowDetermines 0 := not_LowDetermines_of_ge (by decide)
theorem not_LowDetermines_17 : ¬ LowDetermines 17 := not_LowDetermines_of_ge (by decide)
theorem not_LowDetermines_32 : ¬ LowDetermines 32 := not_LowDetermines_of_ge (by decide)
theorem not_LowDetermines_43 : ¬ LowDetermines 43 := not_LowDetermines_of_ge (by decide)

/-- `d17_unique` is true and `LowDetermines 17` is false. The 17-bit slice
identity does not pin `lo` down. -/
theorem d17_unique_does_not_give_LowDetermines_17 : ¬ LowDetermines 17 :=
  not_LowDetermines_17

theorem not_injective :
    next64Twice ⟨0x63edd13c2d419831, 0x47e1300c168c6014⟩
      = next64Twice ⟨0x75aad0c1840da1f0, 0x314527a83ffdaaef⟩
    ∧ (⟨0x63edd13c2d419831, 0x47e1300c168c6014⟩ : XoroshiroState)
        ≠ ⟨0x75aad0c1840da1f0, 0x314527a83ffdaaef⟩ := by
  native_decide

def hiCol₁ : XoroshiroState where
  lo := 0xf98d0f5656c92735
  hi := 0xf888a401dc81e5dc

def hiCol₂ : XoroshiroState where
  lo := 0xf98d0f56562b0d22
  hi := 0x05922401dd20003e

theorem not_HighDetermines_40 : ¬ HighDetermines 40 := by
  intro hd
  have stepEq : next64Twice hiCol₁ = next64Twice hiCol₂ := by
    native_decide
  have highEq : hiCol₁.lo >>> 24 = hiCol₂.lo >>> 24 := by
    unfold hiCol₁ hiCol₂; native_decide
  have ne : hiCol₁.lo ≠ hiCol₂.lo := by
    unfold hiCol₁ hiCol₂; native_decide
  exact ne (hd hiCol₁ hiCol₂ stepEq highEq)

/-- Agreeing on `lo[0:48)` and on `out₁` does not preserve `out₂`.
The two `lo` values differ at bit 48, which is just outside `maskLow 47`.
This is a counterexample to "the fiber is constant below the cut", not to
`LowDetermines 47` (the outputs are not equal). -/
theorem no_upward_cone :
    let s : XoroshiroState := ⟨0x0123456789abcdef, 0xfedcba9876543210⟩
    let lo' : Word := 0x0122456789abcdef
    let o1v := (next64Twice s).1
    let o2v := (next64Twice s).2
    let s' : XoroshiroState := unscrambleState o1v lo'
    let o2' := (next64Twice s').2
    s.lo &&& maskLow 48 = lo' &&& maskLow 48 ∧ unscramble o1v s.lo = s.hi ∧ o2v &&& 1 ≠ o2' &&& 1 := by
  native_decide

/-! ## Deprecating the fiber lemmas

`LowDetermines_45` / `LowDetermines_47` used to be the API, and each was its
own `bv_decide`. Three reasons to stop calling them:

1. **One bitblast, not two.** `LowDetermines` is monotone (`LowDetermines.of_le`).
   The CaDiCaL query is the `n = 45` fiber. Width 47 is
   `lowDetermines_of_ge_45 (by decide) (by decide)`. A second LRAT proof at 47
   only widens a cone that monotonicity already closes. `46` is the same fact.

2. **`lo` is the wrong conclusion.** `unscramble_of_real` recovers `hi` from
   `out₁` and `lo`. Once the low 45 bits force `s₁.lo = s₂.lo`, the shared
   `out₁` forces `s₁.hi = s₂.hi`. Keep `stateEq_of_low45` (and
   `stateEq_of_low_ge` for `n ≥ 45`). The lo-only statement is the `.lo`
   projection of that.

3. **Seal the SAT query.** `lo_eq_of_low45` is the only fiber `bv_decide`.
   Rewrite `next64Twice` to `«Xoroshiro128++»` (definitional in the import) and
   bitblast that straight-line body. Do not `unfold next64Twice`: its
   `let (out, s') := next64` match does not reduce to `o1`/`o2`.
-/

theorem maskLow_45 : maskLow 45 = 0x1fffffffffff#64 := by
  unfold maskLow
  native_decide

/-- The only CaDiCaL query on the two-output fiber. `rcases` first. -/
def out (lo hi : Word) : Word :=
  (lo + hi).rotateLeft 17 + lo

def stepLo (lo hi : Word) : Word :=
  let t := hi ^^^ lo
  lo.rotateLeft 49 ^^^ t ^^^ (t <<< 21)

def stepHi (lo hi : Word) : Word :=
  (hi ^^^ lo).rotateLeft 28

theorem next64Twice_fst (s : XoroshiroState) :
    (next64Twice s).fst = out s.lo s.hi := by
  unfold next64Twice out
  rfl

theorem next64Twice_snd (s : XoroshiroState) :
    (next64Twice s).snd = out (stepLo s.lo s.hi) (stepHi s.lo s.hi) := by
  unfold next64Twice out stepLo stepHi
  rfl

/-- The only SAT query. One output each, no `unfold rotl`. -/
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


theorem LowDetermines_atLeast45 : LowDetermines 45 :=
  lo_eq_of_low45

/-- Preferred fiber lemma: low 45 bits of `lo` and the two outputs fix the state. -/
theorem stateEq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hl : s₁.lo &&& maskLow 45 = s₂.lo &&& maskLow 45) :
    s₁ = s₂ := by
  have hlo : s₁.lo = s₂.lo := lo_eq_of_low45 s₁ s₂ hstep hl
  have hhi : s₁.hi = s₂.hi := by
    rw [← unscramble_of_real s₁, ← unscramble_of_real s₂, hlo, congrArg Prod.fst hstep]
  exact XoroshiroState.ext hlo hhi

theorem stateEq_of_low_ge {n : Nat} (hn : 45 ≤ n) (h64 : n ≤ 64)
    (s₁ s₂ : XoroshiroState)
    (hstep : next64Twice s₁ = next64Twice s₂)
    (hl : s₁.lo &&& maskLow n = s₂.lo &&& maskLow n) :
    s₁ = s₂ := by
  apply stateEq_of_low45 s₁ s₂ hstep
  exact low_imp_lower hn h64 s₁.lo s₂.lo hl

theorem lowDetermines_of_ge_45 {n : Nat} (hn : 45 ≤ n) (h64 : n ≤ 64) :
    LowDetermines n :=
  LowDetermines.of_le hn h64 LowDetermines_atLeast45


/-! ### Sparse masks

`MaskDetermines m` is `LowDetermines` for an arbitrary `lo` mask.
`maskLow 45` works. The two masks below do not: `d17`'s low 17 bits together
with bit 44 still leave a collision, and deleting bit 32 from the 45-bit
prefix also leaves one (that witness differs at bit 32, so it does not touch
the `45` proof).
-/

def MaskDetermines (m : Word) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo &&& m = s₂.lo &&& m →
    s₁.lo = s₂.lo

theorem MaskDetermines_low45 : MaskDetermines (maskLow 45) :=
  LowDetermines_atLeast45

def sparse17₁ : XoroshiroState where
  lo := 11248635376372277944
  hi := 10383088529294729827

def sparse17₂ : XoroshiroState where
  lo := 6882143377098269368
  hi := 14749613842258918411

theorem not_MaskDetermines_low17_or_bit44 :
    ¬ MaskDetermines (0x10000001ffff#64) := by
  intro hd
  have stepEq : next64Twice sparse17₁ = next64Twice sparse17₂ := by
    native_decide
  have maskEq : sparse17₁.lo &&& 0x10000001ffff#64 = sparse17₂.lo &&& 0x10000001ffff#64 := by
    unfold sparse17₁ sparse17₂; native_decide
  have ne : sparse17₁.lo ≠ sparse17₂.lo := by
    unfold sparse17₁ sparse17₂; native_decide
  exact ne (hd sparse17₁ sparse17₂ stepEq maskEq)

def drop32₁ : XoroshiroState where
  lo := 14133181621467078168
  hi := 8953143450134353225

def drop32₂ : XoroshiroState where
  lo := 4521972246782139928
  hi := 117682078817981769

theorem not_MaskDetermines_low45_without_bit32 :
    ¬ MaskDetermines (0x1ffeffffffff#64) := by
  intro hd
  have stepEq : next64Twice drop32₁ = next64Twice drop32₂ := by
    native_decide
  have maskEq : drop32₁.lo &&& 0x1ffeffffffff#64 = drop32₂.lo &&& 0x1ffeffffffff#64 := by
    unfold drop32₁ drop32₂; native_decide
  have ne : drop32₁.lo ≠ drop32₂.lo := by
    unfold drop32₁ drop32₂; native_decide
  exact ne (hd drop32₁ drop32₂ stepEq maskEq)

/-- A pure bit-44 differential on `lo` is not a collision. The witnesses that
do flip bit 44 also flip other bits. -/
theorem no_delta_only_bit44 (lo hi₁ hi₂ : Word)
    (h1 : o1 ⟨lo, hi₁⟩ = o1 ⟨lo ^^^ 0x100000000000#64, hi₂⟩)
    (h2 : o2 ⟨lo, hi₁⟩ = o2 ⟨lo ^^^ 0x100000000000#64, hi₂⟩) : False := by
  unfold o1 s0 rotl at h1
  unfold o2 s1 lo2 hi2 tOf rotl at h2
  bv_decide (config := { timeout := 60, solverMode := .counterexample, trimProofs := false })

/-! ### Single-bit ablation

`bv_decide` (counterexample mode) on
`MaskDetermines (maskLow 45 ^^^ (1 <<< x))` for every `x ∈ {0,…,31,33,…,44}`.
All 44 goals are SAT. Each witness below collides, agrees on that mask, and
differs at bit `x`. Together with `not_MaskDetermines_low45_without_bit32`,
no bit of `maskLow 45` can be deleted on its own.
-/

def ablationWitness : List (Nat × Word × Word × Word × Word) := [
  (0, 8950732263141256917, 9815270573203259391, 1422824748503117524, 17343376258706178048),
  (1, 9915771009739834323, 8530931212483174302, 17077796239026209745, 1369132816257392545),
  (2, 590592029872495829, 17779721390959624190, 17424765962006699217, 945981974224306178),
  (3, 1946197171633756597, 16501404036174991304, 4425921347710458301, 14020675778885734335),
  (4, 5033361160478673139, 14108009906976063482, 5471441777356720355, 13672177747621838858),
  (5, 11724677229120824373, 6718917699806953439, 6882779864116208661, 11565355605184217088),
  (6, 386238949236271094, 18056582122281369535, 3749266786603100086, 14702676563791446016),
  (7, 8679200783667368898, 9765544462647074783, 4797731223571600194, 13664917297026605152),
  (8, 12328997116400248985, 6134593713193222272, 17432842131606219161, 994680961721040767),
  (9, 4062365707567050662, 178978379063869344, 14410617304473873830, 8349449499010384288),
  (10, 10085802274771797632, 8350758610267930111, 4686162243415016064, 13894555025684693504),
  (11, 1232940851323230954, 17170552484903516415, 16873027563506651882, 1818717561968132352),
  (12, 6528499418377653611, 12345775032885054051, 8701838082304810347, 9595959035396356706),
  (13, 113383356204303048, 780956986060578816, 15402611509917901512, 2785575491384377343),
  (14, 14430504510985637483, 5300867680171992918, 5659638683565346411, 11765816677286012757),
  (15, 8421385121073649519, 5804693717907636223, 6735455563693053807, 12102322156337364992),
  (16, 2418998996794394705, 3728102034283618304, 3844634569461844049, 11525827621734703103),
  (17, 5604216698595873434, 17796586715593105599, 2352441845773800090, 2601642303778906304),
  (18, 6802610331258875036, 7377221824505948879, 2385775365459176604, 11793949750593825489),
  (19, 2017435609709411276, 9691219656529615825, 16472196010592697292, 13683093048285928397),
  (20, 2930497079534938966, 15127654415761145855, 17510408291936627542, 547631967464587271),
  (21, 8479784448247203199, 1742917743528640508, 894702328962614655, 9327916994908913676),
  (22, 7088104528842843400, 4786751195803295756, 11982356239519835400, 18339206218658619372),
  (23, 15277766810954300213, 264806062342832660, 13545816094889933621, 1996769992142520788),
  (24, 3489570229188308257, 9829560566770827202, 18370800404143025441, 13395101668237901890),
  (25, 12259619694146936338, 16728523272177582010, 9217543698940878354, 1323878402872049850),
  (26, 14089125585127457573, 9218989593623883239, 9471141564163277605, 13837008847010098151),
  (27, 17408047906742231642, 9014516486672220185, 9728495748535444058, 16693986497723890713),
  (28, 9647105164879854496, 16341204967371048737, 8081717266544065440, 17906604808668708641),
  (29, 2532131029414655454, 9158842845707107193, 10847499975236072926, 843551196143684473),
  (30, 8164575481160516709, 8218674307883069497, 6821975025549034597, 9561144269234769977),
  (31, 4259404388867078178, 11110183962658472858, 17183644606033131554, 16632729952562693018),
  (33, 891772630993515550, 437844396293990012, 6541995751777023006, 13234322241438656124),
  (34, 16170479077773743414, 16828094090347369164, 13246200377534518582, 1305510289864610508),
  (35, 13690931951584255271, 7164680718428172283, 15217194862785436967, 5638546900253437947),
  (36, 8182066677753016696, 9372995020124086825, 8490000370993951096, 9065058977535517225),
  (37, 14351478796582469775, 9660057529839862691, 13450477258692706447, 10561065941825831843),
  (38, 6844876883323053727, 8935034695394890727, 15346757911246333599, 433229540755346407),
  (39, 9655712893247298275, 8230570886288543434, 8935804906181892835, 8950484365816008394),
  (40, 14771358404552247518, 8669949366855486227, 13042575381479114974, 10398745579496360723),
  (41, 8643534939308516157, 1974295143414179055, 577801311943746365, 10040090307442975983),
  (42, 6921347895498767219, 3762280164149706755, 13831668524908149619, 15298650886887456771),
  (43, 2302136826584828845, 3715101355401924291, 13836779062048000941, 10627255928800267971),
  (44, 6924065234078939308, 14771697183996347724, 2305535855280273580, 943517725668246860),
]

def ablationEntryOk : Nat × Word × Word × Word × Word → Bool
  | (x, lo₁, hi₁, lo₂, hi₂) =>
    let m := maskLow 45 ^^^ (1#64 <<< x)
    let s₁ : XoroshiroState := ⟨lo₁, hi₁⟩
    let s₂ : XoroshiroState := ⟨lo₂, hi₂⟩
    (next64Twice s₁ == next64Twice s₂)
      && (s₁.lo &&& m == s₂.lo &&& m)
      && !(s₁.lo == s₂.lo)

theorem ablationWitness_all_ok : ablationWitness.all ablationEntryOk = true := by
  native_decide

theorem not_MaskDetermines_of_ablationEntry {x : Nat} {lo₁ hi₁ lo₂ hi₂ : Word}
    (h : ablationEntryOk (x, lo₁, hi₁, lo₂, hi₂) = true) :
    ¬ MaskDetermines (maskLow 45 ^^^ (1#64 <<< x)) := by
  intro hd
  unfold ablationEntryOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h.2 (hd ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ h.1.1 h.1.2)

/-! ## Pseudogravity slice decomposition

`lo = a49 ++ b15` in the Lean append convention (left argument is the high part):
`a49` is bits `[15, 64)` and `b15` is bits `[0, 15)`, matching `rotl lo 49 = b15 ++ a49`.
Every `++` below is checked against `rotl` / `reconstruct` by `bv_decide`,
and the whole diagram is rechecked as one equality with the step on
`XoroshiroState.mk (a49 ++ b15) c64`.
-/

def pseudogravity_Decomposition (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) : Word × Word :=
  let lo : Word := a49 ++ b15
  let hi : Word := c64
  let sum1 : Word := lo + hi
  let e47 : BitVec 47 := sum1.extractLsb' 0 47
  let d17s : BitVec 17 := sum1.extractLsb' 47 17
  let out1 : Word := (e47 ++ d17s) + lo
  let g17 : BitVec 17 := out1.extractLsb' 0 17
  let f47 : BitVec 47 := out1.extractLsb' 17 47
  let h' : Word := hi ^^^ lo
  let k21 : BitVec 21 := h'.extractLsb' 0 21
  let j15 : BitVec 15 := h'.extractLsb' 21 15
  let i7 : BitVec 7 := h'.extractLsb' 36 7
  let h21 : BitVec 21 := h'.extractLsb' 43 21
  let l43 : BitVec 43 := (h' ^^^ (i7 ++ j15 ++ k21 ++ (0 : BitVec 21))).extractLsb' 21 43
  let newLo : Word := (b15 ++ a49) ^^^ (l43 ++ k21)
  let o21 : BitVec 21 := newLo.extractLsb' 0 21
  let n28 : BitVec 28 := newLo.extractLsb' 21 28
  let m15 : BitVec 15 := newLo.extractLsb' 49 15
  let sum2 : Word := (m15 ++ n28 ++ o21) + (j15 ++ k21 ++ h21 ++ i7)
  let r28 : BitVec 28 := sum2.extractLsb' 0 28
  let q19 : BitVec 19 := sum2.extractLsb' 28 19
  let p17 : BitVec 17 := sum2.extractLsb' 47 17
  let out2 : Word := (q19 ++ r28 ++ p17) + (m15 ++ n28 ++ o21)
  (f47 ++ g17, out2.extractLsb' 17 47 ++ out2.extractLsb' 0 17)

theorem slice_rotl17_2 (x : Word) :
    x.extractLsb' 0 47 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

theorem slice_rotl17_3 (x : Word) :
    x.extractLsb' 28 19 ++ x.extractLsb' 0 28 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

theorem slice_reconstruct_2 (x : Word) :
    x.extractLsb' 17 47 ++ x.extractLsb' 0 17 = x := by
  bv_decide

theorem slice_reconstruct_3 (x : Word) :
    x.extractLsb' 49 15 ++ x.extractLsb' 21 28 ++ x.extractLsb' 0 21 = x := by
  bv_decide

theorem slice_rotl49 (a49 : BitVec 49) (b15 : BitVec 15) :
    b15 ++ a49 = rotl (a49 ++ b15) 49 := by
  unfold rotl; bv_decide

theorem slice_lshift21_xor (h' : Word) :
    (h' ^^^ (h'.extractLsb' 36 7 ++ h'.extractLsb' 21 15 ++ h'.extractLsb' 0 21 ++ (0 : BitVec 21))).extractLsb' 21 43
      ++ h'.extractLsb' 0 21
      = h' ^^^ (h' <<< 21) := by
  bv_decide

theorem slice_rotl28 (h' : Word) :
    h'.extractLsb' 21 15 ++ h'.extractLsb' 0 21 ++ h'.extractLsb' 43 21 ++ h'.extractLsb' 36 7
      = rotl h' 28 := by
  unfold rotl; bv_decide

theorem «pseudogravity_eq_Xoroshiro128++» (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) :
    pseudogravity_Decomposition a49 b15 c64 = next64Twice ⟨a49 ++ b15, c64⟩ := by
  rw [next64Twice_parts]
  unfold pseudogravity_Decomposition o1 o2 s0 s1 lo2 hi2 tOf rotl
  apply Prod.ext
  · bv_decide
  · bv_decide

theorem pseudogravity_out1_is_rotl (a49 : BitVec 49) (b15 : BitVec 15) (c64 : Word) :
    let lo := a49 ++ b15
    let sum1 := lo + c64
    (sum1.extractLsb' 0 47 ++ sum1.extractLsb' 47 17) = rotl sum1 17 :=
  slice_rotl17_2 _

/-! ## SplitMix64 seeding

`mix64` is the Stafford mixer. The odd constants are inverses mod `2^64`,
and `x ^^^ (x >>> k)` inverts by repeating the shift-xor at `k, 2k, 4k, …`.
-/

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
  rw [BitVec.mul_assoc, kMix1_mul_inv]
  simp

theorem mul_kMix2_inv (z : Word) : (z * kMix2) * kMix2Inv = z := by
  rw [BitVec.mul_assoc, kMix2_mul_inv]
  simp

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
  rw [BitVec.mul_assoc, kMix1Inv_mul]
  simp

theorem mul_inv_kMix2 (z : Word) : (z * kMix2Inv) * kMix2 = z := by
  rw [BitVec.mul_assoc, kMix2Inv_mul]
  simp

theorem mix64_unmix64 (y : Word) : mix64 (unmix64 y) = y := by
  simp only [mix64, unmix64, invXorShr30_inv, mul_inv_kMix1, invXorShr27_inv,
    mul_inv_kMix2, invXorShr31_inv]

theorem xSetSeed_lo (seed : Word) : unmix64 (xSetSeed seed).lo ^^^ kSilver = seed := by
  simp only [xSetSeed, unmix64_mix64]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem xSetSeed_hi (seed : Word) :
    mix64 ((seed ^^^ kSilver) + kGolden) = (xSetSeed seed).hi := rfl

def xSetSeedPrev (s : XoroshiroState) : Option Word :=
  let z := unmix64 s.lo
  if mix64 (z + kGolden) = s.hi then some (z ^^^ kSilver) else none

theorem xSetSeedPrev_left (seed : Word) :
    xSetSeedPrev (xSetSeed seed) = some seed := by
  unfold xSetSeedPrev xSetSeed
  have hunmix := unmix64_mix64 (seed ^^^ kSilver)
  simp only [hunmix]
  split
  · next _h =>
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · next h =>
      contradiction

theorem xSetSeedPrev_eq_seed (seed : Word) :
    xSetSeedPrev (xSetSeed seed) = some seed :=
  xSetSeedPrev_left seed

/-! ## Java `nextLong` packing and the decoration hash

`nextLong` is two successive high-32 extractions, sign-extended and packed
`(hi32 <<< 32) + lo32`. Sign extension means the high half of the sum is
`hi32` minus the top bit of `lo32`.

`decorationSeed` runs `nextLong` twice on a SplitMix-seeded state. It is not
the raw `next64Twice` pair; that weaker hash is `decorationSeedRaw`.
Both have computable-free retractions because the codomain is the image of a
function on a nonempty type (`Classical.epsilon`), which is exactly as much
as `Function.invFun` gives and is not an inverse.
-/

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

/-- Imported `nextLongJ` packs the high 32 of two `next64` outputs and advances twice. -/
theorem nextLongJ_pack (s : XoroshiroState) :
    (nextLongJ s).1
      = packJ ((next64 s).1.extractLsb' 32 32)
          ((next64 (next64 s).2).1.extractLsb' 32 32) := by
  unfold nextLongJ packJ
  rfl

theorem nextLongJ_lo (s : XoroshiroState) :
    unpackLo (nextLongJ s).1 = extractLsb' 32 32 (next64 (next64 s).2).1 := by
  rw [nextLongJ_pack, unpackLo, packJ_lo]

theorem nextLongJ_state (s : XoroshiroState) :
    (nextLongJ s).2 = (next64 (next64 s).2).2 := by
  unfold nextLongJ
  rfl

theorem nextLongJ_state_twice (s : XoroshiroState) :
    (nextLongJ s).2 = xoroState (xoroState s) := by
  rw [nextLongJ_state, ← xoroState_eq_next64, ← xoroState_eq_next64]

def decorationSeedRaw (worldSeed chunkX chunkZ : Word) : Word :=
  let s := xSetSeed worldSeed
  let (r1, r2) := next64Twice s
  ((16 * chunkX) * (r1 ||| 1) + (16 * chunkZ) * (r2 ||| 1)) ^^^ worldSeed

theorem decorationSeedRaw_fixed_point (w chunkX chunkZ : Word) :
    let (r1, r2) := next64Twice (xSetSeed w)
    decorationSeedRaw w chunkX chunkZ
      = ((16 * chunkX) * (r1 ||| 1) + (16 * chunkZ) * (r2 ||| 1)) ^^^ w := rfl

theorem decoration_zero (w : Word) : ((0 : Word) * w) ^^^ w = w := by
  simp [BitVec.zero_mul, BitVec.zero_xor]

theorem decoration_chunk_zero (w : Word) : decorationSeedRaw w 0 0 = w := by
  unfold decorationSeedRaw
  simp [BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]

noncomputable def retraction {α β} [Nonempty α] (f : α → β) (y : β) : α :=
  Classical.epsilon fun x => f x = y

theorem retraction_spec {α β} [Nonempty α] (f : α → β) (x : α) :
    f (retraction f (f x)) = f x := by
  unfold retraction
  exact Classical.epsilon_spec (p := fun z => f z = f x) ⟨x, rfl⟩

noncomputable def decorationRev (d chunkX chunkZ : Word) : Word :=
  retraction (fun w => decorationSeed w chunkX chunkZ) d

theorem decorationRev_spec (w chunkX chunkZ : Word) :
    decorationSeed (decorationRev (decorationSeed w chunkX chunkZ) chunkX chunkZ) chunkX chunkZ
      = decorationSeed w chunkX chunkZ :=
  retraction_spec (fun w => decorationSeed w chunkX chunkZ) w

noncomputable def decorationRevRaw (d chunkX chunkZ : Word) : Word :=
  retraction (fun w => decorationSeedRaw w chunkX chunkZ) d

theorem decorationRevRaw_spec (w chunkX chunkZ : Word) :
    decorationSeedRaw (decorationRevRaw (decorationSeedRaw w chunkX chunkZ) chunkX chunkZ) chunkX chunkZ
      = decorationSeedRaw w chunkX chunkZ :=
  retraction_spec (fun w => decorationSeedRaw w chunkX chunkZ) w

def xoroshiroStep (s : XoroshiroState) : Word × Word := next64Twice s

noncomputable def xoroshiroSection (y : Word × Word) : XoroshiroState :=
  retraction xoroshiroStep y

theorem xoroshiro_section :
    ∀ s : XoroshiroState,
      xoroshiroStep (xoroshiroSection (xoroshiroStep s)) = xoroshiroStep s :=
  fun s => retraction_spec xoroshiroStep s

theorem xoroshiro_section_is_not_an_inverse :
    ∃ s s' : XoroshiroState,
      next64Twice s = next64Twice s' ∧ s ≠ s' := by
  refine ⟨⟨0x63edd13c2d419831, 0x47e1300c168c6014⟩,
          ⟨0x75aad0c1840da1f0, 0x314527a83ffdaaef⟩, ?_, ?_⟩
  · exact not_injective.1
  · exact not_injective.2

def matchesSecond (out1 out2 lo : Word) : Bool :=
  (next64Twice (unscrambleState out1 lo)).2 == out2

theorem out2_of_match (out1 out2 lo : Word) (hm : matchesSecond out1 out2 lo = true) :
    (next64Twice (unscrambleState out1 lo)).2 = out2 := by
  simpa [matchesSecond, beq_iff_eq] using hm

theorem pair_of_match (out1 out2 lo : Word) (hm : matchesSecond out1 out2 lo = true) :
    next64Twice (unscrambleState out1 lo) = (out1, out2) := by
  refine Prod.ext ?_ (out2_of_match out1 out2 lo hm)
  rw [«next64Twice_iff_Xoroshiro128++»]
  simp [unscrambleState, «Xoroshiro128++», unscramble, out1_of_unscramble]

/-! ## Exact preimage: `high19`

`LowDetermines 45` is proved (`lo_eq_of_low45`, do not cite the deprecated
alias), so the low 45 bits of `lo` already separate fibers. `high19` enumerates
the remaining 19 bits (`2^19` candidates). On a real output pair the least
match is the original state, not merely a section:
`revState19 out₁ out₂ lo[0:45) = s`.
-/

theorem extract45_mask {x y : Word} (h : extractLsb' 0 45 x = extractLsb' 0 45 y) :
    x &&& maskLow 45 = y &&& maskLow 45 := by
  rw [maskLow_45]; revert h; bv_decide

def cand19 (i : Nat) : BitVec 19 := BitVec.ofNat 19 i

theorem cand19_of_toNat (h : BitVec 19) : cand19 h.toNat = h := by
  simp [cand19, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def loOf45 (low : BitVec 45) (h : BitVec 19) : Word :=
  low.zeroExtend 64 ||| (h.zeroExtend 64 <<< 45)

theorem loOf45_low (low : BitVec 45) (h : BitVec 19) : extractLsb' 0 45 (loOf45 low h) = low := by
  unfold loOf45; bv_decide

theorem loOf45_high (low : BitVec 45) (h : BitVec 19) : extractLsb' 45 19 (loOf45 low h) = h := by
  unfold loOf45; bv_decide

theorem lo45_parts (lo : Word) :
    loOf45 (extractLsb' 0 45 lo) (extractLsb' 45 19 lo) = lo := by
  unfold loOf45; bv_decide

def matchAt19 (out1 out2 : Word) (low : BitVec 45) (i : Nat) : Bool :=
  matchesSecond out1 out2 (loOf45 low (cand19 i))

def firstMatch19 (out1 out2 : Word) (low : BitVec 45) : Nat → Nat → BitVec 19
  | 0, _ => 0
  | fuel + 1, i =>
    if matchAt19 out1 out2 low i then cand19 i else firstMatch19 out1 out2 low fuel (i + 1)

theorem firstMatch19_hit (out1 out2 : Word) (low : BitVec 45) (fuel i : Nat)
    (hm : matchAt19 out1 out2 low i = true) :
    firstMatch19 out1 out2 low (fuel + 1) i = cand19 i := by
  simp [firstMatch19, hm]

theorem firstMatch19_skip (out1 out2 : Word) (low : BitVec 45) (fuel i : Nat)
    (hm : matchAt19 out1 out2 low i = false) :
    firstMatch19 out1 out2 low (fuel + 1) i = firstMatch19 out1 out2 low fuel (i + 1) := by
  simp [firstMatch19, hm]

theorem firstMatch19_sound (out1 out2 : Word) (low : BitVec 45) (fuel start k : Nat)
    (hk : start ≤ k) (hkf : k < start + fuel) (hpos : matchAt19 out1 out2 low k = true) :
    matchesSecond out1 out2 (loOf45 low (firstMatch19 out1 out2 low fuel start)) = true := by
  induction fuel generalizing start with
  | zero =>
      exact absurd hk (Nat.not_le_of_lt hkf)
  | succ fuel ih =>
      cases hstart : matchAt19 out1 out2 low start with
      | true =>
          rw [firstMatch19_hit out1 out2 low fuel start hstart]
          simpa [matchAt19] using hstart
      | false =>
          rw [firstMatch19_skip out1 out2 low fuel start hstart]
          have hlt : start < k := by
            cases Nat.lt_or_eq_of_le hk with
            | inl hlt => exact hlt
            | inr heq =>
                have : matchAt19 out1 out2 low start = true := by simpa [heq] using hpos
                rw [this] at hstart
                nomatch hstart
          apply ih (start + 1) (Nat.succ_le_of_lt hlt)
          have hshift : (start + 1) + fuel = start + (fuel + 1) := by
            simp [Nat.add_comm, Nat.add_left_comm]
          exact hshift.symm ▸ hkf

def high19 (out1 out2 : Word) (low : BitVec 45) : BitVec 19 :=
  firstMatch19 out1 out2 low (2 ^ 19) 0

def revState19 (out1 out2 : Word) (low : BitVec 45) : XoroshiroState :=
  let lo := loOf45 low (high19 out1 out2 low)
  unscrambleState out1 lo

/-- The real low word is a hit, so the search in `high19` returns some hit. -/
theorem matchesSecond_real (s : XoroshiroState) :
    matchesSecond (next64Twice s).1 (next64Twice s).2 s.lo = true := by
  unfold matchesSecond unscrambleState
  rw [unscramble_of_real]
  cases s
  simp

theorem high19_at (s : XoroshiroState) :
    matchAt19 (next64Twice s).1 (next64Twice s).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 19 s.lo).toNat = true := by
  simp only [matchAt19, cand19_of_toNat, lo45_parts, matchesSecond_real]

theorem high19_matches (s : XoroshiroState) :
    matchesSecond (next64Twice s).1 (next64Twice s).2
      (loOf45 (extractLsb' 0 45 s.lo)
        (high19 (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo))) = true := by
  unfold high19
  exact firstMatch19_sound (next64Twice s).1 (next64Twice s).2
    (extractLsb' 0 45 s.lo) (2 ^ 19) 0 (extractLsb' 45 19 s.lo).toNat
    (Nat.zero_le _) (extractLsb' 45 19 s.lo).isLt (high19_at s)


theorem high19_eq_high (s : XoroshiroState) :
    high19 (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo)
      = extractLsb' 45 19 s.lo := by
  let out1 := (next64Twice s).1
  let out2 := (next64Twice s).2
  let low := extractLsb' 0 45 s.lo
  let h19 := high19 out1 out2 low
  have hs := pair_of_match out1 out2 (loOf45 low h19)
    (by simpa [out1, out2, low, h19] using high19_matches s)
  have heq := lo_eq_of_low45 s (unscrambleState out1 (loOf45 low h19))
    (by simpa [out1, out2] using hs.symm)
    (extract45_mask (by simpa [unscrambleState] using (loOf45_low low h19).symm))
  simpa [unscrambleState, loOf45_high] using congrArg (extractLsb' 45 19) heq.symm

theorem revState19_exact (s : XoroshiroState) :
    revState19 (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo) = s := by
  unfold revState19
  rw [high19_eq_high, lo45_parts]
  exact unscrambleState_of_real s
