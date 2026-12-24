-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

/--
Whitebox `V₀`-differential 2-of-4 unranker for chunk `(1, 0)`: if no observation has three
consistent members in one `V₀` coset, the high 59 bits of the world seed can be recovered from
`decorationSeed world 1 0` and a guess from a list of at most `2^58` candidates by a circuit of
at most 42000 affine-LUT gates.
-/
def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i


def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}


def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)


def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum


def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo


def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31


def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver


def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)


def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t


def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)


abbrev nIn : ℕ := 64 + digitWidth [2 ^ 57, 2]


def obsOf (x : Fin nIn → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i)


def cosetOf (x : Fin nIn → Bool) : BitVec 57 :=
  BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i)))


def selOf (x : Fin nIn → Bool) : Bool :=
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))


def gf2ToLUTProgram {n : ℕ} : {g : ℕ} → Program gf2Sig n g → Program affineLUTSig n g
  | _, .empty => .empty
  | _, .gate p ⟨op, wires⟩ => .gate (gf2ToLUTProgram p) ⟨AffineLUTOp.gate op, wires⟩
-- [END_IMMUTABLE_CONTEXT]
-- [START_DEFINITIONS]
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := sorry

theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := sorry

theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) := sorry

theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w) := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900 :=
by
  /- h1.a. With `x0[28..29] = 0`, XOR-ing `v0World δ` just writes `δ` into bits `28..29` and
  XORs it into bits `58..59`, so the word splits into four fields. -/
  have v0World_fields : ∀ (x0 : u64) (δ : BitVec 2), x0.extractLsb' 28 2 = 0 →
      x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
        (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
    intro x0 δ hpin0
    have h28 : x0[28] = false := by
      have := congrArg (fun v : BitVec 2 => v.getLsbD 0) hpin0
      simpa using this
    have h29 : x0[29] = false := by
      have := congrArg (fun v : BitVec 2 => v.getLsbD 1) hpin0
      simpa using this
    have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
      decide_true, Bool.true_and]
    by_cases hA : i < 28
    · simp [hA, show i < 58 by omega, show i < 30 by omega]
    · by_cases hB : i < 30
      · have : i = 28 ∨ i = 29 := by omega
        rcases this with rfl | rfl
        · simp [h28]
        · simp [h29]
      · by_cases hC : i < 58
        · simp [hA, hB, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
            show 30 + (i - 30) = i by omega, show i - 30 < 28 by omega]
        · simp [hA, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
            show i - 58 < 64 by omega, show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]
  /- h1.b, the carry identity. Write `kGolden = 39·2^58 + gMid·2^30 + 3·2^28 + gL`. The shared
  sum `S` adds `kGolden mod 2^58` to the word with the fixed field `1` at bits `28..29`; since
  `1 + 3 = 4`, `S = (m + gMid + 1)·2^30 + (l + gL)`. Field `δ ≥ 1` gives the same carry into
  bit 30 (`δ + 3 ≥ 4`), the leftover `δ - 1 + c₀ ≤ 3` never wraps, and the carry out of bit 57
  is `S[58]`, fed into the top six bits. -/
  have kGolden_carry : ∀ (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (S : BitVec 59),
      δ ≠ 0 → S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59 →
      (H6 ++ (M ++ (δ ++ L))) + kGolden =
        ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
          (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
    intro H6 M L δ S hδ hS
    have happ : ∀ {a b : ℕ} (x : BitVec a) (y : BitVec b),
        (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
      intro a b x y
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
    have hG : kGolden.toNat = 11400714819323198485 := rfl
    have hG58 : (kGolden.setWidth 58).toNat = 148760293 * 2 ^ 30 + 3 * 2 ^ 28 + 256539669 := by
      rw [BitVec.toNat_setWidth]
      rfl
    have hG6 : (kGolden.extractLsb' 58 6).toNat = 39 := rfl
    have h1 : (1#2).toNat = 1 := rfl
    have h1' : (1 : BitVec 2).toNat = 1 := rfl
    have hm := M.isLt
    have hl := L.isLt
    have hh := H6.isLt
    have hd := δ.isLt
    have hd0 : δ.toNat ≠ 0 := fun h => hδ (BitVec.eq_of_toNat_eq h)
    -- the carry `c0` out of bits `0..27`, and the carry `s58` out of bits `30..57`
    obtain ⟨c0, t, hc0, ht, hlt⟩ : ∃ c0 t, c0 ≤ 1 ∧ t < 2 ^ 28 ∧
        L.toNat + 256539669 = c0 * 2 ^ 28 + t :=
      ⟨(L.toNat + 256539669) / 2 ^ 28, (L.toNat + 256539669) % 2 ^ 28, by omega, by omega,
        by omega⟩
    obtain ⟨s58, u, hs58, hu, hmu⟩ : ∃ s58 u, s58 ≤ 1 ∧ u < 2 ^ 28 ∧
        M.toNat + 148760293 + 1 = s58 * 2 ^ 28 + u :=
      ⟨(M.toNat + 148760293 + 1) / 2 ^ 28, (M.toNat + 148760293 + 1) % 2 ^ 28, by omega,
        by omega, by omega⟩
    have hSn : S.toNat = s58 * 2 ^ 58 + u * 2 ^ 30 + c0 * 2 ^ 28 + t := by
      rw [hS, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hG58, happ, happ,
        h1]
      omega
    -- the four fields of `S`
    have hF0 : S.toNat % 2 ^ 28 = t := by rw [hSn]; omega
    have hF28 : S.toNat / 2 ^ 28 % 2 ^ 2 = c0 := by rw [hSn]; omega
    have hF30 : S.toNat / 2 ^ 30 % 2 ^ 28 = u := by rw [hSn]; omega
    have hF58 : S.toNat / 2 ^ 58 % 2 = s58 := by rw [hSn]; omega
    have h58 : (S.getLsbD 58).toNat = s58 := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hF58]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs58 with h | h <;> subst h <;> rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hG, happ, happ, happ, happ, happ, happ, BitVec.toNat_add,
      BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h58, hG6, BitVec.toNat_add,
      BitVec.toNat_sub, h1', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, hF0, hF28, hF30]
    omega
  /- h1 [CRUX]: for a pinned word and `δ ≠ 0`, the second SplitMix input is assembled from the
  shared sum `S`, a 2-bit field `S[28..29] + (δ - 1)`, and a 6-bit top field with carry-in
  `S[58]`. -/
  have hi_add_kGolden_split : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59),
      x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      (x0 ^^^ v0World δ) + kGolden =
        (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
            (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
          (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
    intro x0 δ S hpin0 hδ hS
    rw [v0World_fields x0 δ hpin0]
    exact kGolden_carry _ _ _ δ S hδ hS
  /- h2. In `X ^^^ (X >>> 30)` for the assembled word `X`, the per-member fields (`X28` at
  bits `28..29`, `XHi` at `58..63`) only reach bits `[28,34) ∪ [58,64)`. So the xorshift is a
  shared part `P` plus a per-member part `z'·2^28` with disjoint supports, and `+` is `|||`. -/
  have hi_xorshift30_split : ∀ (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6),
      (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
          ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
        (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
          ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<<
            28) := by
    intro S X28 XHi
    have hH : ∀ j, 6 ≤ j → XHi.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge XHi j hj
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_append,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases hA : i < 28
      · simp [hA, show i < 30 by omega, show i < 34 by omega, show ¬ 30 + i < 30 by omega,
          show 30 + i < 58 by omega, show 30 + i - 30 = i by omega, show i < 58 by omega]
      · by_cases hB : i < 30
        · have : i = 28 ∨ i = 29 := by omega
          rcases this with rfl | rfl <;> simp
        · by_cases hC : i < 34
          · have : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simp
          · by_cases hD : i < 58
            · simp [hA, hB, hC, hD, show ¬ i - 28 < 6 by omega,
                show i - 28 < 30 by omega, show i - 34 < 24 by omega,
                show 34 + (i - 34) = i by omega, show i - 28 < 64 by omega,
                show i - 30 < 28 by omega, show 30 + (i - 30) = i by omega,
                show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
            · simp [hA, hD, show ¬ i - 28 < 30 by omega, show i - 28 - 30 = i - 58 by omega,
                show i - 28 < 64 by omega, show i - 58 < 6 by omega,
                show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
        Bool.true_and]
      by_cases hA : i < 28
      · simp [hA]
      · by_cases hC : i < 34
        · simp [hA, hC, show i < 58 by omega]
        · by_cases hD : i < 58
          · simp [hA, hC, hD, show ¬ i - 28 < 6 by omega, show i - 28 < 30 by omega,
              show i - 28 < 64 by omega]
          · simp [hA, hD]
  /- s9. Adding `Y·2^s` leaves the low `s` bits of `M` alone and adds `Y` into the high part:
  in `Nat`, `(M + Y·2^s) mod 2^s = M mod 2^s` and `(M + Y·2^s) / 2^s = M / 2^s + Y`. -/
  have getLsbD_add_setWidth_shiftLeft : ∀ {w m s : ℕ} (M : BitVec w) (Y : BitVec m),
      s + m = w → ∀ i : ℕ, (M + (Y.setWidth w <<< s)).getLsbD i =
        if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s) := by
    intro w m s M Y hsm i
    subst hsm
    have hY := Y.isLt
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hYs : Y.toNat * 2 ^ s < 2 ^ (s + m) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
      exact Nat.mul_lt_mul_of_pos_right hY hpos
    have hL : (M + (Y.setWidth (s + m) <<< s)).toNat =
        (M.toNat + Y.toNat * 2 ^ s) % 2 ^ (s + m) := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hY hle), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hYs]
    by_cases h : i < s
    · simp only [h, ↓reduceIte]
      rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
      have key : ∀ x : ℕ, x.testBit i = (x % 2 ^ s).testBit i := by
        intro x
        rw [Nat.testBit_mod_two_pow]
        simp [h]
      rw [key, key M.toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
        Nat.add_mul_mod_self_right]
    · simp only [h, ↓reduceIte]
      rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
      have key : ∀ x : ℕ, x.testBit i = (x / 2 ^ s).testBit (i - s) := by
        intro x
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
      rw [key, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hpos,
        BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_add_mod]
  /- s10. A word living in the top `m` bits only meets the low `m` bits of the multiplier:
  `(h·2^s·K) mod 2^(s+m) = ((h·K) mod 2^m)·2^s`. -/
  have setWidth_shiftLeft_mul : ∀ {w m s : ℕ} (h : BitVec m) (K : BitVec w), s + m = w →
      (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s := by
    intro w m s h K hsm
    subst hsm
    apply BitVec.eq_of_toNat_eq
    have hh := h.isLt
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmod : ∀ x : ℕ, x % 2 ^ m * 2 ^ s < 2 ^ (s + m) := by
      intro x
      rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos m)) hpos
    simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hh hle), Nat.mod_mul_mod,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) hle),
      Nat.mul_mod_mod, Nat.mod_eq_of_lt (hmod _),
      show h.toNat * 2 ^ s * K.toNat = h.toNat * K.toNat * 2 ^ s by ring,
      Nat.pow_add, Nat.mul_comm (2 ^ s) (2 ^ m), Nat.mul_mod_mul_right]
  /- e6. First-product algebra for one input word: the carry identity (h1) rewrites the sum
  into shared fields of `S`, the xorshift split (h2) separates a shared part `P` from a
  per-member part `z'·2^28`, and s10/s9 push the multiplication by `kMix1` through. -/
  have e6core : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64) (X28 : BitVec 2)
      (XHi : BitVec 6), x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      BM = (0#6 ++ (S.extractLsb' 34 24 ++
          (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1 →
      X28 = S.extractLsb' 28 2 + (δ - 1) →
      XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6 →
      (((x0 ^^^ v0World δ) + kGolden) ^^^ (((x0 ^^^ v0World δ) + kGolden) >>> 30)) * kMix1 =
        (BM.extractLsb' 28 36 +
            (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
          BM.extractLsb' 0 28 := by
    intro x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi
    rw [hi_add_kGolden_split x0 δ S hpin0 hδ hS, ← hX28, ← hXHi, hi_xorshift30_split S X28 XHi,
      BitVec.add_mul, ← hBM, setWidth_shiftLeft_mul _ _ (show 28 + 36 = 64 from rfl)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_add_setWidth_shiftLeft BM _ (show 28 + 36 = 64 from rfl) i, BitVec.getLsbD_append]
    by_cases h : i < 28
    · simp [h]
    · simp [h]
  -- `mix64` unfolds definitionally into its first product followed by the last two rounds.
  have e6 : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64) (X28 : BitVec 2)
      (XHi : BitVec 6), x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      BM = (0#6 ++ (S.extractLsb' 34 24 ++
          (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1 →
      X28 = S.extractLsb' 28 2 + (δ - 1) →
      XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6 →
      mix64 ((x0 ^^^ v0World δ) + kGolden) =
        (fun b : u64 => (b ^^^ (b >>> 27)) * kMix2 ^^^ ((b ^^^ (b >>> 27)) * kMix2) >>> 31)
          ((BM.extractLsb' 28 36 +
              (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
            BM.extractLsb' 0 28) := by
    intro x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi
    rw [← e6core x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi]
    rfl
  -- Membership combinators: bits of appends, slices, shifts, width changes and constants of
  -- words whose bits are available are themselves available (given the two constants).
  have cK : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} (K : BitVec w),
      constBits n ⊆ U → wordBits (fun _ : Fin n → Bool => K) ⊆ U := by
    rintro U w K hc _ ⟨i, rfl⟩
    cases h : K.getLsbD i
    · exact hc (Or.inl (funext fun _ => h))
    · exact hc (Or.inr (funext fun _ => h))
  have cE : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (s m : ℕ), constBits n ⊆ U → wordBits W ⊆ U →
      wordBits (fun x => (W x).extractLsb' s m) ⊆ U := by
    rintro U w W s m hc hW _ ⟨i, rfl⟩
    by_cases h : s + (i : ℕ) < w
    · have hf : (fun x => ((W x).extractLsb' s m).getLsbD i) =
          fun x => (W x).getLsbD (⟨s + i, h⟩ : Fin w) := by
        funext x
        simp [i.isLt]
      beta_reduce
      rw [hf]
      exact hW ⟨_, rfl⟩
    · have hf : (fun x => ((W x).extractLsb' s m).getLsbD i) = fun _ => false := by
        funext x
        simp [BitVec.getLsbD_of_ge _ (s + i) (Nat.le_of_not_lt h)]
      beta_reduce
      rw [hf]
      exact hc (Or.inl rfl)
  have cR : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (k : ℕ), constBits n ⊆ U → wordBits W ⊆ U → wordBits (fun x => W x >>> k) ⊆ U := by
    rintro U w W k hc hW _ ⟨i, rfl⟩
    have hf : (fun x => (W x >>> k).getLsbD i) =
        fun x => ((W x).extractLsb' k w).getLsbD i := by
      funext x
      simp [i.isLt]
    beta_reduce
    rw [hf]
    exact cE k w hc hW ⟨i, rfl⟩
  have cA : ∀ {U : Set ((Fin n → Bool) → Bool)} {w₁ w₂ : ℕ} {A : (Fin n → Bool) → BitVec w₁}
      {B : (Fin n → Bool) → BitVec w₂}, wordBits A ⊆ U → wordBits B ⊆ U →
      wordBits (fun x => A x ++ B x) ⊆ U := by
    rintro U w₁ w₂ A B hA hB _ ⟨i, rfl⟩
    have hi := i.isLt
    by_cases h : (i : ℕ) < w₂
    · have hf : (fun x => (A x ++ B x).getLsbD i) = fun x => (B x).getLsbD (⟨i, h⟩ : Fin w₂) := by
        funext x
        simp only [BitVec.getLsbD_append, h, ↓reduceIte]
      beta_reduce
      rw [hf]
      exact hB ⟨_, rfl⟩
    · have hf : (fun x => (A x ++ B x).getLsbD i) =
          fun x => (A x).getLsbD (⟨i - w₂, by omega⟩ : Fin w₁) := by
        funext x
        simp only [BitVec.getLsbD_append, h, ↓reduceIte]
      beta_reduce
      rw [hf]
      exact hA ⟨_, rfl⟩
  have cS : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (m : ℕ), constBits n ⊆ U → wordBits W ⊆ U →
      wordBits (fun x => (W x).setWidth m) ⊆ U := by
    rintro U w W m hc hW _ ⟨i, rfl⟩
    by_cases h : (i : ℕ) < w
    · have hf : (fun x => ((W x).setWidth m).getLsbD i) =
          fun x => (W x).getLsbD (⟨i, h⟩ : Fin w) := by
        funext x
        simp [i.isLt]
      beta_reduce
      rw [hf]
      exact hW ⟨_, rfl⟩
    · have hf : (fun x => ((W x).setWidth m).getLsbD i) = fun _ => false := by
        funext x
        simp [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt h)]
      beta_reduce
      rw [hf]
      exact hc (Or.inl rfl)
  -- e3: an adder without carry-in is the ripple-carry adder with carry-in `false`.
  have hadd : ∀ {w : ℕ} (A B : (Fin n → Bool) → BitVec w),
      Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
        (wordBits fun x => A x + B x) (5 * w) := by
    intro w A B
    refine (synth_adc A B (fun _ => false)).mono
      (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    exact ⟨i, funext fun x => by simp⟩
  -- e2: chaining rule; a later construction may read the sources and all earlier targets.
  have step : ∀ {Src S' T T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp Src T a → Synthesis gf2Interp S' T' b →
      S' ⊆ Src ∪ T → Synthesis gf2Interp Src (T ∪ T') (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  have up : ∀ {Src T A : Set ((Fin n → Bool) → Bool)}, A ⊆ Src → A ⊆ Src ∪ T :=
    fun h => h.trans Set.subset_union_left
  /- h3. The last two rounds of `mix64`: `C = B ^^^ (B >>> 27)` (64 XORs), `D = C * kMix2`
  (3449 gates, signed-digit chain), `D ^^^ (D >>> 31)` (64 XORs). -/
  have mixTail : ∀ B : (Fin n → Bool) → u64, Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) 3577 := by
    intro B
    have hc : constBits n ⊆ wordBits B ∪ constBits n := Set.subset_union_right
    have hb : wordBits B ⊆ wordBits B ∪ constBits n := Set.subset_union_left
    have g1 : Synthesis gf2Interp (wordBits B ∪ constBits n)
        (wordBits fun x => B x ^^^ (B x >>> 27)) 64 :=
      (synth_xorWord B (fun x => B x >>> 27)).mono (Set.union_subset hb (cR 27 hc hb))
        subset_rfl le_rfl
    have g2 : Synthesis gf2Interp (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪ constBits n)
        (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2) 3449 :=
      (synth_mulConst (fun x => B x ^^^ (B x >>> 27)) kMix2 9 0
        [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] [2, 4, 20, 24, 32, 34, 38, 54]
        (by decide)).mono subset_rfl subset_rfl (by norm_num [shiftSumCost])
    have c2 := step g1 g2 (Set.union_subset (fun f hf => Or.inr hf) (up hc))
    have hD : wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2) ⊆
        wordBits B ∪ constBits n ∪ (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪
          wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2)) :=
      fun f hf => Or.inr (Or.inr hf)
    have c3 := step c2 (synth_xorWord (fun x => (B x ^^^ (B x >>> 27)) * kMix2)
      (fun x => ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)) (Set.union_subset hD (cR 31 (up hc) hD))
    exact c3.mono subset_rfl Set.subset_union_right (by norm_num)
  /- e4. Shared stage: `S = x1lo + kGolden mod 2^58` (295), `Plo` (28), `BM = P * kMix1` (3664). -/
  obtain ⟨A1, hA1⟩ : ∃ A1 : (Fin n → Bool) → BitVec 59, A1 = fun x =>
      ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 59,
      S = fun x => A1 x + (kGolden.setWidth 58).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨Plo, hPlo⟩ : ∃ Plo : (Fin n → Bool) → BitVec 28,
      Plo = fun x => (S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → u64,
      P = fun x => 0#6 ++ ((S x).extractLsb' 34 24 ++ (0#6 ++ Plo x)) := ⟨_, rfl⟩
  obtain ⟨BM, hBM⟩ : ∃ BM : (Fin n → Bool) → u64, BM = fun x => P x * kMix1 := ⟨_, rfl⟩
  have hc0 : constBits n ⊆ wordBits X0 ∪ constBits n := Set.subset_union_right
  have hX0 : wordBits X0 ⊆ wordBits X0 ∪ constBits n := Set.subset_union_left
  have sS : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits S) 295 := by
    have hA1U : wordBits A1 ⊆ wordBits X0 ∪ constBits n := by
      rw [hA1]
      exact cS 59 hc0 (cA (cE 30 28 hc0 hX0) (cA (cK _ hc0) (cE 0 28 hc0 hX0)))
    rw [hS]
    exact (hadd A1 (fun _ => (kGolden.setWidth 58).setWidth 59)).mono
      (Set.union_subset (Set.union_subset hA1U (cK _ hc0)) hc0) subset_rfl (by norm_num)
  have gPlo : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 0 28) ∪
      wordBits (fun x => (S x).extractLsb' 30 28)) (wordBits Plo) 28 := by
    rw [hPlo]
    exact synth_xorWord _ _
  have sPlo := step sS gPlo (Set.union_subset (cE 0 28 (up hc0) Set.subset_union_right)
    (cE 30 28 (up hc0) Set.subset_union_right))
  have gBM : Synthesis gf2Interp (wordBits P ∪ constBits n) (wordBits BM) 3664 := by
    rw [hBM]
    exact (synth_mulConst P kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
      [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] (by decide)).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have hPU : wordBits P ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := by
    have hcU : constBits n ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := up hc0
    rw [hP]
    exact cA (cK _ hcU) (cA (cE 34 24 hcU (fun f hf => Or.inr (Or.inl hf)))
      (cA (cK _ hcU) (fun f hf => Or.inr (Or.inr hf))))
  have sh := step sPlo gBM (Set.union_subset hPU (up hc0))
  /- e5. One member `δ ≠ 0`, built on top of the shared words: X28 (10), xh (6), XHi (30),
  AMid (6), wz' (1181), BTop (180), the last two `mix64` rounds (3577). -/
  have member : ∀ δ : BitVec 2, δ ≠ 0 →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM))
        (wordBits fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden)) 4990 := by
    intro δ hδ
    obtain ⟨X28, hX28⟩ : ∃ X28 : (Fin n → Bool) → BitVec 2,
        X28 = fun x => (S x).extractLsb' 28 2 + (δ - 1) := ⟨_, rfl⟩
    obtain ⟨xh, hxh⟩ : ∃ xh : (Fin n → Bool) → BitVec 6,
        xh = fun x => (X0 x).extractLsb' 58 6 ^^^ δ.setWidth 6 := ⟨_, rfl⟩
    obtain ⟨XHi, hXHi⟩ : ∃ XHi : (Fin n → Bool) → BitVec 6, XHi = fun x =>
        xh x + kGolden.extractLsb' 58 6 + (BitVec.ofBool ((S x).getLsbD 58)).setWidth 6 :=
      ⟨_, rfl⟩
    obtain ⟨AMid, hAMid⟩ : ∃ AMid : (Fin n → Bool) → BitVec 6,
        AMid = fun x => ((S x).extractLsb' 30 4 ++ X28 x) ^^^ XHi x := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : (Fin n → Bool) → BitVec 36,
        z = fun x => XHi x ++ (0#24 ++ AMid x) := ⟨_, rfl⟩
    obtain ⟨wz, hwz⟩ : ∃ wz : (Fin n → Bool) → BitVec 36,
        wz = fun x => z x * kMix1.setWidth 36 := ⟨_, rfl⟩
    obtain ⟨BTop, hBTop⟩ : ∃ BTop : (Fin n → Bool) → BitVec 36,
        BTop = fun x => (BM x).extractLsb' 28 36 + wz x := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (Fin n → Bool) → u64,
        B = fun x => BTop x ++ (BM x).extractLsb' 0 28 := ⟨_, rfl⟩
    -- the target is the last two rounds applied to `B`
    have hfun : (fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^ ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)
        = fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden) := by
      funext x
      have hSx : S x = ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 := by
        subst hS hA1
        rfl
      have hBMx : BM x = (0#6 ++ ((S x).extractLsb' 34 24 ++
          (0#6 ++ ((S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28)))) * kMix1 := by
        subst hBM hP hPlo
        rfl
      have hX28x : X28 x = (S x).extractLsb' 28 2 + (δ - 1) := by
        subst hX28
        rfl
      have hXHix : XHi x = ((X0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool ((S x).getLsbD 58)).setWidth 6 := by
        subst hXHi hxh
        rfl
      rw [e6 (X0 x) δ (S x) (BM x) (X28 x) (XHi x) (hpin x) hδ hSx hBMx hX28x hXHix]
      subst hB hBTop hwz hz hAMid
      rfl
    -- gadget instances, stated on the opaque words
    have g1 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 28 2) ∪
        wordBits (fun _ : Fin n → Bool => δ - 1) ∪ constBits n) (wordBits X28) 10 := by
      rw [hX28]
      exact (hadd _ _).mono subset_rfl subset_rfl (by norm_num)
    have g2 : Synthesis gf2Interp (wordBits (fun x => (X0 x).extractLsb' 58 6) ∪ constBits n)
        (wordBits xh) 6 := by
      rw [hxh]
      exact synth_xorConstWord _ _
    have g3 : Synthesis gf2Interp (wordBits xh ∪
        wordBits (fun _ : Fin n → Bool => kGolden.extractLsb' 58 6) ∪
        {fun x => (S x).getLsbD 58}) (wordBits XHi) 30 := by
      rw [hXHi]
      exact (synth_adc xh (fun _ => kGolden.extractLsb' 58 6) (fun x => (S x).getLsbD 58)).mono
        subset_rfl subset_rfl (by norm_num)
    have g4 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 30 4 ++ X28 x) ∪
        wordBits XHi) (wordBits AMid) 6 := by
      rw [hAMid]
      exact synth_xorWord (fun x => (S x).extractLsb' 30 4 ++ X28 x) XHi
    have g5 : Synthesis gf2Interp (wordBits z ∪ constBits n) (wordBits wz) 1181 := by
      rw [hwz]
      exact (synth_mulConst z (kMix1.setWidth 36) 0 3 [11, 16, 18, 24, 29, 32]
        [6, 9, 13, 21, 26, 34] (by decide)).mono subset_rfl subset_rfl
        (by norm_num [shiftSumCost])
    have g6 : Synthesis gf2Interp (wordBits (fun x => (BM x).extractLsb' 28 36) ∪ wordBits wz ∪
        constBits n) (wordBits BTop) 180 := by
      rw [hBTop]
      exact (hadd _ _).mono subset_rfl subset_rfl (by norm_num)
    have g7 := mixTail B
    rw [hfun] at g7
    -- the sources of the member stage
    have hcS : constBits n ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inl (Or.inr hf)
    have hX0S : wordBits X0 ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inl (Or.inl hf)
    have hSS : wordBits S ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inr (Or.inl (Or.inl hf))
    have hBMS : wordBits BM ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inr (Or.inr hf)
    generalize wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) = Src
      at hcS hX0S hSS hBMS ⊢
    have c1 : Synthesis gf2Interp Src (wordBits X28) 10 :=
      g1.mono (Set.union_subset (Set.union_subset (cE 28 2 hcS hSS) (cK _ hcS)) hcS)
        subset_rfl le_rfl
    have c2 := step c1 g2 (Set.union_subset (cE 58 6 (up hcS) (up hX0S)) (up hcS))
    have c3 := step c2 g3 (Set.union_subset (Set.union_subset
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]) (cK _ (up hcS)))
      (Set.singleton_subset_iff.mpr (up hSS ⟨⟨58, by norm_num⟩, rfl⟩)))
    have c4 := step c3 g4 (Set.union_subset
      (cA (cE 30 4 (up hcS) (up hSS))
        (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
    have hzU : wordBits z ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid) := by
      rw [hz]
      exact cA (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])
        (cA (cK _ (up hcS)) (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
    have c5 := step c4 g5 (Set.union_subset hzU (up hcS))
    have c6 := step c5 g6 (Set.union_subset (Set.union_subset (cE 28 36 (up hcS) (up hBMS))
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])) (up hcS))
    have hBU : wordBits B ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid ∪
        wordBits wz ∪ wordBits BTop) := by
      rw [hB]
      exact cA (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])
        (cE 0 28 (up hcS) (up hBMS))
    have c7 := step c6 g7 (Set.union_subset hBU (up hcS))
    exact c7.mono subset_rfl Set.subset_union_right (by norm_num)
  -- e7. Shared stage once, then the three members.
  have hall := Synthesis.comp sh
    (((member 1 (by decide)).union (member 2 (by decide))).union (member 3 (by decide)))
  exact hall.mono subset_rfl Set.subset_union_right (by norm_num)
-- [END_PROOF]
