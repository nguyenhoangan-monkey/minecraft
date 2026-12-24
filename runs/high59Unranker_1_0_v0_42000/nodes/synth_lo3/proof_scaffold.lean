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

theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w) := sorry

theorem synth_lo1 {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1300 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600 :=
by
  /- Multiplying `H ++ Lo` by `K` gives the product of `0 ++ Lo` (which does not depend on `H`)
  with only its top `m` bits corrected by the small product `H * (K mod 2^m)`. In `Nat`:
  writing `l * k = q * 2^s + r`, we get `(h * 2^s + l) * k = (q + h * k) * 2^s + r`. -/
  have mul_append_split : ∀ {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)),
      (H ++ Lo) * K =
        (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++
          ((0#m ++ Lo) * K).extractLsb' 0 s := by
    intro m s H Lo K
    apply BitVec.eq_of_toNat_eq
    have hl := Lo.isLt
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    simp only [BitVec.toNat_mul, BitVec.toNat_append, BitVec.toNat_add, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ hpos),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    set h := H.toNat
    set l := Lo.toNat
    set k := K.toNat
    have hdm := Nat.div_add_mod (l * k) (2 ^ s)
    set q := l * k / 2 ^ s
    set r := l * k % 2 ^ s
    have hr : r < 2 ^ s := Nat.mod_lt _ hpos
    have hpow : 2 ^ (m + s) = 2 ^ s * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have ha : l * k % (2 ^ s * 2 ^ m) % 2 ^ s = r := Nat.mod_mul_right_mod _ _ _
    have hb : l * k % (2 ^ s * 2 ^ m) / 2 ^ s = q % 2 ^ m := Nat.mod_mul_right_div_self _ _ _
    rw [ha, hb]
    have hd : (h * 2 ^ s + l) * k = r + 2 ^ s * (q + h * k) := by
      rw [add_mul, ← hdm]; ring
    rw [hd, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hc : (q % 2 ^ m + h * (k % 2 ^ m) % 2 ^ m) % 2 ^ m = (q + h * k) % 2 ^ m := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod]
    rw [Nat.mod_mod, hc]
    ring
  /- `v0World δ` flips world bits 28, 29, 58, 59. In `y ^^^ (y >>> 30)` the flips at 28, 29
  cancel against the shifted copies of the flips at 58, 59, so only the top six bits of the
  first xorshift depend on `δ`. -/
  have xorShr30_v0World_split : ∀ (x0 : u64) (δ : BitVec 2),
      ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
        ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
          (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58 := by
    intro x0 δ
    have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
    have hx : ∀ j, 64 ≤ j → x0.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge x0 j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h58 : i < 58
    · simp only [h58, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h28 : i < 28
      · simp [h28, show 30 + i < 58 by omega, show 30 + i < 64 by omega,
          hδ (30 + i - 28) (by omega)]
      · by_cases h30 : i < 30
        · by_cases h29 : i = 28
          · subst h29
            simp
            cases δ[0] <;> cases x0[58] <;> rfl
          · have : i = 29 := by omega
            subst this
            simp
            cases δ[1] <;> cases x0[59] <;> rfl
        · by_cases h34 : 30 + i < 64
          · simp [h28, show ¬ 30 + i < 58 by omega, h34, h58,
              show i - 28 < 64 by omega, show 30 + i - 28 < 64 by omega,
              show 30 + i - 58 < 64 by omega, hδ (i - 28) (by omega),
              hδ (30 + i - 28) (by omega), hδ (30 + i - 58) (by omega)]
          · simp [h28, h34, h58, show i - 28 < 64 by omega, hδ (i - 28) (by omega)]
    · simp only [h58, decide_false, Bool.false_and, ↓reduceIte]
      simp [show ¬ 30 + i < 64 by omega, show ¬ i < 28 by omega, hδ (i - 28) (by omega),
        hx (30 + i) (by omega),
        show i - 28 < 64 by omega, show i - 58 < 64 by omega, show i - 58 < 6 by omega,
        show 58 + (i - 58) = i by omega]
  /- After the first multiplication only the top six bits `bTop` differ between members. The
  second xorshift then reads `bTop` only in bits `31..63`, so its low 31 bits are shared. -/
  have xorShr27_append_split : ∀ (bTop : BitVec 6) (bLow : u64),
      (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
        (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
          (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31 := by
    intro bTop bLow
    have hT : ∀ j, 6 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h31 : i < 31
    · simp [h31, show i < 58 by omega, show 27 + i < 58 by omega, show 27 + i < 64 by omega]
    · by_cases h37 : i < 37
      · simp [h31, h37, show i < 58 by omega, show ¬ 27 + i < 58 by omega,
          show 27 + i < 64 by omega, show i - 31 < 6 by omega,
          show 27 + i - 58 = i - 31 by omega, show 27 + i - 58 < 6 by omega,
          show 31 + (i - 31) = i by omega]
      · by_cases h58 : i < 58
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
            show i - 31 < 27 by omega, show i - 31 < 33 by omega, hT (27 + i - 58) (by omega)]
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show ¬ i - 31 - 6 < 21 by omega, show ¬ i - 31 < 27 by omega,
            show i - 31 - 6 - 21 = i - 58 by omega, show i - 58 < 6 by omega,
            show i - 31 < 33 by omega, show i - 58 < 64 by omega, hT (27 + i - 58) (by omega)]
  /- The sharing identity: `mix64 (x0 ^^^ v0World δ)` is computed from three `δ`-independent
  words `a0`, `bLow`, `P2` plus a 6-bit and a 33-bit correction. -/
  have hC6 : ∀ (x0 : u64) (δ : BitVec 2),
      mix64 (x0 ^^^ v0World δ) =
        (let a0 : u64 := x0 ^^^ (x0 >>> 30)
         let bLow : u64 := (0#6 ++ a0.extractLsb' 0 58) * kMix1
         let P2 : u64 := (0#33 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31) * kMix2
         let bTop : BitVec 6 :=
           bLow.extractLsb' 58 6 + (a0.extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
         let cTop : BitVec 33 :=
           bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)
         let d : u64 := (P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31
         d ^^^ (d >>> 31)) := by
    intro x0 δ
    simp only [mix64]
    rw [xorShr30_v0World_split x0 δ, mul_append_split (m := 6) (s := 58) _ _ kMix1,
      xorShr27_append_split, mul_append_split (m := 33) (s := 31) _ _ kMix2]
  -- Shift-and-add chains (non-adjacent forms) for the two `mix64` constants.
  have hK1 : shiftSum (1#64) 0 [11, 16, 18, 24, 29, 32, 43, 46] -
      shiftSum (1#64) 3 [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] = kMix1 := by decide
  have hK2 : shiftSum (1#64) 9 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] -
      shiftSum (1#64) 0 [2, 4, 20, 24, 32, 34, 38, 54] = kMix2 := by decide
  -- The shared words of the three members.
  obtain ⟨A0, hA0⟩ : ∃ A0 : (Fin n → Bool) → u64, A0 = fun x => X0 x ^^^ (X0 x >>> 30) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : (Fin n → Bool) → u64,
      M1 = fun x => (0#6 ++ (A0 x).extractLsb' 0 58 : u64) := ⟨_, rfl⟩
  obtain ⟨BLow, hBLow⟩ : ∃ B : (Fin n → Bool) → u64, B = fun x => M1 x * kMix1 := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ C : (Fin n → Bool) → u64, C = fun x => BLow x ^^^ (BLow x >>> 27) :=
    ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : (Fin n → Bool) → u64,
      M = fun x => (0#33 ++ (CB x).extractLsb' 0 31 : u64) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : (Fin n → Bool) → u64, P = fun x => M2 x * kMix2 := ⟨_, rfl⟩
  -- Selecting a bit of a word, or a constant `false`, is free.
  have hbit : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (F : (Fin n → Bool) → Bool) (j : ℕ),
      (∀ x, F x = (W x).getLsbD j) → F ∈ wordBits W ∪ constBits n := by
    intro w W F j hF
    have hF' : F = fun x => (W x).getLsbD j := funext hF
    subst hF'
    by_cases hj : j < w
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · refine Or.inr (Or.inl ?_)
      funext x
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hfalse : ∀ F : (Fin n → Bool) → Bool, (∀ x, F x = false) → F ∈ constBits n :=
    fun F hF => Or.inl (funext hF)
  have hwb : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (S : Set ((Fin n → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i
  -- Each new gadget may read the sources and every word built so far.
  have step : ∀ {S S' T : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) S a → Synthesis gf2Interp S' T b →
      S' ⊆ (wordBits X0 ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  -- c1: `A0 = X0 ^^^ (X0 >>> 30)`, 64 gates.
  have hsh30 : wordBits (fun x => X0 x >>> 30) ⊆ wordBits X0 ∪ constBits n :=
    hwb _ _ fun i => hbit X0 _ (30 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset Set.subset_union_left hsh30) subset_rfl le_rfl
  -- c2: `BLow = (0#6 ++ A0[0..58)) * kMix1`, the shared first product.
  have hM1src : wordBits M1 ⊆ wordBits A0 ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 58
      · exact hbit A0 _ i fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m1 := synth_mulConst M1 kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
    [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] hK1
  rw [← hBLow] at m1
  have c2 := step c1 m1 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM1src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  -- c3: `CB = BLow ^^^ (BLow >>> 27)`, 64 gates.
  have hsh27 : wordBits (fun x => BLow x >>> 27) ⊆ wordBits BLow ∪ constBits n :=
    hwb _ _ fun i => hbit BLow _ (27 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := step c2 x3 (fun f hf => by
    rcases hf with hf | hf
    · simp only [Set.mem_union, hf, true_or, or_true]
    · rcases hsh27 hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true])
  -- c4: `P2 = (0#33 ++ CB[0..31)) * kMix2`, the shared second product.
  have hM2src : wordBits M2 ⊆ wordBits CB ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 31
      · exact hbit CB _ i fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m2 := synth_mulConst M2 kMix2 9 0 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63]
    [2, 4, 20, 24, 32, 34, 38, 54] hK2
  rw [← hP2] at m2
  have c4 := step c3 m2 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM2src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  -- c5–c7: the per-member corrections for `δ = 1, 2, 3`.
  have c5 := step c4 (synth_lo1 A0 BLow P2 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c6 := step c5 (synth_lo1 A0 BLow P2 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c7 := step c6 (synth_lo1 A0 BLow P2 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  -- Each member's `mix64` output is the corresponding `synth_lo1` word, by `hC6`.
  refine c7.mono subset_rfl ?_ (by norm_num [shiftSumCost])
  subst hP2 hM2 hCB hBLow hM1 hA0
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · refine Or.inl (Or.inl (Or.inr ⟨i, ?_⟩))
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 1)).symm
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 2)).symm
  · refine Or.inr ⟨i, ?_⟩
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 3)).symm
-- [END_PROOF]
