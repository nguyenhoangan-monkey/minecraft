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
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := sorry

theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := sorry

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
theorem synth_lo1 {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1300 :=
by
  -- The two constant multipliers as shift-and-subtract chains:
  -- `kMix1 ≡ 1 - 2^3 (mod 2^6)` and `kMix2 ≡ 0x114411200 - 0x1100015 (mod 2^33)`.
  have hK3 : shiftSum (1#6) 0 [] - shiftSum (1#6) 3 [] = kMix1.setWidth 6 := by decide
  have hK4 : shiftSum (1#33) 9 [12, 16, 22, 26, 28, 32] - shiftSum (1#33) 0 [2, 4, 20, 24] =
      kMix2.setWidth 33 := by decide
  -- A bit function reading bit `j` of a word is that word's bit, or constantly `false`.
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
  have hwb : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (S : Set ((Fin n → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i
  -- Bits of the three input words, and the constant `false`, are available sources.
  have hA : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (A0 x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit A0 F j hF with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
  have hB : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (BLow x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit BLow F j hF with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  have hP : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (P2 x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit P2 F j hF with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hfalse : (fun _ : Fin n → Bool => false) ∈
      wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := Or.inr (Or.inl rfl)
  -- Composition: a gadget whose sources are inputs or earlier targets extends the circuit.
  have step : ∀ {S S' T : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) S a →
      Synthesis gf2Interp S' T b →
      S' ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
        (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  -- The intermediate words of the target body, in evaluation order.
  obtain ⟨AH, hAH⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => AH x * kMix1.setWidth 6 := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (BLow x).extractLsb' 58 6 + U x := ⟨_, rfl⟩
  obtain ⟨CM, hCM⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (BLow x).extractLsb' 31 6 ^^^ BT x := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ W : (Fin n → Bool) → BitVec (6 + 21 + 6),
      W = fun x => BT x ++ (BLow x).extractLsb' 37 21 ++ CM x := ⟨_, rfl⟩
  obtain ⟨WZ, hWZ⟩ : ∃ W : (Fin n → Bool) → BitVec 33,
      W = fun x => CT x * kMix2.setWidth 33 := ⟨_, rfl⟩
  obtain ⟨DT, hDT⟩ : ∃ W : (Fin n → Bool) → BitVec 33,
      W = fun x => (P2 x).extractLsb' 31 33 + WZ x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ W : (Fin n → Bool) → BitVec (33 + 31),
      W = fun x => DT x ++ (P2 x).extractLsb' 0 31 := ⟨_, rfl⟩
  -- e1: `AH = A0[58, 64) ^^^ δ` (6 gates).
  have c1 : Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits AH) 6 := by
    rw [hAH]
    refine (synth_xorConstWord (fun x => (A0 x).extractLsb' 58 6) (δ.setWidth 6)).mono
      (Set.union_subset (hwb _ _ fun i => hA _ (58 + i) fun x => ?_) (fun f hf => Or.inr hf))
      subset_rfl le_rfl
    simp [i.isLt]
  -- e2: `U = AH * kMix1` on 6 bits (36 gates).
  have e2 : Synthesis gf2Interp (wordBits AH ∪ constBits n) (wordBits U) 36 := by
    rw [hU]
    exact (synth_mulConst AH _ 0 3 [] [] hK3).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have c2 := step c1 e2 (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, true_or, or_true])
  -- e3: `BT = BLow[58, 64) + U` (30 gates; carry-in `false`).
  have e3 : Synthesis gf2Interp
      (wordBits (fun x => (BLow x).extractLsb' 58 6) ∪ wordBits U ∪ {fun _ => false})
      (wordBits BT) 30 := by
    refine (synth_adc (fun x => (BLow x).extractLsb' 58 6) U fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hBT]
  have c3 := step c2 e3 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact hwb _ _ fun i => Or.inl (hB _ (58 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)
  -- e4: `CM = BLow[31, 37) ^^^ BT` (6 gates).
  have e4 : Synthesis gf2Interp (wordBits (fun x => (BLow x).extractLsb' 31 6) ∪ wordBits BT)
      (wordBits CM) 6 := by
    rw [hCM]
    exact synth_xorWord _ BT
  have c4 := step c3 e4 (by
    refine Set.union_subset ?_ ?_
    · exact hwb _ _ fun i => Or.inl (hB _ (31 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf))
  -- e5: `WZ = CT * kMix2` on 33 bits (918 gates).
  have e5 : Synthesis gf2Interp (wordBits CT ∪ constBits n) (wordBits WZ) 918 := by
    rw [hWZ]
    exact (synth_mulConst CT _ 9 0 [12, 16, 22, 26, 28, 32] [2, 4, 20, 24] hK4).mono
      subset_rfl subset_rfl (by norm_num [shiftSumCost])
  -- `CT = BT ++ BLow[37, 58) ++ CM`: low 6 bits from `CM`, middle 21 from `BLow`, top 6 from `BT`.
  have hCTbit : ∀ x (j : ℕ), (CT x).getLsbD j =
      if j < 6 then (CM x).getLsbD j
      else if j - 6 < 21 then (BLow x).getLsbD (37 + (j - 6))
      else (BT x).getLsbD (j - 6 - 21) := by
    intro x j
    rw [hCT, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs <;> simp_all
  have hCTsrc : wordBits CT ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM) := by
    refine hwb _ _ fun i => ?_
    by_cases h6 : (i : ℕ) < 6
    · have hfun : (fun x => (CT x).getLsbD i) = fun x => (CM x).getLsbD i := by
        funext x
        rw [hCTbit]; simp only [h6, ↓reduceIte]
      rw [hfun]
      exact Or.inr (Or.inr ⟨⟨i, h6⟩, rfl⟩)
    · by_cases h27 : (i : ℕ) - 6 < 21
      · exact Or.inl (hB _ (37 + (i - 6)) fun x => by
          rw [hCTbit]; simp only [h6, h27, ↓reduceIte])
      · have hfun : (fun x => (CT x).getLsbD i) = fun x => (BT x).getLsbD (i - 6 - 21) := by
          funext x
          rw [hCTbit]; simp only [h6, h27, ↓reduceIte]
        rw [hfun]
        exact Or.inr (Or.inl (Or.inr ⟨⟨i - 6 - 21, by omega⟩, rfl⟩))
  have c5 := step c4 e5 (Set.union_subset hCTsrc (fun f hf => Or.inl (Or.inr hf)))
  -- e6: `DT = P2[31, 64) + WZ` (165 gates; carry-in `false`).
  have e6 : Synthesis gf2Interp
      (wordBits (fun x => (P2 x).extractLsb' 31 33) ∪ wordBits WZ ∪ {fun _ => false})
      (wordBits DT) 165 := by
    refine (synth_adc (fun x => (P2 x).extractLsb' 31 33) WZ fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hDT]
  have c6 := step c5 e6 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact hwb _ _ fun i => Or.inl (hP _ (31 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)
  -- e7: `D ^^^ (D >>> 31)` (64 gates), where `D = DT ++ P2[0, 31)`.
  have hDbit : ∀ x (j : ℕ), (D x).getLsbD j =
      if j < 31 then (P2 x).getLsbD j else (DT x).getLsbD (j - 31) := by
    intro x j
    rw [hD, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs <;> simp_all
  have hDsrc : wordBits D ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    refine hwb _ _ fun i => ?_
    by_cases h31 : (i : ℕ) < 31
    · exact Or.inl (hP _ i fun x => by rw [hDbit]; simp only [h31, ↓reduceIte])
    · have hfun : (fun x => (D x).getLsbD i) = fun x => (DT x).getLsbD (i - 31) := by
        funext x
        rw [hDbit]; simp only [h31, ↓reduceIte]
      rw [hfun]
      exact Or.inr (Or.inr ⟨⟨i - 31, by omega⟩, rfl⟩)
  -- Bit `j` of `D >>> 31` is bit `j` of `DT` (constantly `false` once `j ≥ 33`).
  have hDshr : wordBits (fun x => D x >>> 31) ⊆
      (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    refine hwb _ _ fun i => ?_
    rcases hbit DT (fun x => (D x >>> 31).getLsbD i) i (fun x => by
        rw [BitVec.getLsbD_ushiftRight, hDbit]; simp)
      with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  have c7 := step c6 (synth_xorWord D fun x => D x >>> 31) (Set.union_subset hDsrc hDshr)
  -- The last target is the statement's body after unfolding its `let`s.
  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hD hDT hWZ hCT hCM hBT hU hAH
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨i, rfl⟩
-- [END_PROOF]