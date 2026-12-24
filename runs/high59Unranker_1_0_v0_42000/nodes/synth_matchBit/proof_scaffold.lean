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
-- Proved sibling: bitwise XOR of two words costs one gate per bit.
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := sorry

-- Ripple-carry adder with carry-in: five gates per bit (sum and carry cells).
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) := sorry

-- Subtractor `A - B = A + ~~~B + 1`: six gates per bit.
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w) := sorry

-- Equality comparator: three gates per bit.
theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w) := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150 :=
by
  -- Free re-indexing: these word operations create no gates, since every output bit is an
  -- available bit or a constant.
  -- (I1) A rotation by `r ≤ 64` only permutes bits.
  have hrot : ∀ (V : (Fin n → Bool) → u64) (r : ℕ), r ≤ 64 →
      wordBits (fun x => rotl (V x) r) ⊆ wordBits V := by
    intro V r hr
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < r
    · refine ⟨⟨64 - r + i, by omega⟩, ?_⟩
      funext x
      simp [rotl, hi]
    · -- here `64 - r + i ≥ 64`, so the wrapped-around half contributes nothing
      refine ⟨⟨i - r, by omega⟩, ?_⟩
      funext x
      simp [rotl, hi, BitVec.getLsbD_of_ge (V x) (64 - r + i) (by omega)]
      exact BitVec.getLsbD_eq_getElem (by omega)
  -- (I2) A left shift fills the low bits with the constant `false`.
  have hshl : ∀ (V : (Fin n → Bool) → u64) (k : ℕ),
      wordBits (fun x => V x <<< k) ⊆ wordBits V ∪ constBits n := by
    intro V k
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < k
    · refine Or.inr (Or.inl ?_)
      funext x
      simp [hi]
    · refine Or.inl ⟨⟨i - k, by omega⟩, ?_⟩
      funext x
      simp [hi]
      exact BitVec.getLsbD_eq_getElem (by omega)
  -- (I3) An extraction window inside the word.
  have hext : ∀ {w : ℕ} (V : (Fin n → Bool) → BitVec w) (start len : ℕ), start + len ≤ w →
      wordBits (fun x => (V x).extractLsb' start len) ⊆ wordBits V := by
    intro w V start len h
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨start + i, by omega⟩, ?_⟩
    funext x
    simp
  -- (I4) Concatenation.
  have happ : ∀ {p q : ℕ} (A : (Fin n → Bool) → BitVec p) (B : (Fin n → Bool) → BitVec q),
      wordBits (fun x => A x ++ B x) ⊆ wordBits A ∪ wordBits B := by
    intro p q A B
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < q
    · refine Or.inr ⟨⟨i, hi⟩, ?_⟩
      funext x
      show (B x).getLsbD i = (A x ++ B x).getLsbD i
      rw [BitVec.getLsbD_append]
      simp [hi]
    · refine Or.inl ⟨⟨i - q, by omega⟩, ?_⟩
      funext x
      show (A x).getLsbD (i - q) = (A x ++ B x).getLsbD i
      rw [BitVec.getLsbD_append]
      simp [hi]
  -- (I5) One bit padded with zeros.
  have hpad : ∀ (f : (Fin n → Bool) → Bool) (w : ℕ),
      wordBits (fun x => (BitVec.ofBool (f x)).setWidth w) ⊆ {f} ∪ constBits n := by
    intro f w
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) = 0
    · refine Or.inl ?_
      funext x
      simp [hi, Fin.pos i]
    · refine Or.inr (Or.inl ?_)
      funext x
      simp [BitVec.getLsbD_ofBool, hi]
  -- Adder without carry-in: the carry-in wire is the constant `false`.
  have hadd : ∀ {w : ℕ} (A B : (Fin n → Bool) → BitVec w), Synthesis gf2Interp
      (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x + B x) (5 * w) := by
    intro w A B
    refine (synth_adc A B (fun _ => false)).mono
      (Set.union_subset_union subset_rfl (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    exact ⟨i, by funext x; simp⟩
  -- The intermediate words of `multHi59`, as opaque names fixed by their equations.
  obtain ⟨S1, hS1⟩ : ∃ S1 : (Fin n → Bool) → u64, S1 = fun x => LO x + HI x := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : (Fin n → Bool) → u64, R1 = fun x => rotl (S1 x) 17 + LO x :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (Fin n → Bool) → u64, H = fun x => HI x ^^^ LO x := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin n → Bool) → u64, E = fun x => rotl (LO x) 49 ^^^ H x := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : (Fin n → Bool) → u64, L2 = fun x => E x ^^^ (H x <<< 21) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : (Fin n → Bool) → u64, S2 = fun x => L2 x + rotl (H x) 28 :=
    ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : (Fin n → Bool) → u64, R2 = fun x => rotl (S2 x) 17 + L2 x :=
    ⟨_, rfl⟩
  obtain ⟨HA, hHA⟩ : ∃ HA : (Fin n → Bool) → BitVec 28, HA = fun x =>
      (R1 x).extractLsb' 32 28 - (BitVec.ofBool ((R2 x).getLsbD 63)).setWidth 28 := ⟨_, rfl⟩
  -- `multHi59` is the subtractor output followed by a window of `R2`.
  have hMH : (fun x => multHi59 (LO x) (HI x)) = fun x => HA x ++ (R2 x).extractLsb' 33 31 := by
    subst hHA hR2 hS2 hL2 hE hH hR1 hS1
    rfl
  -- The nine stages, each with its own gadget.
  have st1 : Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n) (wordBits S1)
      (5 * 64) := by
    rw [hS1]; exact hadd LO HI
  have st2 : Synthesis gf2Interp (wordBits (fun x => rotl (S1 x) 17) ∪ wordBits LO ∪ constBits n)
      (wordBits R1) (5 * 64) := by
    rw [hR1]; exact hadd _ LO
  have st3 : Synthesis gf2Interp (wordBits HI ∪ wordBits LO) (wordBits H) 64 := by
    rw [hH]; exact synth_xorWord HI LO
  have st4 : Synthesis gf2Interp (wordBits (fun x => rotl (LO x) 49) ∪ wordBits H)
      (wordBits E) 64 := by
    rw [hE]; exact synth_xorWord _ H
  have st5 : Synthesis gf2Interp (wordBits E ∪ wordBits (fun x => H x <<< 21))
      (wordBits L2) 64 := by
    rw [hL2]; exact synth_xorWord E _
  have st6 : Synthesis gf2Interp (wordBits L2 ∪ wordBits (fun x => rotl (H x) 28) ∪ constBits n)
      (wordBits S2) (5 * 64) := by
    rw [hS2]; exact hadd L2 _
  have st7 : Synthesis gf2Interp (wordBits (fun x => rotl (S2 x) 17) ∪ wordBits L2 ∪ constBits n)
      (wordBits R2) (5 * 64) := by
    rw [hR2]; exact hadd _ L2
  have st8 : Synthesis gf2Interp (wordBits (fun x => (R1 x).extractLsb' 32 28) ∪
      wordBits (fun x => (BitVec.ofBool ((R2 x).getLsbD 63)).setWidth 28) ∪ constBits n)
      (wordBits HA) (6 * 28) := by
    rw [hHA]; exact synth_subWord _ _
  have st9 := synth_eqWord (fun x => multHi59 (LO x) (HI x)) T
  -- Free inclusions for the re-indexed sources.
  have i2 := hrot S1 17 (by norm_num)
  have i4 := hrot LO 49 (by norm_num)
  have i5 := hshl H 21
  have i6 := hrot H 28 (by norm_num)
  have i7 := hrot S2 17 (by norm_num)
  have i8a := hext R1 32 28 (by norm_num)
  have i8b := hpad (fun x => (R2 x).getLsbD 63) 28
  have h63 : (fun x => (R2 x).getLsbD 63) ∈ wordBits R2 := ⟨⟨63, by norm_num⟩, rfl⟩
  have i9 : wordBits (fun x => multHi59 (LO x) (HI x)) ⊆ wordBits HA ∪ wordBits R2 := by
    rw [hMH]
    exact (happ _ _).trans
      (Set.union_subset_union subset_rfl (hext R2 33 31 (by norm_num)))
  -- Composition: every earlier target stays available.
  have step : ∀ {S S' U : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n) S a →
      Synthesis gf2Interp S' U b →
      S' ⊆ (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n) (S ∪ U) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  -- Each source bit is reduced to membership in one named word (or the constants), which then
  -- appears verbatim as a disjunct of the accumulated source set.
  have c1 := st1.mono (s' := wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
    (fun f hf => by
      rcases hf with (h | h) | h <;> simp only [Set.mem_union, h, true_or, or_true])
    subset_rfl le_rfl
  have c2 := step c1 st2 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, i2 h, true_or, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  have c3 := step c2 st3 (fun f hf => by
    rcases hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true])
  have c4 := step c3 st4 (fun f hf => by
    rcases hf with h | h
    · simp only [Set.mem_union, i4 h, true_or, or_true]
    · simp only [Set.mem_union, h, true_or, or_true])
  have c5 := step c4 st5 (fun f hf => by
    rcases hf with h | h
    · simp only [Set.mem_union, h, true_or, or_true]
    · rcases i5 h with h' | h' <;> simp only [Set.mem_union, h', true_or, or_true])
  have c6 := step c5 st6 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, i6 h, true_or, or_true]
    · simp only [Set.mem_union, h, true_or, or_true])
  have c7 := step c6 st7 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, i7 h, true_or, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  have c8 := step c7 st8 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, i8a h, true_or, or_true]
    · rcases i8b h with h' | h'
      · rw [Set.mem_singleton_iff] at h'
        subst h'
        simp only [Set.mem_union, h63, true_or, or_true]
      · simp only [Set.mem_union, h', true_or, or_true]
    · simp only [Set.mem_union, h, true_or, or_true])
  have c9 := step c8 st9 (fun f hf => by
    rcases hf with (h | h) | h
    · rcases i9 h with h' | h' <;> simp only [Set.mem_union, h', true_or, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  exact c9.mono subset_rfl Set.subset_union_right (by norm_num)
-- [END_PROOF]