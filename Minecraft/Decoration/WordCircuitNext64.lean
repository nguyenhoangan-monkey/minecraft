module

public import Minecraft.Decoration.WordCircuitCore
public import Minecraft.Reference

/-!
# The consistency test after `xSetSeed`

At chunk `(1, 0)` a candidate world is consistent with the observation exactly when bits
`1..59` of the first `nextLongJ` output, taken from the state `(lo, hi) = xSetSeed world`,
equal the candidate XOR the observation's high bits. `multHi59` is that 59-bit value, written
with two `next64` outputs and no `StateM`. `synth_matchBit` builds the test as a circuit of at
most 2,150 gates from the two state words and the expected value.
-/

open Cslib.Circuits

variable {n : ℕ}

/-- One `next64` output from the state `(lo, hi)`, without the `StateM` wrapper. -/
@[expose] public def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo

/--
Bits `1..59` of the first `nextLongJ` output from the state `(lo, hi)`. That output is
`(r₁[32..64) << 32) + signExtend r₂[32..64)`, where `r₁` and `r₂` are the two `next64`
outputs. A negative low half (bit 63 of `r₂`) borrows 1 from the high half, which is the
subtraction below.
-/
@[expose] public def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31

/-- A rotation only permutes the bits of a word, so it is free. -/
theorem wordBits_rotl_subset (V : (Fin n → Bool) → u64) {r : ℕ} (hr : r ≤ 64) :
    wordBits (fun x => rotl (V x) r) ⊆ wordBits V := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : (i : ℕ) < r
  · refine ⟨⟨64 - r + i, by omega⟩, ?_⟩
    funext x
    simp [rotl, hi]
  · refine ⟨⟨i - r, by omega⟩, ?_⟩
    funext x
    simp [rotl, hi, BitVec.getLsbD_of_ge (V x) (64 - r + i) (by omega)]
    exact BitVec.getLsbD_eq_getElem (by omega)

/--
The consistency test `multHi59 lo hi == t`, following `multHi59` literally: four 64-bit
additions, three 64-bit XORs, one 28-bit subtraction and a 59-bit equality test.
-/
public theorem synth_matchBit (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150 := by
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
  have hMH : (fun x => multHi59 (LO x) (HI x)) = fun x => HA x ++ (R2 x).extractLsb' 33 31 := by
    subst hHA hR2 hS2 hL2 hE hH hR1 hS1
    rfl
  -- The gadgets, each from its own sources.
  have st1 : Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n) (wordBits S1)
      (5 * 64) := by
    rw [hS1]; exact synth_addWord LO HI
  have st2 : Synthesis gf2Interp (wordBits (fun x => rotl (S1 x) 17) ∪ wordBits LO ∪ constBits n)
      (wordBits R1) (5 * 64) := by
    rw [hR1]; exact synth_addWord _ LO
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
    rw [hS2]; exact synth_addWord L2 _
  have st7 : Synthesis gf2Interp (wordBits (fun x => rotl (S2 x) 17) ∪ wordBits L2 ∪ constBits n)
      (wordBits R2) (5 * 64) := by
    rw [hR2]; exact synth_addWord _ L2
  have st8 : Synthesis gf2Interp (wordBits (fun x => (R1 x).extractLsb' 32 28) ∪
      wordBits (fun x => (BitVec.ofBool ((R2 x).getLsbD 63)).setWidth 28) ∪ constBits n)
      (wordBits HA) (6 * 28) := by
    rw [hHA]; exact synth_subWord _ _
  have st9 := synth_eqWord (fun x => multHi59 (LO x) (HI x)) T
  -- The free rewirings between the gadgets.
  have i2 := wordBits_rotl_subset S1 (r := 17) (by norm_num)
  have i4 := wordBits_rotl_subset LO (r := 49) (by norm_num)
  have i5 := wordBits_shiftLeft_subset (U := wordBits H ∪ constBits n) 21
    Set.subset_union_right Set.subset_union_left
  have i6 := wordBits_rotl_subset H (r := 28) (by norm_num)
  have i7 := wordBits_rotl_subset S2 (r := 17) (by norm_num)
  have i8a := wordBits_extractLsb'_subset (U := wordBits R1 ∪ constBits n) 32 28
    Set.subset_union_right Set.subset_union_left
  have h63 : (fun x => (R2 x).getLsbD 63) ∈ wordBits R2 ∪ constBits n :=
    Or.inl ⟨⟨63, by norm_num⟩, rfl⟩
  have i8b := wordBits_ofBool_subset 28 h63 Set.subset_union_right
  have i9 : wordBits (fun x => multHi59 (LO x) (HI x)) ⊆
      wordBits HA ∪ wordBits R2 ∪ constBits n := by
    rw [hMH]
    exact wordBits_append_subset (fun _ h => Or.inl (Or.inl h))
      (wordBits_extractLsb'_subset 33 31 Set.subset_union_right (fun _ h => Or.inl (Or.inr h)))
  -- Chain the gadgets.
  have c1 := st1.mono (s' := wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
    (fun f hf => by
      rcases hf with (h | h) | h <;> simp only [Set.mem_union, h, true_or, or_true])
    subset_rfl le_rfl
  have c2 := synthesis_step c1 st2 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, i2 h, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  have c3 := synthesis_step c2 st3 (fun f hf => by
    rcases hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true])
  have c4 := synthesis_step c3 st4 (fun f hf => by
    rcases hf with h | h
    · simp only [Set.mem_union, i4 h, true_or]
    · simp only [Set.mem_union, h, or_true])
  have c5 := synthesis_step c4 st5 (fun f hf => by
    rcases hf with h | h
    · simp only [Set.mem_union, h, or_true]
    · rcases i5 h with h' | h' <;> simp only [Set.mem_union, h', true_or, or_true])
  have c6 := synthesis_step c5 st6 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, h, or_true]
    · simp only [Set.mem_union, i6 h, true_or, or_true]
    · simp only [Set.mem_union, h, true_or, or_true])
  have c7 := synthesis_step c6 st7 (fun f hf => by
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, i7 h, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  have c8 := synthesis_step c7 st8 (fun f hf => by
    rcases hf with (h | h) | h
    · rcases i8a h with h' | h' <;> simp only [Set.mem_union, h', true_or, or_true]
    · rcases i8b h with h' | h' <;> simp only [Set.mem_union, h', true_or, or_true]
    · simp only [Set.mem_union, h, true_or, or_true])
  have c9 := synthesis_step c8 st9 (fun f hf => by
    rcases hf with (h | h) | h
    · rcases i9 h with (h' | h') | h' <;> simp only [Set.mem_union, h', true_or, or_true]
    all_goals simp only [Set.mem_union, h, true_or, or_true])
  exact c9.mono subset_rfl Set.subset_union_right (by norm_num)
