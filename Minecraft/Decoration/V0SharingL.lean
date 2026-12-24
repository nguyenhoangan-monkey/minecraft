module

public import Minecraft.Decoration.TwoOfFour
public import Minecraft.Decoration.WordCircuitCore
import Minecraft.Decoration.Mix64Stages
import Minecraft.Decoration.WordCircuitMul

/-!
# Shared circuit for the first `mix64` of three coset members

`synth_lo3` computes `mix64 (x₀ ^^^ v0World δ)` for `δ = 1, 2, 3` in at most 12,600 gates.
Three separate `mix64` circuits would cost about 22,000, so the members must share work.
`mix64_xor_v0World` names the shared words: the two 64-bit products `bLow` and `P2` are
computed once (about 7,100 gates), and each member adds a 6-bit and a 33-bit product and two
short additions (`synth_lo1`, at most 1,300 gates).
-/

open Cslib.Circuits

variable {n : ℕ}

/--
The part of `mix64 (x₀ ^^^ v0World δ)` that depends on `δ`, given the shared words `a0`, `bLow`
and `P2`: the top six bits `bTop` of the first product, the 33-bit correction of the second
product, and the final xorshift.
-/
theorem synth_lo1 (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1300 := by
  -- The two short multipliers as signed shift-sums: `kMix1 ≡ 1 - 8 (mod 2^6)`, and `kMix2`
  -- modulo `2^33`.
  have hK3 : shiftSum (1#6) 0 [] - shiftSum (1#6) 3 [] = kMix1.setWidth 6 := by decide
  have hK4 : shiftSum (1#33) 9 [12, 16, 22, 26, 28, 32] - shiftSum (1#33) 0 [2, 4, 20, 24] =
      kMix2.setWidth 33 := by decide
  have hc : constBits n ⊆ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n :=
    Set.subset_union_right
  have hA0 : wordBits A0 ⊆ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n :=
    fun _ h => Or.inl (Or.inl (Or.inl h))
  have hBL : wordBits BLow ⊆ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n :=
    fun _ h => Or.inl (Or.inl (Or.inr h))
  have hP2 : wordBits P2 ⊆ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n :=
    fun _ h => Or.inl (Or.inr h)
  have hfalse : (fun _ : Fin n → Bool => false) ∈
      wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := hc (Or.inl rfl)
  -- Name every intermediate word.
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
  -- `AH = a0[58..64) ^^^ δ`: 6 gates.
  have c1 : Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits AH) 6 := by
    rw [hAH]
    exact (synth_xorConstWord (fun x => (A0 x).extractLsb' 58 6) (δ.setWidth 6)).mono
      (Set.union_subset (wordBits_extractLsb'_subset 58 6 hc hA0) hc) subset_rfl le_rfl
  -- `U = AH * kMix1` in 6 bits: 36 gates.
  have e2 : Synthesis gf2Interp (wordBits AH ∪ constBits n) (wordBits U) 36 := by
    rw [hU]
    exact (synth_mulConst AH _ 0 3 [] [] hK3).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have c2 := synthesis_step c1 e2 (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, true_or, or_true])
  -- `bTop = bLow[58..64) + U`: 30 gates.
  have e3 : Synthesis gf2Interp
      (wordBits (fun x => (BLow x).extractLsb' 58 6) ∪ wordBits U ∪ {fun _ => false})
      (wordBits BT) 30 := by
    refine (synth_adc (fun x => (BLow x).extractLsb' 58 6) U fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hBT]
  have c3 := synthesis_step c2 e3 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact (wordBits_extractLsb'_subset 58 6 hc hBL).trans Set.subset_union_left
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)
  -- `CM = bLow[31..37) ^^^ bTop`: 6 gates.
  have e4 : Synthesis gf2Interp (wordBits (fun x => (BLow x).extractLsb' 31 6) ∪ wordBits BT)
      (wordBits CM) 6 := by
    rw [hCM]
    exact synth_xorWord _ BT
  have c4 := synthesis_step c3 e4 (by
    refine Set.union_subset ?_ ?_
    · exact (wordBits_extractLsb'_subset 31 6 hc hBL).trans Set.subset_union_left
    · intro f hf
      exact Or.inr (Or.inr hf))
  -- `WZ = cTop * kMix2` in 33 bits: 918 gates.
  have e5 : Synthesis gf2Interp (wordBits CT ∪ constBits n) (wordBits WZ) 918 := by
    rw [hWZ]
    exact (synth_mulConst CT _ 9 0 [12, 16, 22, 26, 28, 32] [2, 4, 20, 24] hK4).mono
      subset_rfl subset_rfl (by norm_num [shiftSumCost])
  have hCTsrc : wordBits CT ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM) := by
    rw [hCT]
    exact wordBits_append_subset (wordBits_append_subset
      (fun _ h => Or.inr (Or.inl (Or.inr h)))
      ((wordBits_extractLsb'_subset 37 21 hc hBL).trans Set.subset_union_left))
      (fun _ h => Or.inr (Or.inr h))
  have c5 := synthesis_step c4 e5 (Set.union_subset hCTsrc (fun f hf => Or.inl (hc hf)))
  -- The top of the second product, `P2[31..64) + WZ`: 165 gates.
  have e6 : Synthesis gf2Interp
      (wordBits (fun x => (P2 x).extractLsb' 31 33) ∪ wordBits WZ ∪ {fun _ => false})
      (wordBits DT) 165 := by
    refine (synth_adc (fun x => (P2 x).extractLsb' 31 33) WZ fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hDT]
  have c6 := synthesis_step c5 e6 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact (wordBits_extractLsb'_subset 31 33 hc hP2).trans Set.subset_union_left
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)
  -- The final xorshift `d ^^^ (d >>> 31)`: 64 gates.
  have hcU : constBits n ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) :=
    fun _ h => Or.inl (hc h)
  have hDsrc : wordBits D ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    rw [hD]
    exact wordBits_append_subset (fun _ h => Or.inr (Or.inr h))
      ((wordBits_extractLsb'_subset 0 31 hc hP2).trans Set.subset_union_left)
  have c7 := synthesis_step c6 (synth_xorWord D fun x => D x >>> 31)
    (Set.union_subset hDsrc (wordBits_ushiftRight_subset 31 hcU hDsrc))
  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hD hDT hWZ hCT hCM hBT hU hAH
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨i, rfl⟩

/--
The first `mix64` of the three tested members, sharing both 64-bit products. With
`a0 = x₀ ^^^ (x₀ >>> 30)`, the shared words are `bLow = (0 ++ a0[0..58)) * kMix1` and
`P2 = (0 ++ (bLow ^^^ bLow >>> 27)[0..31)) * kMix2`; `synth_lo1` finishes each member.
-/
public theorem synth_lo3 (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600 := by
  -- `kMix1` and `kMix2` as signed shift-sums.
  have hK1 : shiftSum (1#64) 0 [11, 16, 18, 24, 29, 32, 43, 46] -
      shiftSum (1#64) 3 [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] = kMix1 := by decide
  have hK2 : shiftSum (1#64) 9 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] -
      shiftSum (1#64) 0 [2, 4, 20, 24, 32, 34, 38, 54] = kMix2 := by decide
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
  have hc : constBits n ⊆ wordBits X0 ∪ constBits n := Set.subset_union_right
  have hX0 : wordBits X0 ⊆ wordBits X0 ∪ constBits n := Set.subset_union_left
  -- `a0 = x₀ ^^^ (x₀ >>> 30)`: 64 gates.
  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset hX0 (wordBits_ushiftRight_subset 30 hc hX0)) subset_rfl le_rfl
  -- `bLow = (0 ++ a0[0..58)) * kMix1`: 3664 gates.
  have hM1src : wordBits M1 ⊆ wordBits A0 ∪ constBits n := by
    rw [hM1]
    exact wordBits_append_subset (wordBits_const_subset _ Set.subset_union_right)
      (wordBits_extractLsb'_subset 0 58 Set.subset_union_right Set.subset_union_left)
  have m1 := synth_mulConst M1 kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
    [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] hK1
  rw [← hBLow] at m1
  have c2 := synthesis_step c1 m1 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM1src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  -- `bLow ^^^ (bLow >>> 27)`: 64 gates.
  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := synthesis_step c2 x3 (fun f hf => by
    rcases hf with hf | hf
    · simp only [Set.mem_union, hf, or_true]
    · rcases wordBits_ushiftRight_subset 27 Set.subset_union_right Set.subset_union_left hf
        with h | h <;> simp only [Set.mem_union, h, true_or, or_true])
  -- `P2 = (0 ++ (bLow ^^^ bLow >>> 27)[0..31)) * kMix2`: 3449 gates.
  have hM2src : wordBits M2 ⊆ wordBits CB ∪ constBits n := by
    rw [hM2]
    exact wordBits_append_subset (wordBits_const_subset _ Set.subset_union_right)
      (wordBits_extractLsb'_subset 0 31 Set.subset_union_right Set.subset_union_left)
  have m2 := synth_mulConst M2 kMix2 9 0 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63]
    [2, 4, 20, 24, 32, 34, 38, 54] hK2
  rw [← hP2] at m2
  have c4 := synthesis_step c3 m2 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM2src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])
  -- The three members, 1300 gates each.
  have c5 := synthesis_step c4 (synth_lo1 A0 BLow P2 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c6 := synthesis_step c5 (synth_lo1 A0 BLow P2 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c7 := synthesis_step c6 (synth_lo1 A0 BLow P2 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  refine c7.mono subset_rfl ?_ (by norm_num [shiftSumCost])
  subst hP2 hM2 hCB hBLow hM1 hA0
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · refine Or.inl (Or.inl (Or.inr ⟨i, ?_⟩))
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_xor_v0World (X0 x) 1)).symm
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_xor_v0World (X0 x) 2)).symm
  · refine Or.inr ⟨i, ?_⟩
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_xor_v0World (X0 x) 3)).symm
