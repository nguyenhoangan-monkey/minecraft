module

public import Minecraft.Decoration.TwoOfFour
public import Minecraft.Decoration.WordCircuitCore
import Minecraft.Decoration.Mix64Stages
import Minecraft.Decoration.WordCircuitMul

/-!
# Shared circuit for the second `mix64` of three coset members

`synth_hi3` computes `mix64 ((x₀ ^^^ v0World δ) + kGolden)` for `δ = 1, 2, 3` in at most
21,900 gates, when the coset representative pins `x₀[28..29] = 0`. The carry identity
(`kGolden_carry`) shows that the three sums agree with one shared 59-bit sum `S` except on bits
28..29 and 58..63. So the first product by `kMix1` is shared too (`BM`, about 4,000 gates with
`S`), and each member pays a 36-bit correction plus the last two `mix64` rounds (`synth_hi1`,
at most 4,990 gates).
-/

open Cslib.Circuits

variable {n : ℕ}

/-- The last two rounds of `mix64`, from the first product `b`: 3,577 gates. -/
theorem synth_mixTail (B : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) 3577 := by
  have hc : constBits n ⊆ wordBits B ∪ constBits n := Set.subset_union_right
  have hb : wordBits B ⊆ wordBits B ∪ constBits n := Set.subset_union_left
  have g1 : Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => B x ^^^ (B x >>> 27)) 64 :=
    (synth_xorWord B (fun x => B x >>> 27)).mono
      (Set.union_subset hb (wordBits_ushiftRight_subset 27 hc hb)) subset_rfl le_rfl
  have g2 : Synthesis gf2Interp (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2) 3449 :=
    (synth_mulConst (fun x => B x ^^^ (B x >>> 27)) kMix2 9 0
      [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] [2, 4, 20, 24, 32, 34, 38, 54]
      (by decide)).mono subset_rfl subset_rfl (by norm_num [shiftSumCost])
  have c2 := synthesis_step g1 g2
    (Set.union_subset (fun f hf => Or.inr hf) (hc.trans Set.subset_union_left))
  have hD : wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2) ⊆
      wordBits B ∪ constBits n ∪ (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪
        wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2)) :=
    fun f hf => Or.inr (Or.inr hf)
  have c3 := synthesis_step c2 (synth_xorWord (fun x => (B x ^^^ (B x >>> 27)) * kMix2)
    (fun x => ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31))
    (Set.union_subset hD (wordBits_ushiftRight_subset 31 (hc.trans Set.subset_union_left) hD))
  exact c3.mono subset_rfl Set.subset_union_right (by norm_num)

/--
One member `δ ≠ 0` of the second `mix64`, given the shared sum `S` and the shared product `BM`.
The member's own words are the two bits `X28 = S[28..29] + (δ - 1)`, the top six bits `XHi`
(a 6-bit addition with carry-in `S[58]`), the 36-bit correction `wz` of the first product, its
sum `BTop` with the top of `BM`, and then the last two rounds.
-/
theorem synth_hi1 (X0 : (Fin n → Bool) → u64) (S : (Fin n → Bool) → BitVec 59)
    (BM : (Fin n → Bool) → u64) (δ : BitVec 2) (hδ : δ ≠ 0)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0)
    (hS : ∀ x, S x = ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 +
      (kGolden.setWidth 58).setWidth 59)
    (hBM : ∀ x, BM x = (0#6 ++ ((S x).extractLsb' 34 24 ++
      (0#6 ++ ((S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28)))) * kMix1) :
    Synthesis gf2Interp (wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n)
      (wordBits fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden)) 4990 := by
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
  -- The last two rounds applied to `B` are the target, by the carry identity.
  have hfun : (fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^ ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)
      = fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden) := by
    funext x
    have hX28x : X28 x = (S x).extractLsb' 28 2 + (δ - 1) := by
      subst hX28
      rfl
    have hXHix : XHi x = ((X0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
        (BitVec.ofBool ((S x).getLsbD 58)).setWidth 6 := by
      subst hXHi hxh
      rfl
    rw [mix64_xor_v0World_add_kGolden (X0 x) δ (S x) (BM x) (X28 x) (XHi x) (hpin x) hδ (hS x)
      (hBM x) hX28x hXHix]
    subst hB hBTop hwz hz hAMid
    rfl
  -- The member's gadgets, each from its own sources.
  have g1 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 28 2) ∪
      wordBits (fun _ : Fin n → Bool => δ - 1) ∪ constBits n) (wordBits X28) 10 := by
    rw [hX28]
    exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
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
    exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
  have g7 := synth_mixTail B
  rw [hfun] at g7
  -- Chain the gadgets.
  have hcS : constBits n ⊆ wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n :=
    Set.subset_union_right
  have hX0S : wordBits X0 ⊆ wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n :=
    fun _ hf => Or.inl (Or.inl (Or.inl hf))
  have hSS : wordBits S ⊆ wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n :=
    fun _ hf => Or.inl (Or.inl (Or.inr hf))
  have hBMS : wordBits BM ⊆ wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n :=
    fun _ hf => Or.inl (Or.inr hf)
  generalize wordBits X0 ∪ wordBits S ∪ wordBits BM ∪ constBits n = Src
    at hcS hX0S hSS hBMS ⊢
  have up : ∀ {T A : Set ((Fin n → Bool) → Bool)}, A ⊆ Src → A ⊆ Src ∪ T :=
    fun h => h.trans Set.subset_union_left
  have c1 : Synthesis gf2Interp Src (wordBits X28) 10 :=
    g1.mono (Set.union_subset (Set.union_subset (wordBits_extractLsb'_subset 28 2 hcS hSS)
      (wordBits_const_subset _ hcS)) hcS) subset_rfl le_rfl
  have c2 := synthesis_step c1 g2
    (Set.union_subset (wordBits_extractLsb'_subset 58 6 (up hcS) (up hX0S)) (up hcS))
  have c3 := synthesis_step c2 g3 (Set.union_subset (Set.union_subset
    (fun f hf => by simp only [Set.mem_union, hf, or_true])
    (wordBits_const_subset _ (up hcS)))
    (Set.singleton_subset_iff.mpr (up hSS ⟨⟨58, by norm_num⟩, rfl⟩)))
  have c4 := synthesis_step c3 g4 (Set.union_subset
    (wordBits_append_subset (wordBits_extractLsb'_subset 30 4 (up hcS) (up hSS))
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
    (fun f hf => by simp only [Set.mem_union, hf, or_true]))
  have hzU : wordBits z ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid) := by
    rw [hz]
    exact wordBits_append_subset (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])
      (wordBits_append_subset (wordBits_const_subset _ (up hcS))
        (fun f hf => by simp only [Set.mem_union, hf, or_true]))
  have c5 := synthesis_step c4 g5 (Set.union_subset hzU (up hcS))
  have c6 := synthesis_step c5 g6 (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 28 36 (up hcS) (up hBMS))
    (fun f hf => by simp only [Set.mem_union, hf, or_true])) (up hcS))
  have hBU : wordBits B ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid ∪
      wordBits wz ∪ wordBits BTop) := by
    rw [hB]
    exact wordBits_append_subset (fun f hf => by simp only [Set.mem_union, hf, or_true])
      (wordBits_extractLsb'_subset 0 28 (up hcS) (up hBMS))
  have c7 := synthesis_step c6 g7 (Set.union_subset hBU (up hcS))
  exact c7.mono subset_rfl Set.subset_union_right (by norm_num)

/--
The second `mix64` of the three tested members. The shared words are the 59-bit sum
`S = (x₀[30..58) ++ 1 ++ x₀[0..28)) + kGolden[0..58)` and the product `BM` of its xorshift
with `kMix1`; then `synth_hi1` finishes each member.
-/
public theorem synth_hi3 (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900 := by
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
  have up : ∀ {T A : Set ((Fin n → Bool) → Bool)},
      A ⊆ wordBits X0 ∪ constBits n → A ⊆ wordBits X0 ∪ constBits n ∪ T :=
    fun h => h.trans Set.subset_union_left
  -- The shared sum `S`: 295 gates.
  have sS : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits S) 295 := by
    have hA1U : wordBits A1 ⊆ wordBits X0 ∪ constBits n := by
      rw [hA1]
      exact wordBits_setWidth_subset 59 hc0 (wordBits_append_subset
        (wordBits_extractLsb'_subset 30 28 hc0 hX0) (wordBits_append_subset
          (wordBits_const_subset _ hc0) (wordBits_extractLsb'_subset 0 28 hc0 hX0)))
    rw [hS]
    exact (synth_addWord A1 (fun _ => (kGolden.setWidth 58).setWidth 59)).mono
      (Set.union_subset (Set.union_subset hA1U (wordBits_const_subset _ hc0)) hc0) subset_rfl
      (by norm_num)
  -- The shared xorshift piece `S[0..28) ^^^ S[30..58)`: 28 gates.
  have gPlo : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 0 28) ∪
      wordBits (fun x => (S x).extractLsb' 30 28)) (wordBits Plo) 28 := by
    rw [hPlo]
    exact synth_xorWord _ _
  have sPlo := synthesis_step sS gPlo
    (Set.union_subset (wordBits_extractLsb'_subset 0 28 (up hc0) Set.subset_union_right)
      (wordBits_extractLsb'_subset 30 28 (up hc0) Set.subset_union_right))
  -- The shared product `BM`: 3664 gates.
  have gBM : Synthesis gf2Interp (wordBits P ∪ constBits n) (wordBits BM) 3664 := by
    rw [hBM]
    exact (synth_mulConst P kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
      [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] (by decide)).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have hPU : wordBits P ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := by
    have hcU : constBits n ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := up hc0
    rw [hP]
    exact wordBits_append_subset (wordBits_const_subset _ hcU) (wordBits_append_subset
      (wordBits_extractLsb'_subset 34 24 hcU (fun f hf => Or.inr (Or.inl hf)))
      (wordBits_append_subset (wordBits_const_subset _ hcU) (fun f hf => Or.inr (Or.inr hf))))
  have sh := synthesis_step sPlo gBM (Set.union_subset hPU (up hc0))
  -- The three members, 4990 gates each.
  have hSx : ∀ x, S x = ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 +
      (kGolden.setWidth 58).setWidth 59 := by
    subst hS hA1
    exact fun _ => rfl
  have hBMx : ∀ x, BM x = (0#6 ++ ((S x).extractLsb' 34 24 ++
      (0#6 ++ ((S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28)))) * kMix1 := by
    subst hBM hP hPlo
    exact fun _ => rfl
  have member : ∀ δ : BitVec 2, δ ≠ 0 →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM))
        (wordBits fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden)) 4990 := fun δ hδ =>
    (synth_hi1 X0 S BM δ hδ hpin hSx hBMx).mono (by
      rintro f (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)) subset_rfl le_rfl
  have hall := Synthesis.comp sh
    (((member 1 (by decide)).union (member 2 (by decide))).union (member 3 (by decide)))
  exact hall.mono subset_rfl Set.subset_union_right (by norm_num)
