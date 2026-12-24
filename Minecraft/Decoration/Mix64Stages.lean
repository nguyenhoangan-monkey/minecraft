module

public import Minecraft.Decoration.TwoOfFour
import Mathlib.Tactic.Ring

/-!
# `mix64` of the three tested coset members

The `(1, 0)` unranker tests the members `δ = 1, 2, 3` of a `V₀` coset. Their SplitMix inputs
`x₀ ^^^ v0World δ` differ only in bits 28, 29, 58 and 59. This file rewrites both `mix64`
evaluations of `xSetSeed` so that the expensive 64-bit multiplication by `kMix1` is shared by
the three members, and only a few small words depend on `δ`. These are plain `BitVec`
identities; the circuits that use them are in `V0SharingL` and `V0SharingH`.

The common tool is `mul_append_split`: if a word is `H ++ Lo`, its product with `K` is the
product of `0 ++ Lo` with only the top bits corrected by the short product `H * K`. So a change
confined to the top bits of a multiplicand costs a short multiplication, not a full one.
-/

/--
Multiplying `H ++ Lo` by `K`: the low `s` bits are those of `(0 ++ Lo) * K`, and the high `m`
bits are its high bits plus `H * K`, computed in `m` bits. This holds because
`(H ++ Lo) * K = (0 ++ Lo) * K + (H * K) * 2^s`, and the second term does not touch the low
`s` bits.
-/
theorem mul_append_split {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)) :
    (H ++ Lo) * K =
      (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++
        ((0#m ++ Lo) * K).extractLsb' 0 s := by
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

/-! ## The first `mix64`: `mix64 (x₀ ^^^ v0World δ)` -/

/--
In the first xorshift `y ^^^ (y >>> 30)` of `y = x₀ ^^^ v0World δ`, the flips at bits 28 and
29 cancel against the shifted copies of the flips at 58 and 59. So only the top six bits depend
on `δ`, and they are the shared top six bits XOR `δ`.
-/
theorem xorShr30_xor_v0World (x0 : u64) (δ : BitVec 2) :
    ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
      ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
        (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58 := by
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
      · obtain rfl | rfl : i = 28 ∨ i = 29 := by omega
        · simp
          cases δ[0] <;> cases x0[58] <;> rfl
        · simp
          cases δ[1] <;> cases x0[59] <;> rfl
      · by_cases h34 : 30 + i < 64
        · simp [h28, show ¬ 30 + i < 58 by omega, h34,
            show i - 28 < 64 by omega, show 30 + i - 28 < 64 by omega,
            show 30 + i - 58 < 64 by omega, hδ (i - 28) (by omega),
            hδ (30 + i - 28) (by omega), hδ (30 + i - 58) (by omega)]
        · simp [h28, h34, show i - 28 < 64 by omega, hδ (i - 28) (by omega)]
  · simp only [h58, decide_false, ↓reduceIte]
    simp [show ¬ 30 + i < 64 by omega, show ¬ i < 28 by omega, hδ (i - 28) (by omega),
      hx (30 + i) (by omega),
      show i - 28 < 64 by omega, show i - 58 < 64 by omega, show i - 58 < 6 by omega,
      show 58 + (i - 58) = i by omega]

/--
The second xorshift `b ^^^ (b >>> 27)`, for `b = bTop ++ bLow[0..58)`: its low 31 bits do not
see `bTop`, and its bits 31..63 are an append of `bTop` with pieces of `bLow`.
-/
theorem xorShr27_append_split (bTop : BitVec 6) (bLow : u64) :
    (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
      (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
        (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31 := by
  have hT : ∀ j, 6 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h31 : i < 31
  · simp [h31, show i < 58 by omega, show 27 + i < 58 by omega, show 27 + i < 64 by omega]
  · by_cases h37 : i < 37
    · simp [h31, show i < 58 by omega, show ¬ 27 + i < 58 by omega, show i - 31 < 6 by omega,
        show 27 + i - 58 = i - 31 by omega, show 31 + (i - 31) = i by omega]
    · by_cases h58 : i < 58
      · simp [h31, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
          hT (27 + i - 58) (by omega)]
      · simp [h31, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show ¬ i - 31 - 6 < 21 by omega, show i - 31 - 6 - 21 = i - 58 by omega,
          show i - 58 < 6 by omega, hT (27 + i - 58) (by omega)]

/--
`mix64 (x₀ ^^^ v0World δ)` with every `δ`-independent word named. `bLow` and `P2` are full
64-bit products that do not depend on `δ`; per member only the 6-bit product `bTop`, the 33-bit
product inside `d` and two short additions remain. The proof is `xorShr30_xor_v0World`,
then `mul_append_split` for `kMix1`, `xorShr27_append_split`, and `mul_append_split` for
`kMix2`.
-/
public theorem mix64_xor_v0World (x0 : u64) (δ : BitVec 2) :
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
  simp only [mix64]
  rw [xorShr30_xor_v0World x0 δ, mul_append_split (m := 6) (s := 58) _ _ kMix1,
    xorShr27_append_split, mul_append_split (m := 33) (s := 31) _ _ kMix2]

/-! ## The second `mix64`: `mix64 ((x₀ ^^^ v0World δ) + kGolden)` -/

/--
With `x₀[28..29] = 0`, XOR with `v0World δ` writes `δ` into bits 28..29 and XORs it into
bits 58..59.
-/
theorem xor_v0World_fields (x0 : u64) (δ : BitVec 2) (hpin : x0.extractLsb' 28 2 = 0) :
    x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
      (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
  have h28 : x0[28] = false := by
    simpa using congrArg (fun v : BitVec 2 => v.getLsbD 0) hpin
  have h29 : x0[29] = false := by
    simpa using congrArg (fun v : BitVec 2 => v.getLsbD 1) hpin
  have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases hA : i < 28
  · simp [hA, show i < 58 by omega, show i < 30 by omega]
  · by_cases hB : i < 30
    · obtain rfl | rfl : i = 28 ∨ i = 29 := by omega
      · simp [h28]
      · simp [h29]
    · by_cases hC : i < 58
      · simp [hA, hB, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show 30 + (i - 30) = i by omega, show i - 30 < 28 by omega]
      · simp [hA, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show i - 58 < 64 by omega, show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]

/--
**The carry identity.** Add `kGolden` to `H6 ++ M ++ δ ++ L` with `δ ≠ 0`. Bits 28..29 of
`kGolden` are `1, 1`, so `δ + 3 ≥ 4` always carries into bit 30. Hence the sum agrees, on bits
`0..27` and `30..57`, with the single 59-bit sum `S` that has `δ` replaced by `1`. Bits 28..29
are `S[28..29] + (δ - 1)`, with no further carry, and the top six bits are a 6-bit addition with
carry-in `S[58]`. The proof splits both sums into 28-bit limbs with named carries and closes the
arithmetic with `omega`.
-/
theorem kGolden_carry (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (S : BitVec 59)
    (hδ : δ ≠ 0) (hS : S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59) :
    (H6 ++ (M ++ (δ ++ L))) + kGolden =
      ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  have happ : ∀ {a b : ℕ} (x : BitVec a) (y : BitVec b),
      (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    intro a b x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  -- `kGolden = 39·2^58 + 148760293·2^30 + 3·2^28 + 256539669`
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
  -- Name the carry `c0` out of the low limb and the carry `s58` into bit 58 of `S`.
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

/-- The carry identity, stated for the SplitMix input `x₀ ^^^ v0World δ` itself. -/
theorem xor_v0World_add_kGolden (x0 : u64) (δ : BitVec 2) (S : BitVec 59)
    (hpin : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
      (kGolden.setWidth 58).setWidth 59) :
    (x0 ^^^ v0World δ) + kGolden =
      (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  rw [xor_v0World_fields x0 δ hpin]
  exact kGolden_carry _ _ _ δ S hδ hS

/--
The xorshift `X ^^^ (X >>> 30)` of such a sum splits into a shared part, living on bits
`[0, 28) ∪ [34, 58)`, plus a `δ`-dependent 36-bit word placed at bit 28. The two parts have
disjoint supports, so their XOR is a sum.
-/
theorem xorShr30_split (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6) :
    (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
        ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
      (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
        ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<<
          28) := by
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
      · obtain rfl | rfl : i = 28 ∨ i = 29 := by omega
        all_goals simp
      · by_cases hC : i < 34
        · obtain rfl | rfl | rfl | rfl : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
          all_goals simp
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

/--
Adding a word that is shifted up by `s` leaves the low `s` bits alone and adds into the high
`m` bits, without any carry from below.
-/
theorem getLsbD_add_setWidth_shiftLeft {w m s : ℕ} (M : BitVec w) (Y : BitVec m)
    (hsm : s + m = w) (i : ℕ) :
    (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s) := by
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

/-- A word that lives in the top `m` bits only meets the low `m` bits of a multiplier. -/
theorem setWidth_shiftLeft_mul {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w) :
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s := by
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

/--
The first product of the second `mix64`: the shared product `BM` of the shared xorshift part,
with only its top 36 bits corrected by the 36-bit product of the `δ`-dependent part.
-/
theorem xorShr30_mul_kMix1_split (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64)
    (X28 : BitVec 2) (XHi : BitVec 6) (hpin : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
      (kGolden.setWidth 58).setWidth 59)
    (hBM : BM = (0#6 ++ (S.extractLsb' 34 24 ++
      (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1)
    (hX28 : X28 = S.extractLsb' 28 2 + (δ - 1))
    (hXHi : XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
      (BitVec.ofBool (S.getLsbD 58)).setWidth 6) :
    (((x0 ^^^ v0World δ) + kGolden) ^^^ (((x0 ^^^ v0World δ) + kGolden) >>> 30)) * kMix1 =
      (BM.extractLsb' 28 36 +
          (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
        BM.extractLsb' 0 28 := by
  rw [xor_v0World_add_kGolden x0 δ S hpin hδ hS, ← hX28, ← hXHi, xorShr30_split S X28 XHi,
    BitVec.add_mul, ← hBM, setWidth_shiftLeft_mul _ _ (show 28 + 36 = 64 from rfl)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_add_setWidth_shiftLeft BM _ (show 28 + 36 = 64 from rfl) i, BitVec.getLsbD_append]
  by_cases h : i < 28 <;> simp [h]

/--
`mix64 ((x₀ ^^^ v0World δ) + kGolden)` for `x₀[28..29] = 0` and `δ ≠ 0`: the last two rounds
applied to the word whose low 28 bits are shared (`BM`) and whose top 36 bits are `BM`'s plus a
36-bit product that depends on `δ`.
-/
public theorem mix64_xor_v0World_add_kGolden (x0 : u64) (δ : BitVec 2) (S : BitVec 59)
    (BM : u64) (X28 : BitVec 2) (XHi : BitVec 6) (hpin : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
      (kGolden.setWidth 58).setWidth 59)
    (hBM : BM = (0#6 ++ (S.extractLsb' 34 24 ++
      (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1)
    (hX28 : X28 = S.extractLsb' 28 2 + (δ - 1))
    (hXHi : XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
      (BitVec.ofBool (S.getLsbD 58)).setWidth 6) :
    mix64 ((x0 ^^^ v0World δ) + kGolden) =
      (fun b : u64 => (b ^^^ (b >>> 27)) * kMix2 ^^^ ((b ^^^ (b >>> 27)) * kMix2) >>> 31)
        ((BM.extractLsb' 28 36 +
            (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
          BM.extractLsb' 0 28) := by
  rw [← xorShr30_mul_kMix1_split x0 δ S BM X28 XHi hpin hδ hS hBM hX28 hXHi]
  rfl
