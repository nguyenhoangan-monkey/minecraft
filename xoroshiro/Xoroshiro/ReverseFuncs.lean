import Std.Tactic.BVDecide

import Xoroshiro.WorldToDecoration

open BitVec

-- # hypothesis, ideally hint should be 0
def InverseActuallyWorks {α : Type} (hint : XoroshiroState → α)
    (recover : α → Word → Word → XoroshiroState) : Prop :=
  ∀ s, recover (hint s) («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 = s

-- # 45-bit + 2^8 search inverter
namespace TreeSearch45

def recoverHi (out lo : Word) : Word := rotl (out - lo) 47 - lo

def stateOfLo (out lo : Word) : XoroshiroState where
  lo := lo
  hi := recoverHi out lo

def applyXorShift (x : Word) : Word := x ^^^ (x <<< 21)

/-- Candidate `lo` from `out1`, `out2`, bits `0..44`, and a guess of bits `45..52`. -/
def loFromMid (out1 out2 : Word) (low45 : BitVec 45) (mid8 : BitVec 8) : Word :=
  let lo53   := low45.zeroExtend 64 ||| (mid8.zeroExtend 64 <<< 45)
  let d53    := out1 - lo53
  let hi36   := recoverHi out1 lo53
  let t36    := hi36 ^^^ lo53
  let lo2_28 := rotl lo53 49 ^^^ applyXorShift t36
  let hi2_11 := recoverHi out2 lo2_28
  let t36_47 := (extractLsb' 0 11 hi2_11).zeroExtend 64 <<< 36
  let hi47   := (hi36 &&& 0xfffffffff#64) ||| (t36_47 ^^^ (lo53 &&& 0x7ff000000000#64))
  let r47    := hi47 + lo53
  let d_hi11 := (extractLsb' 36 11 r47).zeroExtend 64 <<< 53
  let d_full := (d53 &&& 0x1fffffffffffff#64) ||| d_hi11
  out1 - d_full

def checkLo (out1 out2 lo : Word) : Bool :=
  («Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi).2 == out2

def isValidLo (out1 out2 : Word) (low45 : BitVec 45) (lo : Word) : Bool :=
  (extractLsb' 0 45 lo == low45) && checkLo out1 out2 lo

def searchLo (out1 out2 : Word) (low45 : BitVec 45) : Option Word :=
  (List.range 256).findSome? fun n =>
    let cand := loFromMid out1 out2 low45 (BitVec.ofNat 8 n)
    if isValidLo out1 out2 low45 cand then some cand else none

def recover (out1 out2 : Word) (low45 : BitVec 45) : XoroshiroState :=
  let lo := (searchLo out1 out2 low45).getD (loFromMid out1 out2 low45 0)
  stateOfLo out1 lo


namespace BitProof

theorem recoverHi_spec (lo hi : Word) :
    recoverHi (rotl (lo + hi) 17 + lo) lo = hi := by
  unfold recoverHi rotl; bv_decide

theorem recoverHi_fst (s : XoroshiroState) :
    recoverHi («Xoroshiro128++» s.lo s.hi).1 s.lo = s.hi := by
  dsimp only [«Xoroshiro128++»]
  exact recoverHi_spec s.lo s.hi

theorem stateOfLo_self (s : XoroshiroState) :
    stateOfLo («Xoroshiro128++» s.lo s.hi).1 s.lo = s := by
  rcases s with ⟨lo, hi⟩
  unfold stateOfLo
  exact congrArg (XoroshiroState.mk lo) (recoverHi_fst ⟨lo, hi⟩)

theorem checkLo_self (s : XoroshiroState) :
    checkLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 s.lo = true := by
  simp [checkLo, stateOfLo_self]

theorem o1_recoverHi (out lo : Word) :
    rotl (lo + (rotl (out - lo) 47 - lo)) 17 + lo = out := by
  unfold rotl; bv_decide

theorem xoroshiro128_of_checkLo {out1 out2 lo : Word} (hm : checkLo out1 out2 lo = true) :
    «Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi = (out1, out2) := by
  refine Prod.ext ?_ (by simpa [checkLo, beq_iff_eq] using hm)
  dsimp only [«Xoroshiro128++», stateOfLo, recoverHi]
  exact o1_recoverHi out1 lo

/-- When `mid8` matches `lo[45:53]`, `loFromMid` reconstructs `s.lo` exactly. -/
theorem loFromMid_self (s : XoroshiroState) :
    loFromMid («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  simp only [loFromMid, «Xoroshiro128++», rotl, recoverHi, applyXorShift]
  bv_decide

/-- Given `out1` and `lo[0:45]`, `out2` uniquely determines the remaining 19 bits of `lo`. -/
theorem lo_eq_of_o2
    (o lo₁ lo₂ : Word)
    (hl : extractLsb' 0 45 lo₁ = extractLsb' 0 45 lo₂)
    (h2 : («Xoroshiro128++» lo₁ (recoverHi o lo₁)).2 =
          («Xoroshiro128++» lo₂ (recoverHi o lo₂)).2) :
    lo₁ = lo₂ := by
  unfold «Xoroshiro128++» recoverHi rotl at h2
  bv_decide

/-- Two states with identical outputs and low 45 bits of `lo` must be equal. -/
theorem eq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : «Xoroshiro128++» s₁.lo s₁.hi = «Xoroshiro128++» s₂.lo s₂.hi)
    (hl : extractLsb' 0 45 s₁.lo = extractLsb' 0 45 s₂.lo) :
    s₁ = s₂ := by
  have hlo : s₁.lo = s₂.lo := by
    apply lo_eq_of_o2 («Xoroshiro128++» s₂.lo s₂.hi).1 s₁.lo s₂.lo hl
    rw [← congrArg Prod.fst hstep, recoverHi_fst s₁, congrArg Prod.fst hstep, recoverHi_fst s₂]
    exact congrArg Prod.snd hstep
  have hhi : s₁.hi = s₂.hi := by
    rw [← recoverHi_fst s₁, ← recoverHi_fst s₂, hstep, hlo]
  cases s₁; cases s₂; simp_all

theorem searchLo_eq (s : XoroshiroState) :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = some s.lo := by
  generalize hsearch :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = res
  cases res with
  | some cand =>
    rw [searchLo] at hsearch
    obtain ⟨n, -, hcand⟩ := List.exists_of_findSome?_eq_some hsearch
    dsimp only at hcand
    split at hcand
    · next hvalid =>
      injection hcand with hcand_eq
      subst hcand_eq
      simp only [isValidLo, Bool.and_eq_true, beq_iff_eq] at hvalid
      have heq := eq_of_low45 (stateOfLo («Xoroshiro128++» s.lo s.hi).1 _) s
        (xoroshiro128_of_checkLo hvalid.2) hvalid.1
      exact congrArg (some ·.lo) heq
    · cases hcand
  | none =>
    rw [searchLo, List.findSome?_eq_none_iff] at hsearch
    have hlt : (extractLsb' 45 8 s.lo).toNat < 256 := (extractLsb' 45 8 s.lo).isLt
    have hmem := hsearch (extractLsb' 45 8 s.lo).toNat (List.mem_range.2 hlt)
    have hbv : BitVec.ofNat 8 (extractLsb' 45 8 s.lo).toNat = extractLsb' 45 8 s.lo := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp only at hmem
    rw [hbv, loFromMid_self] at hmem
    simp only [isValidLo, checkLo_self, beq_self_eq_true, Bool.and_self] at hmem
    cases hmem

-- **I gave it a 45 bits hint, combining with 2^8 operations, this is 53 bits**
theorem recover_self :
    InverseActuallyWorks (fun s => extractLsb' 0 45 s.lo)
      (fun low45 out1 out2 => recover out1 out2 low45) := by
  intro s
  dsimp only [InverseActuallyWorks, recover]
  rw [searchLo_eq]
  exact stateOfLo_self s

end BitProof


namespace GroupProof
/-!
# Algebraic Setting

Let `W` (`Word`) be the set of 64-bit words, carrying two incompatible group structures:
* The cyclic additive group `A = (ℤ / 2^64 ℤ, +)`, representing modular addition with carry.
* The elementary abelian 2-group `V = (𝔽_2^64, ⊕)`, representing bitwise XOR.

Let `R = ⟨rotl_1⟩ ≅ (ℤ / 64 ℤ, +)` be the cyclic group of left bit-rotations acting as
group automorphisms on `V`, and let `S = V × V` (`XoroshiroState`) be the state space of
pairs `(lo, hi)`. For every `k ≤ 64`, define the subgroup `H_k = 2^k A ≤ A` (words whose
low `k` bits are zero) and the low-`k`-bit projection `π_k : W → W / H_k` (`extractLsb' 0 k`).
The subgroup tower `H_53 ≤ H_45 ≤ A` has index `[H_45 : H_53] = 2^8 = 256`.
-/


theorem rotation_group_inversion (x : Word) (a b : Nat) (h : (a + b) % 64 = 0) :
    rotl (rotl x a) b = x := by
  /-
  For any word `x ∈ W` and integers `a, b` satisfying `a + b ≡ 0 (mod 64)`, applying
  `rotl_b` after `rotl_a` returns `x`.

  Proof idea: The map `r ↦ rotl_r` is a group homomorphism from `(ℤ / 64 ℤ, +)` into
  `Aut(V)`. Composing `rotl_a` and `rotl_b` gives `rotl_{(a + b) mod 64} = rotl_0`,
  which is the identity automorphism on `V`.
  -/
  sorry

theorem first_output_scrambler_left_inv (lo hi : Word) :
    recoverHi (rotl (lo + hi) 17 + lo) lo = hi := by
  /-
  For any `lo, hi ∈ W`, applying `recoverHi` to the first output `rotl_17(lo + hi) + lo`
  and `lo` recovers `hi`.

  Proof idea: For fixed `lo`, the map `hi ↦ rotl_17(lo + hi) + lo` is the composition of
  three bijections: translation by `+lo` in `A`, the automorphism `rotl_17 ∈ R`, and
  translation by `+lo` in `A`. Applying the inverse operations in reverse order—translating
  by `-lo` in `A`, applying `rotl_47 = rotl_17⁻¹` (by `rotation_group_inversion`, since
  `17 + 47 ≡ 0 (mod 64)`), and translating by `-lo` in `A`—cancels each step by the group
  inverse laws of `A` and `R`, leaving `hi`.
  -/
  sorry

theorem first_output_scrambler_right_inv (out lo : Word) :
    rotl (lo + recoverHi out lo) 17 + lo = out := by
  /-
  For any `out, lo ∈ W`, feeding `(lo, recoverHi out lo)` into the first-output scrambler
  returns `out`.

  Proof idea: Adding `lo` in `A` cancels the outer `-lo` of `recoverHi`, leaving
  `rotl_47(out - lo)`. Applying `rotl_17` cancels `rotl_47` by `rotation_group_inversion`,
  leaving `out - lo`. Adding `lo` in `A` restores `out`.
  -/
  sorry

theorem first_output_fiber_param (s : XoroshiroState) :
    stateOfLo («Xoroshiro128++» s.lo s.hi).1 s.lo = s ∧
    checkLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 s.lo = true := by
  /-
  For any state `s = (lo, hi) ∈ S` with output pair `(out1, out2)`:
  1. `stateOfLo out1 s.lo` equals `s`.
  2. `checkLo out1 out2 s.lo` evaluates to `true`.

  Proof idea: By the left and right inverse theorems, for any fixed `out1 ∈ W`, the map
  `lo ↦ stateOfLo out1 lo` is a bijection from `W` onto the fiber `o1⁻¹(out1) ⊂ S`. Since
  `s` lies in `o1⁻¹(out1)` with first coordinate `s.lo`, left-invertibility forces its
  second coordinate to be `recoverHi out1 s.lo`, proving (1). Substituting (1) into
  `checkLo` immediately yields equality with `out2`, proving (2).
  -/
  sorry

theorem fiber_validator_sound {out1 out2 lo : Word} (hm : checkLo out1 out2 lo = true) :
    «Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi = (out1, out2) := by
  /-
  For any `out1, out2, lo ∈ W`, if `checkLo out1 out2 lo` holds, then running the generator
  on `stateOfLo out1 lo` produces the exact output pair `(out1, out2)`.

  Proof idea: The first output equals `out1` unconditionally by
  `first_output_scrambler_right_inv` (the state lies in the fiber `o1⁻¹(out1)`). The
  second output equals `out2` directly by the assumption `hm`.
  -/
  sorry

theorem simultaneous_coset_homomorphism (k s : Nat) (x y : Word) :
    extractLsb' 0 k (x + y) = extractLsb' 0 k x + extractLsb' 0 k y ∧
    extractLsb' 0 k (x - y) = extractLsb' 0 k x - extractLsb' 0 k y ∧
    extractLsb' 0 k (x ^^^ y) = extractLsb' 0 k x ^^^ extractLsb' 0 k y ∧
    extractLsb' 0 k (x <<< s) = (extractLsb' 0 k x) <<< s := by
  /-
  For every `k ≤ 64`, the truncation map `π_k` (`extractLsb' 0 k`) is a surjective group
  homomorphism of both `A ↠ ℤ / 2^k ℤ` and `V ↠ 𝔽_2^k`, and it commutes with left
  bit-shifts on `V`.

  Proof idea: Carry propagation in `A` flows strictly from lower bit indices to higher bit
  indices, so reducing modulo `2^k` respects addition and subtraction in `A` with kernel
  `H_k = 2^k A`. Bitwise XOR in `V` is coordinatewise, so restricting to the first `k`
  coordinates is a linear projection with the same kernel set. Left shifting moves bits
  strictly upward, so the low `k` bits of a shifted word depend only on the low `k` bits
  of the input.
  -/
  sorry

theorem exact_reconstruction_from_H53_coset (s : XoroshiroState) :
    loFromMid («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  /-
  For any state `s ∈ S` with outputs `(out1, out2)`, supplying the coset representatives
  `low45` (bits `0..44` of `s.lo`) and `mid8` (bits `45..52` of `s.lo`) to `loFromMid`
  reconstructs `s.lo` exactly.

  Proof idea: Combining `low45` and `mid8` specifies `π_53(s.lo)`, the coset of `s.lo` in
  `A / H_53`. Tracking cosets via `simultaneous_coset_homomorphism` and cyclic index shifts
  under `R`:
  1. `d = out1 - s.lo` is determined in `A / H_53` (bits `0..52`).
  2. `rotl_47 ∈ R` shifts bits `17..52` of `d` onto bits `0..35`; subtracting `s.lo` in
     `A / H_36` recovers `π_36(s.hi)`, and XORing in `V` recovers `π_36(t)` for `t = hi ⊕ lo`.
  3. Under the `𝔽_2`-linear transition `lo2 = rotl_49(s.lo) ⊕ (I + σ^21)(t)`, the shifted
     windows determine `π_28(lo2)`.
  4. Applying `recoverHi` to `(out2, lo2)` in `A / H_28` and shifting by `rotl_47 ∈ R`
     determines `π_11(hi2)`.
  5. Since `hi2 = rotl_28(t)` and `36 + 28 ≡ 0 (mod 64)`, bits `0..10` of `hi2` equal bits
     `36..46` of `t`. Splicing them into `t` and XORing with `s.lo` extends `s.hi` to
     `π_47(s.hi)`.
  6. Adding `s.lo` in `A / H_47` determines `r = s.hi + s.lo = rotl_47(d)` through bit `46`.
     Because `53 + 47 ≡ 36 (mod 64)`, bits `36..46` of `r` give bits `53..63` of `d`.
  Reassembling `π_53(d)` with bits `53..63` recovers `d ∈ A`, and `out1 - d` recovers `s.lo`.
  -/
  sorry

theorem injectivity_on_H45_coset_fiber
    (out1 lo₁ lo₂ : Word)
    (hl : extractLsb' 0 45 lo₁ = extractLsb' 0 45 lo₂)
    (h2 : («Xoroshiro128++» lo₁ (recoverHi out1 lo₁)).2 =
          («Xoroshiro128++» lo₂ (recoverHi out1 lo₂)).2) :
    lo₁ = lo₂ := by
  /-
  For any fixed first output `out1 ∈ W`, let `C ∈ A / H_45` be a single coset of `H_45`
  (all words sharing the same low 45 bits). Then the restricted second-output map
  `f : C → W`, `lo ↦ o2(stateOfLo out1 lo)`, is injective.

  Proof idea: Because `lo₁ - lo₂ ∈ H_45`, both words agree in `A / H_45` and determine
  identical low-bit cosets through the first-output fiber bijection and linear transition.
  Any nonzero difference in the upper 19 bits propagates non-trivially across the
  non-commuting composition of the `𝔽_2`-linear step and the modular addition scrambler of
  `o2`, preventing collisions on the `2^19`-element coset `C`. Hence `lo₁ = lo₂`.
  -/
  sorry

theorem global_injectivity_of_observation_map
    (s₁ s₂ : XoroshiroState)
    (hstep : «Xoroshiro128++» s₁.lo s₁.hi = «Xoroshiro128++» s₂.lo s₂.hi)
    (hl : extractLsb' 0 45 s₁.lo = extractLsb' 0 45 s₂.lo) :
    s₁ = s₂ := by
  /-
  The joint observation map `Φ : S → W × W × (A / H_45)`,
  `Φ(s) = (o1(s), o2(s), π_45(s.lo))`, is injective on the entire state space `S`.

  Proof idea: Equality of first outputs places `s₁` and `s₂` in the same fiber
  `o1⁻¹(out1)`, parameterized by `stateOfLo out1` (`first_output_fiber_param`). Equality
  of `π_45` places `s₁.lo` and `s₂.lo` in the same coset `C ∈ A / H_45`, and equality of
  second outputs forces `s₁.lo = s₂.lo` by `injectivity_on_H45_coset_fiber`. Applying the
  fiber bijection `stateOfLo out1` then forces `s₁.hi = s₂.hi`, hence `s₁ = s₂`.
  -/
  sorry

theorem unique_subcoset_search (s : XoroshiroState) :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = some s.lo := by
  /-
  For any state `s ∈ S` with outputs `(out1, out2)` and hint `low45 = π_45(s.lo)`,
  `searchLo out1 out2 low45` terminates and returns `some s.lo`.

  Proof idea: Because `[H_45 : H_53] = 256`, the coset `C = s.lo + H_45` partitions into
  256 sub-cosets of `H_53`, indexed by `mid8 ∈ {0, ..., 255}`.
  * Existence: At the index matching bits `45..52` of `s.lo`, `loFromMid` produces `s.lo`
    (`exact_reconstruction_from_H53_coset`), which matches `low45` and passes `checkLo`
    (`first_output_fiber_param`). Hence the search cannot return `none`.
  * Uniqueness: Any `cand` returned satisfies `isValidLo`, so `π_45(cand) = π_45(s.lo)`
    and `stateOfLo out1 cand` produces `(out1, out2)` (`fiber_validator_sound`). Therefore
    `Φ(stateOfLo out1 cand) = Φ(s)`, and `global_injectivity_of_observation_map` yields
    `cand = s.lo`.
  -/
  sorry

-- Aliases matching `recover_self`
theorem stateOfLo_self (s : XoroshiroState) :
    stateOfLo («Xoroshiro128++» s.lo s.hi).1 s.lo = s :=
  (first_output_fiber_param s).1

theorem searchLo_eq (s : XoroshiroState) :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = some s.lo :=
  unique_subcoset_search s

-- **I gave it a 45 bits hint, combining with 2^8 operations, this is 53 bits**
theorem recover_self :
    InverseActuallyWorks (fun s => extractLsb' 0 45 s.lo)
      (fun low45 out1 out2 => recover out1 out2 low45) := by
  intro s
  dsimp only [InverseActuallyWorks, recover]
  rw [searchLo_eq]
  exact stateOfLo_self s

end GroupProof


end TreeSearch45
