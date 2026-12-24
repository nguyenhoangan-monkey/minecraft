module

public import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Statements
import Minecraft.Decoration.V0SharingH
import Minecraft.Decoration.V0SharingL
import Minecraft.Decoration.WordCircuitNext64

/-!
# A 42,000-gate 2-of-4 unranker at chunk `(1, 0)`

`TwoOfFour` reduces `High59Unranker 1 0` to computing `twoOfFour` from the observation and a
guess (a `V₀` coset and a selector bit), provided `NoV0Triple` holds. This file builds that
circuit and bounds its cost. The circuit

* forms the coset representative's SplitMix input `x₀` from the observation and the guess,
* evaluates both `mix64` rounds of `xSetSeed` for the three tested members `δ = 1, 2, 3`, sharing
  the large multiplications (`synth_lo3`, `synth_hi3`),
* runs the `nextLongJ` consistency test for each member (`synth_matchBit`), and
* picks the member named by the selector bit (`synth_pickOut`).

The stated stage bounds are 2 (constants) + 64 (`x₀`) + 12,600 + 21,900 (the two shared
`mix64` stages) + 59 + 3 · 59 (the expected values) + 3 · 2,150 (the tests) + 80 (the output
stage) = 41,332 gates, within the budget of 42,000.
-/

open Cslib.Circuits

/-! ## The function the circuit computes -/

/-- The SplitMix input `world ^^^ kSilver` of the coset representative. -/
def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver

/-- The consistency test of member `δ`, written through `xSetSeed` and `multHi59`. -/
def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)

/-- `pick` with the three tested marks passed as separate bits. -/
def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t

/-- `twoOfFour` in the form the circuit computes it: three tests, then a selection. -/
def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)

theorem pick_eq_pick3 (p : BitVec 2 → Bool) (t : Bool) : pick p t = pick3 (p 1) (p 2) (p 3) t := by
  unfold pick3 pick
  rw [List.filter_congr (q := fun δ => if δ = 1 then p 1 else if δ = 2 then p 2 else p 3)]
  intro δ hδ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl <;> simp

/-- At `(1, 0)` only the first multiplier `a` of `decorationSeed` survives: `D = 16 * a ^^^ w`. -/
theorem decorationSeed_1_0 (w : u64) :
    decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w := by
  have hmult : ∀ s0 : u64 × u64, (do
          let a := (← nextLongJ) ||| 1
          let b := (← nextLongJ) ||| 1
          return (a, b)).run' s0 =
        ((nextLongJ.run s0).1 ||| 1, (nextLongJ.run (nextLongJ.run s0).2).1 ||| 1) :=
    fun _ => rfl
  unfold decorationSeed
  rw [hmult]
  simp

/--
Bits `1..59` of `nextLongJ ||| 1`, from its two `next64` outputs `r₁` and `r₂`. Bit 0 is the
one forced by `||| 1`, so it is dropped; the sign-extended low half subtracts `r₂[63]` from the
high half.
-/
theorem nextLongJ_extractLsb'_1_59 (r1 r2 : u64) :
    (((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
        ((r2 >>> 32).truncate 32).signExtend 64) ||| 1).extractLsb' 1 59 =
      (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++
        r2.extractLsb' 33 31 := by
  have hor : ∀ J : u64, (J ||| 1).extractLsb' 1 59 = J.extractLsb' 1 59 := by
    intro J
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_or, hi]
  rw [hor]
  apply BitVec.eq_of_toNat_eq
  have h1 := r1.isLt
  have h2 := r2.isLt
  have h63 : (r2.getLsbD 63).toNat = r2.toNat / 2 ^ 63 % 2 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (r2.toNat / 2 ^ 63) with h | h <;> rw [h] <;> rfl
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofBool,
    h63, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  split_ifs <;> simp_all <;> omega

/--
With `B[0] = 1`, the observation test `(B << 4) ^^^ worldOf o x = o` is equivalent to a test on
59 bits: the low five world bits come from `o` itself (bit 4 flipped, matched by `B[0] = 1`),
so only world bits `5..63`, the target `x`, need to be compared.
-/
theorem shiftLeft_xor_worldOf_beq (B o : u64) (x : BitVec 59) (hB0 : B.getLsbD 0 = true) :
    (B <<< 4 ^^^ worldOf o x == o) = (B.extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59) := by
  have hW : ∀ i, i < 64 → (worldOf o x).getLsbD i =
      if i < 5 then (o.getLsbD i ^^ decide (i = 4)) else x.getLsbD (i - 5) := by
    intro i hi
    by_cases h5 : i < 5
    · simp only [h5, ↓reduceIte]
      exact worldOf_getLsbD_low o x h5
    · simp only [h5, ↓reduceIte]
      have h := worldOf_getLsbD_high o x (j := i - 5) (by omega)
      rwa [show 5 + (i - 5) = i by omega] at h

  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun v : u64 => v.getLsbD (5 + j)) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW (5 + j) (by omega),
      show ¬ 5 + j < 5 by omega, show 5 + j < 64 by omega, show ¬ 5 + j < 4 by omega,
      show 5 + j - 4 = 1 + j by omega, show 5 + j - 5 = j by omega, decide_true,
      decide_false, Bool.not_false, Bool.true_and, ite_false] at hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
    rw [← hb]
    generalize B.getLsbD (1 + j) = a
    generalize x.getLsbD j = b
    cases a <;> cases b <;> rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hW i hi, hi, decide_true,
      Bool.true_and]
    by_cases h4 : i < 4
    · simp [h4, show i < 5 by omega, show i ≠ 4 by omega]
    · by_cases h5 : i < 5
      · have hi4 : i = 4 := by omega
        subst hi4
        rw [show B.getLsbD (4 - 4) = true from hB0]
        simp
      · have hb := congrArg (fun v : BitVec 59 => v.getLsbD (i - 5)) h
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, show i - 5 < 59 by omega,
          decide_true, Bool.true_and, show 1 + (i - 5) = i - 4 by omega,
          show 5 + (i - 5) = i by omega] at hb
        simp only [h4, h5, decide_false, Bool.not_false, Bool.true_and, ite_false, hb]
        generalize x.getLsbD (i - 5) = a
        generalize o.getLsbD i = b
        cases a <;> cases b <;> rfl

/--
A candidate `x` is consistent with `o` exactly when `multHi59` of its SplitMix state matches
`x ^^^ o[5..64)`.
-/
theorem consistent_eq_multHi59 (o : u64) (x : BitVec 59) :
    consistent o x =
      (multHi59 (mix64 (worldOf o x ^^^ kSilver)) (mix64 ((worldOf o x ^^^ kSilver) + kGolden))
        == x ^^^ o.extractLsb' 5 59) := by
  have hJrun : ∀ lo hi : u64, (nextLongJ.run (lo, hi)).1 =
      ((((xoroOut lo hi) >>> 32).truncate 32).signExtend 64 <<< 32) +
        (((xoroOut (rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21))
          (rotl (hi ^^^ lo) 28)) >>> 32).truncate 32).signExtend 64 :=
    fun _ _ => rfl
  have h16 : ∀ y : u64, (16 : u64) * y = y <<< 4 := by
    intro y
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    rfl
  rw [consistent, decorationSeed_1_0, h16]
  change (((nextLongJ.run (mix64 (worldOf o x ^^^ kSilver),
      mix64 ((worldOf o x ^^^ kSilver) + kGolden))).1 ||| 1) <<< 4 ^^^ worldOf o x == o) = _
  rw [hJrun, shiftLeft_xor_worldOf_beq _ o x (by simp), nextLongJ_extractLsb'_1_59]
  rfl

/-- The circuit's test for member `δ` is the consistency of that member. -/
theorem matchBit_eq_consistent (o : u64) (c : BitVec 57) (δ : BitVec 2) :
    matchBit o c δ = consistent o (candidate c δ) := by
  rw [consistent_eq_multHi59, worldOf_candidate,
    BitVec.xor_assoc (worldOf o (cosetRep c)) (v0World δ) kSilver,
    BitVec.xor_comm (v0World δ) kSilver, ← BitVec.xor_assoc]
  rfl

theorem fastTwoOfFour_eq (o : u64) (c : BitVec 57) (t : Bool) :
    fastTwoOfFour o c t = twoOfFour o c t := by
  unfold fastTwoOfFour twoOfFour
  rw [pick_eq_pick3]
  simp only [matchBit_eq_consistent]

/-! ## Input wires -/

abbrev nIn : ℕ := 64 + digitWidth [2 ^ 57, 2]

/-- The observation, from input wires `0..63`. -/
def obsOf (x : Fin nIn → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i)

/-- The coset index, from the next 57 input wires. -/
def cosetOf (x : Fin nIn → Bool) : BitVec 57 :=
  BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i)))

/-- The selector bit, from the last input wire. -/
def selOf (x : Fin nIn → Bool) : Bool :=
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))

theorem inputWires_decode (o : u64) (g : Fin [2 ^ 57, 2].prod) :
    obsOf (inputWires [2 ^ 57, 2] o g) = o ∧
      cosetOf (inputWires [2 ^ 57, 2] o g) = guessCoset g ∧
      selOf (inputWires [2 ^ 57, 2] o g) = guessSel g := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [obsOf, BitVec.getLsbD_ofFnLE, hi, dite_true]
    exact inputWires_castAdd [2 ^ 57, 2] o g ⟨i, hi⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [cosetOf, BitVec.getLsbD_ofFnLE, hi, dite_true]
    exact inputWires_guessCoset o g _
  · exact inputWires_guessSel o g _

/-! ## The output stage -/

/--
The output `candidate c (pick3 m₁ m₂ m₃ t)`: 80 gates. By `candidate_getLsbD`, only output bits
23, 24, 53 and 54 depend on the selection, and they are XORs of the two selected coordinate bits
with constants or coset bits. Each coordinate bit of `pick3` is a fixed XOR/AND formula of the
four inputs, checked on all 16 cases.
-/
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80 := by
  set S : Set ((Fin n → Bool) → Bool) := {m1, m2, m3, t} ∪ wordBits C ∪ constBits n with hS
  have hm1 : m1 ∈ S := by simp [hS]
  have hm2 : m2 ∈ S := by simp [hS]
  have hm3 : m3 ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have htrue : (fun _ : Fin n → Bool => true) ∈ S := by simp [hS, constBits]
  have hC : wordBits C ⊆ S := fun _ hf => Or.inl (Or.inr hf)
  have hc51 : (fun x => (C x).getLsbD 51) ∈ S := hC ⟨⟨51, by norm_num⟩, rfl⟩
  have hc52 : (fun x => (C x).getLsbD 52) ∈ S := hC ⟨⟨52, by norm_num⟩, rfl⟩
  have sx : ∀ {f g : (Fin n → Bool) → Bool} {a b : ℕ},
      Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b →
      Synthesis gf2Interp S {fun x => f x ^^ g x} (a + b + 1) := fun hf hg => by
    simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor
  have sa : ∀ {f g : (Fin n → Bool) → Bool} {a b : ℕ},
      Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b →
      Synthesis gf2Interp S {fun x => f x && g x} (a + b + 1) := fun hf hg => by
    simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.and
  have L1 := Synthesis.of_mem (I := gf2Interp) hm1
  have L2 := Synthesis.of_mem (I := gf2Interp) hm2
  have L3 := Synthesis.of_mem (I := gf2Interp) hm3
  have Lt := Synthesis.of_mem (I := gf2Interp) ht
  have LT := Synthesis.of_mem (I := gf2Interp) htrue
  have L51 := Synthesis.of_mem (I := gf2Interp) hc51
  have L52 := Synthesis.of_mem (I := gf2Interp) hc52
  have hp0 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 0 =
      ((d && (c && (a ^^ b))) ^^ ((d ^^ true) && (a ^^ ((a ^^ true) && ((b ^^ true) && c))))) := by
    decide
  have hp1 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 1 =
      ((d && ((a && b) ^^ (c && (a ^^ b)))) ^^
        ((d ^^ true) && ((a ^^ true) && ((b ^^ c) ^^ (b && c))))) := by
    decide
  have hd0 : Synthesis gf2Interp S
      {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 0} 11 := by
    have D0t := sx (sa Lt (sa L3 (sx L1 L2)))
      (sa (sx Lt LT) (sx L1 (sa (sx L1 LT) (sa (sx L2 LT) L3))))
    refine D0t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp0 (m1 x) (m2 x) (m3 x) (t x))
  have hd1 : Synthesis gf2Interp S
      {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 1} 13 := by
    have D1t := sx (sa Lt (sx (sa L1 L2) (sa L3 (sx L1 L2))))
      (sa (sx Lt LT) (sa (sx L1 LT) (sx (sx L2 L3) (sa L2 L3))))
    refine D1t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp1 (m1 x) (m2 x) (m3 x) (t x))
  have H := (Synthesis.of_subset (I := gf2Interp) hC).union
    ((((sx LT hd0).union (sx LT hd1)).union (sx L51 hd0)).union (sx L52 hd1))
  refine H.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  simp only [Set.mem_union, Set.mem_singleton_iff]
  by_cases h23 : i < 23
  · refine Or.inl ⟨⟨i, by omega⟩, funext fun x => ?_⟩
    rw [candidate_getLsbD _ _ hi]
    simp [h23]
  · by_cases h25 : i < 25
    · have : i = 23 ∨ i = 24 := by omega
      rcases this with rfl | rfl
      · refine Or.inr (Or.inl (Or.inl (Or.inl (funext fun x => ?_))))
        rw [candidate_getLsbD _ _ hi]
        simp
      · refine Or.inr (Or.inl (Or.inl (Or.inr (funext fun x => ?_))))
        rw [candidate_getLsbD _ _ hi]
        simp
    · by_cases h53 : i = 53
      · subst h53
        refine Or.inr (Or.inl (Or.inr (funext fun x => ?_)))
        rw [candidate_getLsbD _ _ hi]
        simp
      · by_cases h54 : i = 54
        · subst h54
          refine Or.inr (Or.inr (funext fun x => ?_))
          rw [candidate_getLsbD _ _ hi]
          simp
        · refine Or.inl ⟨⟨i - 2, by omega⟩, funext fun x => ?_⟩
          rw [candidate_getLsbD _ _ hi]
          simp [h23, h53, h54, show i ≠ 23 by omega, show i ≠ 24 by omega]

/-! ## The whole circuit -/

/--
The whole circuit as a synthesis bound on the 59 output bits, from the input wires. The
representative's SplitMix input `x₀` is a rewiring of the inputs XOR a constant; then come the
two shared `mix64` stages, the expected values `candidate c δ ^^^ o[5..64)`, the three tests and
the output stage.
-/
theorem synth_fastTwoOfFour :
    Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000 := by
  -- Every bit of the observation, the coset index and the coset representative is an input
  -- wire or a constant.
  have hin : ∀ k : Fin nIn, (fun x : Fin nIn → Bool => x k) ∈ inputs nIn ∪ constBits nIn :=
    fun k => Or.inl ⟨k, rfl⟩
  have htrue : (fun _ : Fin nIn → Bool => true) ∈ inputs nIn ∪ constBits nIn :=
    Or.inr (Or.inr rfl)

  have hobs : ∀ (i : ℕ) (hi : i < 64),
      (fun x => (obsOf x).getLsbD i) = fun x => x (Fin.castAdd _ ⟨i, hi⟩) := by
    intro i hi
    funext x
    simp [obsOf, hi]
  have hcos : ∀ (j : ℕ) (hj : j < 57),
      (fun x => (cosetOf x).getLsbD j) = fun x => x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
        (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm ⟨j, hj⟩))) := by
    intro j hj
    funext x
    simp [cosetOf, hj]
  have hR : ∀ i : Fin 59,
      (fun x => (cosetRep (cosetOf x)).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
    intro i
    have hfun : (fun x => (cosetRep (cosetOf x)).getLsbD i) = fun x =>
        if (i : ℕ) < 23 then (cosetOf x).getLsbD i
        else if (i : ℕ) < 25 then true else (cosetOf x).getLsbD (i - 2) := by
      funext x
      exact cosetRep_getLsbD _ i.isLt
    rw [hfun]
    by_cases h23 : (i : ℕ) < 23
    · simp only [h23, ite_true]
      rw [hcos i (by omega)]
      exact hin _
    · by_cases h25 : (i : ℕ) < 25
      · simp only [h23, h25, ite_true, ite_false]
        exact htrue
      · simp only [h23, h25, ite_false]
        rw [hcos (i - 2) (by omega)]
        exact hin _
  have hE : ∀ j : Fin 59,
      (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) ∈ inputs nIn ∪ constBits nIn := by
    intro j
    have hfun : (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) =
        fun x => (obsOf x).getLsbD (5 + j) := by
      funext x
      simp [j.isLt]
    rw [hfun, hobs (5 + j) (by omega)]
    exact hin _
  have hraw : ∀ i : Fin 64, (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
      ((obsOf x).setWidth 5).setWidth 64).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
    intro i
    by_cases h5 : (i : ℕ) < 5
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) = fun x => (obsOf x).getLsbD i := by
        funext x
        simp [h5]
      rw [hfun, hobs i i.isLt]
      exact hin _
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) =
            fun x => (cosetRep (cosetOf x)).getLsbD (⟨i - 5, by omega⟩ : Fin 59) := by
        funext x
        simp [BitVec.getLsbD_setWidth, h5, show (i : ℕ) - 5 < 59 by omega]
      rw [hfun]
      exact hR _
  -- The two constants: 2 gates.
  have c0 : Synthesis gf2Interp (inputs nIn) (constBits nIn) 2 := by
    have h1 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const false)
      (fun i => i.elim0) (fun i => i.elim0)
    have h2 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const true)
      (fun i => i.elim0) (fun i => i.elim0)
    refine (Synthesis.union h1 h2).mono subset_rfl ?_ le_rfl
    rintro f (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- `x₀ = worldOf o (cosetRep c) ^^^ kSilver`: a rewiring XOR a constant, 64 gates.
  have hX0 : Synthesis gf2Interp
      (wordBits (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64) ∪ constBits nIn)
      (wordBits fun x => x0Of (obsOf x) (cosetOf x)) 64 := by
    refine (synth_xorConstWord (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64) (kSilver ^^^ 16#64)).mono subset_rfl ?_ le_rfl
    have hword : ∀ (Y o : u64),
        ((Y <<< 5) ||| ((o ^^^ 16).setWidth 5).setWidth 64) ^^^ kSilver =
          ((Y <<< 5) ||| (o.setWidth 5).setWidth 64) ^^^ (kSilver ^^^ 16#64) := by
      intro Y o
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, hi, decide_true,
        Bool.true_and]
      by_cases h5 : i < 5
      · simp only [h5, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
          Bool.true_and]
        generalize o.getLsbD i = a
        generalize kSilver.getLsbD i = b
        generalize Nat.testBit 16 i = c
        cases a <;> cases b <;> cases c <;> rfl
      · have h16 : Nat.testBit 16 i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h5, h16]
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp only [x0Of, worldOf]
    rw [hword]
  have c1 := synthesis_step c0 hX0 (Set.union_subset (wordBits_subset hraw) Set.subset_union_right)
  -- The two shared `mix64` stages: 12,600 + 21,900 gates.
  have c2 := synthesis_step c1 (synth_lo3 fun x => x0Of (obsOf x) (cosetOf x))
    (Set.union_subset (fun f hf => Or.inr (Or.inr hf)) (fun f hf => Or.inr (Or.inl hf)))
  have c3 := synthesis_step c2 (synth_hi3 (fun x => x0Of (obsOf x) (cosetOf x))
      (fun x => cosetRep_x0_pinned (obsOf x) (cosetOf x)))
    (Set.union_subset (fun f hf => Or.inr (Or.inl (Or.inr hf)))
      (fun f hf => Or.inr (Or.inl (Or.inl hf))))
  -- The expected values `candidate c δ ^^^ o[5..64)`: 59 gates for `cosetRep c ^^^ o[5..64)`,
  -- then 59 gates per member for the XOR with `v0Target δ`.
  have c4 := synthesis_step c3 (synth_xorWord (fun x => cosetRep (cosetOf x))
      (fun x => (obsOf x).extractLsb' 5 59)) (fun f hf => by
    have hRE : f ∈ inputs nIn ∪ constBits nIn :=
      hf.elim (fun h => wordBits_subset hR h) (fun h => wordBits_subset hE h)
    simp only [Set.mem_union] at hRE ⊢
    rcases hRE with h | h <;> simp only [h, or_true, true_or])
  have hT : ∀ δ : BitVec 2, Synthesis gf2Interp
      (wordBits (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) ∪ constBits nIn)
      (wordBits fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) 59 := by
    intro δ
    refine (synth_xorConstWord
      (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) (v0Target δ)).mono
        subset_rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp only [candidate, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm]
  have c5 := synthesis_step c4 (hT 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  have c6 := synthesis_step c5 (hT 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  have c7 := synthesis_step c6 (hT 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  -- The three consistency tests: 2,150 gates each.
  have hM : ∀ δ : BitVec 2, Synthesis gf2Interp
      (wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ)) ∪
        wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ∪
        wordBits (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) ∪
        constBits nIn)
      {fun x => matchBit (obsOf x) (cosetOf x) δ} 2150 := fun δ =>
    synth_matchBit (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ))
      (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden))
      (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59)
  have c8 := synthesis_step c7 (hM 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  have c9 := synthesis_step c8 (hM 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  have c10 := synthesis_step c9 (hM 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  -- The output stage: 80 gates. In all, 41,332 gates.
  have c11 := synthesis_step c10 (synth_pickOut cosetOf (fun x => matchBit (obsOf x) (cosetOf x) 1)
      (fun x => matchBit (obsOf x) (cosetOf x) 2) (fun x => matchBit (obsOf x) (cosetOf x) 3)
      selOf) (by
        have hC : wordBits cosetOf ⊆ inputs nIn ∪ constBits nIn :=
          wordBits_subset fun i => by rw [hcos i i.isLt]; exact hin _
        intro f hf
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with ((rfl | rfl | rfl | rfl) | hf) | hf
        · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨_, rfl⟩
        · rcases hC hf with h | h
          · exact Or.inl h
          · simp only [Set.mem_union, h, or_true, true_or]
        · simp only [Set.mem_union, hf, or_true, true_or])
  exact c11.mono subset_rfl (fun f hf => Or.inr hf) (by norm_num)

/-! ## From GF(2) gates to affine-LUT gates -/

/-- Relabel every GF(2) gate as the affine-LUT gate with the same operation. -/
def gf2ToLUTProgram {n : ℕ} : {g : ℕ} → Program gf2Sig n g → Program affineLUTSig n g
  | _, .empty => .empty
  | _, .gate p ⟨op, wires⟩ => .gate (gf2ToLUTProgram p) ⟨AffineLUTOp.gate op, wires⟩

/--
A GF(2) circuit is an affine-LUT circuit with the same outputs, and its LUT cost is its size,
since every GF(2) gate costs 1 as an affine-LUT gate.
-/
theorem Gf2Circuit.exists_lut {n m : ℕ} (d : Gf2Circuit n m) : ∃ c : LUTCircuit n m,
    c.eval affineLUTInterp = d.eval gf2Interp ∧ c.program.cost affineLUTCost ≤ d.size := by
  have heval : ∀ {g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool),
      (gf2ToLUTProgram p).eval affineLUTInterp x = p.eval gf2Interp x := by
    intro g p x
    induction p with
    | empty => rfl
    | gate p line ih =>
      obtain ⟨op, wires⟩ := line
      simp only [gf2ToLUTProgram]
      rw [Program.eval.eq_2, Program.eval.eq_2, ih]
      rfl
  have hcost : ∀ {g : ℕ} (p : Program gf2Sig n g),
      (gf2ToLUTProgram p).cost affineLUTCost = g := by
    intro g p
    induction p with
    | empty => rfl
    | gate p line ih =>
      obtain ⟨op, wires⟩ := line
      simp only [gf2ToLUTProgram]
      rw [Program.cost_gate, ih]
      rfl
  refine ⟨⟨gf2ToLUTProgram d.program, d.outputs⟩, ?_, (hcost d.program).le⟩
  funext x
  simp only [Circuit.eval, Program.trace, heval]

/-! ## The theorems -/

/--
Whitebox `V₀`-differential 2-of-4 unranker for chunk `(1, 0)`: if no observation has three
consistent members in one `V₀` coset, the high 59 bits of the world seed can be recovered from
`decorationSeed world 1 0` and a guess from a list of at most `2^58` candidates by a circuit of
at most 42000 affine-LUT gates.
-/
public theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000 := by
  intro htri
  obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
    (f := fun (j : Fin 59) (x : Fin nIn → Bool) =>
      (fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)).getLsbD j) synth_fastTwoOfFour
  obtain ⟨c, hc, hcost⟩ := Gf2Circuit.exists_lut d
  refine high59Unranker_of_twoOfFour c (hcost.trans hsize) (fun o g => ?_) htri
  obtain ⟨hO, hC, hS⟩ := inputWires_decode o g
  rw [hc, hd]
  simp only [hO, hC, hS, fastTwoOfFour_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/--
The full decoration-seed theorem at chunk `(1, 0)`, from the unranker above. The `(1, 0)` mask
`16` has bit 4 set, so lifting the high-59 decoder to the whole world seed costs two more gates.
-/
public theorem decoration_seed_1_0_v0 :
    NoV0Triple → DecorationSeedTheorem 1 0 42002 ((2 : ℝ) ^ (58 : ℕ)) := fun htri =>
  decoration_seed_of_high59_unranker_proof 1 0 (by decide) (high59Unranker_1_0_v0 htri)
