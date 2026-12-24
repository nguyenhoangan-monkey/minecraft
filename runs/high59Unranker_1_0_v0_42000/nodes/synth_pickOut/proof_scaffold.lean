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
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80 :=
by
  set S : Set ((Fin n → Bool) → Bool) := {m1, m2, m3, t} ∪ wordBits C ∪ constBits n with hS
  -- s1: source memberships
  have hm1 : m1 ∈ S := by simp [hS]
  have hm2 : m2 ∈ S := by simp [hS]
  have hm3 : m3 ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have htrue : (fun _ : Fin n → Bool => true) ∈ S := by simp [hS, constBits]
  have hC : wordBits C ⊆ S := fun _ hf => Or.inl (Or.inr hf)
  have hc51 : (fun x => (C x).getLsbD 51) ∈ S := hC ⟨⟨51, by norm_num⟩, rfl⟩
  have hc52 : (fun x => (C x).getLsbD 52) ∈ S := hC ⟨⟨52, by norm_num⟩, rfl⟩
  -- s2: bits of `candidate`
  have hrep : ∀ (c : BitVec 57) (i : ℕ), i < 59 → (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
    intro c i hi
    simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show ¬ 25 ≤ i by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp
        · simp; decide
      · have h3 : Nat.testBit 3 (i - 23) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]
  have hv0 : ∀ (δ : BitVec 2) (i : ℕ), i < 59 → (v0Target δ).getLsbD i =
      if i = 23 then δ.getLsbD 0 else if i = 24 then δ.getLsbD 1
      else if i = 53 then δ.getLsbD 0 else if i = 54 then δ.getLsbD 1 else false := by
    intro δ i hi
    simp only [v0Target, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show i < 53 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega,
        show i ≠ 53 by omega, show i ≠ 54 by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases h53 : i < 53
        · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
            show i ≠ 53 by omega, show i ≠ 54 by omega,
            BitVec.getLsbD_of_ge δ (i - 23) (by omega)]
        · by_cases h55 : i < 55
          · have : i = 53 ∨ i = 54 := by omega
            rcases this with rfl | rfl <;> simp
          · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
              show i ≠ 53 by omega, show i ≠ 54 by omega,
              BitVec.getLsbD_of_ge δ (i - 23) (by omega),
              BitVec.getLsbD_of_ge δ (i - 53) (by omega)]
  have hcb : ∀ (c : BitVec 57) (δ : BitVec 2) (i : ℕ), i < 59 → (candidate c δ).getLsbD i =
      if i < 23 then c.getLsbD i
      else if i = 23 then (true ^^ δ.getLsbD 0)
      else if i = 24 then (true ^^ δ.getLsbD 1)
      else if i = 53 then (c.getLsbD 51 ^^ δ.getLsbD 0)
      else if i = 54 then (c.getLsbD 52 ^^ δ.getLsbD 1)
      else c.getLsbD (i - 2) := by
    intro c δ i hi
    rw [candidate, BitVec.getLsbD_xor, hrep c i hi, hv0 δ i hi]
    by_cases h23 : i < 23
    · simp [h23, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 53 by omega,
        show i ≠ 54 by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases h5355 : i = 53 ∨ i = 54
        · rcases h5355 with rfl | rfl <;> simp
        · simp [h23, h25, show i ≠ 23 by omega, show i ≠ 24 by omega,
            show i ≠ 53 by omega, show i ≠ 54 by omega]
  -- s3: gate wrappers and leaves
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
  -- s4: bit formulas for `pick3`
  have hp0 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 0 =
      ((d && (c && (a ^^ b))) ^^ ((d ^^ true) && (a ^^ ((a ^^ true) && ((b ^^ true) && c))))) := by
    decide
  have hp1 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 1 =
      ((d && ((a && b) ^^ (c && (a ^^ b)))) ^^
        ((d ^^ true) && ((a ^^ true) && ((b ^^ c) ^^ (b && c))))) := by
    decide
  -- s5, s6: gate trees for the two selector bits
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
  -- s7: the four output bits that depend on the selector
  have H := (Synthesis.of_subset (I := gf2Interp) hC).union
    ((((sx LT hd0).union (sx LT hd1)).union (sx L51 hd0)).union (sx L52 hd1))
  -- s8: every output bit is a bit of `C` or one of the four built bits
  refine H.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  simp only [Set.mem_union, Set.mem_singleton_iff]
  by_cases h23 : i < 23
  · refine Or.inl ⟨⟨i, by omega⟩, funext fun x => ?_⟩
    rw [hcb _ _ i hi]
    simp [h23]
  · by_cases h25 : i < 25
    · have : i = 23 ∨ i = 24 := by omega
      rcases this with rfl | rfl
      · refine Or.inr (Or.inl (Or.inl (Or.inl (funext fun x => ?_))))
        rw [hcb _ _ 23 hi]
        simp
      · refine Or.inr (Or.inl (Or.inl (Or.inr (funext fun x => ?_))))
        rw [hcb _ _ 24 hi]
        simp
    · by_cases h53 : i = 53
      · subst h53
        refine Or.inr (Or.inl (Or.inr (funext fun x => ?_)))
        rw [hcb _ _ 53 hi]
        simp
      · by_cases h54 : i = 54
        · subst h54
          refine Or.inr (Or.inr (funext fun x => ?_))
          rw [hcb _ _ 54 hi]
          simp
        · refine Or.inl ⟨⟨i - 2, by omega⟩, funext fun x => ?_⟩
          rw [hcb _ _ i hi]
          simp [h23, h53, h54, show i ≠ 23 by omega, show i ≠ 24 by omega]
-- [END_PROOF]