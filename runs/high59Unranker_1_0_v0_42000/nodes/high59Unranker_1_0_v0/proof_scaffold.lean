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
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- (The header's dangling docstring attaches to the first declaration of this block.)
-- `wordBits W`: the bit functions of a word-valued function of the circuit inputs.
def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

/-- The two constant Boolean functions of the inputs. -/
def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

/-- `X <<< p₀ + X <<< p₁ + ⋯ + X <<< pₖ`, summed left to right: one shift-and-add chain. -/
def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

/-- Gates of a shift-and-add chain: adding `X <<< p` only touches bits `p, …, w - 1`. -/
def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum

/-- One `next64` output from the state `(lo, hi)`. -/
def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo

/-- Bits `1..59` of the first `nextLongJ ||| 1` from the Xoroshiro state `(lo, hi)`: bits
`0..30` are bits `33..63` of the second output, bits `31..58` are bits `32..59` of the first
output minus the sign bit of the second. -/
def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31

/-- SplitMix input `x₀ = world ^^^ kSilver` of the coset representative. -/
def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver

/-- The consistency test of member `δ` of coset `c`, written through `mix64` and `multHi59`. -/
def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)

/-- `pick` only ever reads its predicate at `1, 2, 3`. -/
def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t

/-- What the circuit outputs: `twoOfFour` with each consistency test written as `matchBit`. -/
def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)

/-- The circuit inputs: 64 observation wires, then 57 coset wires and one selector wire. -/
abbrev nIn : ℕ := 64 + digitWidth [2 ^ 57, 2]

/-- The observation read back from the input wires. -/
def obsOf (x : Fin nIn → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i)

/-- The coset index read back from the input wires. -/
def cosetOf (x : Fin nIn → Bool) : BitVec 57 :=
  BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i)))

/-- The selector bit read back from the input wires. -/
def selOf (x : Fin nIn → Bool) : Bool :=
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))

/-- A GF(2) program read as an affine-LUT program: every gate becomes the same plain gate. -/
def gf2ToLUTProgram {n : ℕ} : {g : ℕ} → Program gf2Sig n g → Program affineLUTSig n g
  | _, .empty => .empty
  | _, .gate p ⟨op, wires⟩ => .gate (gf2ToLUTProgram p) ⟨AffineLUTOp.gate op, wires⟩
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- s4: bitwise XOR of two words costs one gate per bit.
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := sorry

-- s5: XOR with a constant word costs at most one gate per bit.
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := sorry

-- s12: the three first `mix64` outputs of the tested coset members, shared, in 12600 gates.
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600 := sorry

-- s13 [CRUX]: with `x₀[28..29] = 0`, the three second `mix64` outputs, shared, in 21900 gates.
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900 := sorry

-- s14: the consistency test `multHi59 lo hi == T` in 2150 gates.
theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150 := sorry

-- s15: the 2-of-4 output stage in 80 gates.
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000 :=
by
  intro htri
  /- s1. GF(2) → affine-LUT bridge: every GF(2) gate is an affine-LUT gate of cost 1, and
  it evaluates the same way. -/
  have hbridge : ∀ {n m : ℕ} (d : Gf2Circuit n m), ∃ c : LUTCircuit n m,
      c.eval affineLUTInterp = d.eval gf2Interp ∧ c.program.cost affineLUTCost ≤ d.size := by
    intro n m d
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
  /- s2. The decoders read the observation, the coset and the selector back from the
  input wires. -/
  have hdecode : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      obsOf (inputWires [2 ^ 57, 2] o g) = o ∧
        cosetOf (inputWires [2 ^ 57, 2] o g) = guessCoset g ∧
        selOf (inputWires [2 ^ 57, 2] o g) = guessSel g := by
    intro o g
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
  /- Bit facts about the world encoding, all kernel-checked. (The `TwoOfFour` versions of
  `worldOf_getLsbD_low`, `worldOf_candidate` and `cosetRep_x0_pinned` are proved by `bv_decide`,
  whose native axioms are not accepted here.) -/
  -- The representative: coset bits `0..22`, then `1, 1` at 23, 24, then coset bits `23..56`.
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
  -- The low five world bits are `o[0..4] ^^^ 16`.
  have hlow5 : ∀ (o : u64) (x : BitVec 59) (i : ℕ), i < 5 →
      (worldOf o x).getLsbD i = (o.getLsbD i ^^ decide (i = 4)) := by
    have h16bits : ∀ i, i < 5 → Nat.testBit 16 i = decide (i = 4) := by decide
    intro o x i hi
    simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_xor, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, h16bits i hi, hi,
      show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.false_or]
  -- Member `δ` of a coset is the representative's world XOR `δ` on bits `28, 58` and `29, 59`.
  have hcand : ∀ (o : u64) (c : BitVec 57) (δ : BitVec 2),
      worldOf o (candidate c δ) = worldOf o (cosetRep c) ^^^ v0World δ := by
    intro o c δ
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [worldOf, candidate, v0World, v0Target, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · simp [h5, show i < 28 by omega, show i < 58 by omega]
    · by_cases h28 : i < 28
      · simp [h5, h28, show i < 58 by omega, show i - 5 < 59 by omega,
          show i - 5 < 23 by omega, show i - 5 < 53 by omega]
      · by_cases h58 : i < 58
        · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
            show i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
            show i - 5 < 64 by omega, show i - 28 < 59 by omega, show i - 28 < 64 by omega]
        · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
            show ¬ i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
            show i - 5 - 53 = i - 58 by omega, show i - 5 < 64 by omega,
            show i - 28 < 59 by omega, show i - 28 < 64 by omega, show i - 58 < 59 by omega,
            show i - 58 < 64 by omega]
  -- The representative pins SplitMix input bits `x₀[28..29]` to zero (`kSilver[28..29] = 3`).
  have hpin : ∀ (o : u64) (c : BitVec 57),
      (worldOf o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
    have hk28 : kSilver.getLsbD 28 = true := by decide
    have hk29 : kSilver.getLsbD 29 = true := by decide
    intro o c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [worldOf, cosetRep, hk28]
    · simp [worldOf, cosetRep, hk29]
  -- `nextLongJ` from the state `(lo, hi)`: two `next64` outputs, high halves sign-extended.
  have hJrun : ∀ lo hi : u64, (nextLongJ.run (lo, hi)).1 =
      ((((xoroOut lo hi) >>> 32).truncate 32).signExtend 64 <<< 32) +
        (((xoroOut (rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21))
          (rotl (hi ^^^ lo) 28)) >>> 32).truncate 32).signExtend 64 :=
    fun _ _ => rfl
  -- At `(1, 0)` the second multiplier drops out.
  have hdec : ∀ w : u64,
      decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w := by
    intro w
    have hmult : ∀ s0 : u64 × u64, (do
            let a := (← nextLongJ) ||| 1
            let b := (← nextLongJ) ||| 1
            return (a, b)).run' s0 =
          ((nextLongJ.run s0).1 ||| 1, (nextLongJ.run (nextLongJ.run s0).2).1 ||| 1) :=
      fun _ => rfl
    unfold decorationSeed
    rw [hmult]
    simp
  have h16 : ∀ y : u64, (16 : u64) * y = y <<< 4 := by
    intro y
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    rfl
  /- s3. The circuit's function is `twoOfFour`. `pick` only reads its predicate at `1, 2, 3`,
  and each consistency test `decorationSeed (worldOf o x) 1 0 == o` is the comparison of
  bits `1..59` of the first odd multiplier with `x ^^^ o[5..63]`: the low five bits always
  agree because `16 * a` has bit 4 equal to `a[0] = 1`, matching the mask `16`. -/
  have hfast : ∀ (o : u64) (c : BitVec 57) (t : Bool), fastTwoOfFour o c t = twoOfFour o c t := by
    have hpick : ∀ (p : BitVec 2 → Bool) (t : Bool), pick p t = pick3 (p 1) (p 2) (p 3) t := by
      intro p t
      unfold pick3 pick
      rw [List.filter_congr (q := fun δ => if δ = 1 then p 1 else if δ = 2 then p 2 else p 3)]
      intro δ hδ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl <;> simp
    -- Bits `1..59` of `nextLongJ ||| 1`: the sign of the low half borrows from the high half.
    have hJbits : ∀ r1 r2 : u64,
        (((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
            ((r2 >>> 32).truncate 32).signExtend 64) ||| 1).extractLsb' 1 59 =
          (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++
            r2.extractLsb' 33 31 := by
      intro r1 r2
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
    -- The low five bits of `16 * B ^^^ worldOf o x` always match `o` when `B` is odd.
    have hsplit : ∀ (B o : u64) (x : BitVec 59), B.getLsbD 0 = true →
        (B <<< 4 ^^^ worldOf o x == o) = (B.extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59) := by
      intro B o x hB0
      have hW : ∀ i, i < 64 → (worldOf o x).getLsbD i =
          if i < 5 then (o.getLsbD i ^^ decide (i = 4)) else x.getLsbD (i - 5) := by
        intro i hi
        by_cases h5 : i < 5
        · simp only [h5, ↓reduceIte]
          exact hlow5 o x i h5
        · simp only [h5, ↓reduceIte]
          simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth, hi, h5, show i - 5 < 64 by omega, decide_true,
            decide_false, Bool.true_and, Bool.not_false, Bool.false_and, Bool.or_false]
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
    -- The consistency identity.
    have hcons : ∀ (o : u64) (x : BitVec 59), consistent o x =
        (multHi59 (mix64 (worldOf o x ^^^ kSilver)) (mix64 ((worldOf o x ^^^ kSilver) + kGolden))
          == x ^^^ o.extractLsb' 5 59) := by
      intro o x
      rw [consistent, hdec, h16]
      change (((nextLongJ.run (mix64 (worldOf o x ^^^ kSilver),
          mix64 ((worldOf o x ^^^ kSilver) + kGolden))).1 ||| 1) <<< 4 ^^^ worldOf o x == o) = _
      rw [hJrun, hsplit _ o x (by simp), hJbits]
      rfl
    -- Each tested member's consistency is its `matchBit`.
    have hmatch : ∀ (o : u64) (c : BitVec 57) (δ : BitVec 2),
        matchBit o c δ = consistent o (candidate c δ) := by
      intro o c δ
      rw [hcons, hcand, BitVec.xor_assoc (worldOf o (cosetRep c)) (v0World δ) kSilver,
        BitVec.xor_comm (v0World δ) kSilver, ← BitVec.xor_assoc]
      rfl
    intro o c t
    unfold fastTwoOfFour twoOfFour
    rw [hpick]
    simp only [hmatch]
  /- s16. The circuit, as a synthesis bound: decode the inputs, build the shared `mix64`
  stages and the three consistency tests, then the 2-of-4 output. -/
  have hsynth : Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000 := by
    -- Input wires and the constant `true` are free sources.
    have hin : ∀ k : Fin nIn, (fun x : Fin nIn → Bool => x k) ∈ inputs nIn ∪ constBits nIn :=
      fun k => Or.inl ⟨k, rfl⟩
    have htrue : (fun _ : Fin nIn → Bool => true) ∈ inputs nIn ∪ constBits nIn :=
      Or.inr (Or.inr rfl)
    have hwb : ∀ {w : ℕ} (W : (Fin nIn → Bool) → BitVec w) (S : Set ((Fin nIn → Bool) → Bool)),
        (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
      rintro w W S h _ ⟨i, rfl⟩
      exact h i
    -- Bits of the decoded words are input wires or the constant `true`.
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
        exact hrep _ _ i.isLt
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
    -- The raw world word: observation bits `0..4`, representative bits above.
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
    -- One synthesis step: keep everything built so far, add what the next gadget makes.
    have step : ∀ {S S' T : Set ((Fin nIn → Bool) → Bool)} {a b : ℕ},
        Synthesis gf2Interp (inputs nIn) S a → Synthesis gf2Interp S' T b →
        S' ⊆ inputs nIn ∪ S → Synthesis gf2Interp (inputs nIn) (S ∪ T) (a + b) :=
      fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
    -- (0) The two constants.
    have c0 : Synthesis gf2Interp (inputs nIn) (constBits nIn) 2 := by
      have h1 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const false)
        (fun i => i.elim0) (fun i => i.elim0)
      have h2 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const true)
        (fun i => i.elim0) (fun i => i.elim0)
      refine (Synthesis.union h1 h2).mono subset_rfl ?_ le_rfl
      rintro f (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- (1) The SplitMix input of the representative: raw world word XOR a constant.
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
    have c1 := step c0 hX0 (Set.union_subset (hwb _ _ hraw) Set.subset_union_right)
    -- (2), (3) The shared first and second `mix64` stages.
    have c2 := step c1 (synth_lo3 fun x => x0Of (obsOf x) (cosetOf x))
      (Set.union_subset (fun f hf => Or.inr (Or.inr hf)) (fun f hf => Or.inr (Or.inl hf)))
    have c3 := step c2 (synth_hi3 (fun x => x0Of (obsOf x) (cosetOf x))
        (fun x => hpin (obsOf x) (cosetOf x)))
      (Set.union_subset (fun f hf => Or.inr (Or.inl (Or.inr hf)))
        (fun f hf => Or.inr (Or.inl (Or.inl hf))))
    -- (4) The target base `cosetRep C ^^^ O[5..63]`; both operands are wires or constants.
    have c4 := step c3 (synth_xorWord (fun x => cosetRep (cosetOf x))
        (fun x => (obsOf x).extractLsb' 5 59)) (fun f hf => by
      have hRE : f ∈ inputs nIn ∪ constBits nIn :=
        hf.elim (fun h => hwb _ _ hR h) (fun h => hwb _ _ hE h)
      simp only [Set.mem_union] at hRE ⊢
      rcases hRE with h | h <;> simp only [h, or_true, true_or])
    -- (5) The three targets `candidate C δ ^^^ O[5..63]`.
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
      simp only [candidate, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm,
        Bool.xor_left_comm]
    -- From here on every source of the next gadget is a constant or an earlier target.
    have c5 := step c4 (hT 1) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    have c6 := step c5 (hT 2) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    have c7 := step c6 (hT 3) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with h | h <;> simp only [h, or_true, true_or])
    -- (6) The three consistency tests.
    have hM : ∀ δ : BitVec 2, Synthesis gf2Interp
        (wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ)) ∪
          wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ∪
          wordBits (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) ∪
          constBits nIn)
        {fun x => matchBit (obsOf x) (cosetOf x) δ} 2150 := fun δ =>
      synth_matchBit (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ))
        (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden))
        (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59)
    have c8 := step c7 (hM 1) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    have c9 := step c8 (hM 2) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    have c10 := step c9 (hM 3) (fun f hf => by
      simp only [Set.mem_union] at hf ⊢
      rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
    -- (7) The 2-of-4 output; the selector and the coset are input wires.
    have c11 := step c10 (synth_pickOut cosetOf (fun x => matchBit (obsOf x) (cosetOf x) 1)
        (fun x => matchBit (obsOf x) (cosetOf x) 2) (fun x => matchBit (obsOf x) (cosetOf x) 3)
        selOf) (by
          have hC : wordBits cosetOf ⊆ inputs nIn ∪ constBits nIn :=
            hwb _ _ fun i => by rw [hcos i i.isLt]; exact hin _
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
    -- Total `2 + 64 + 12600 + 21900 + 59 + 3·59 + 3·2150 + 80 = 41332`.
    exact c11.mono subset_rfl (fun f hf => Or.inr hf) (by norm_num)
  -- The synthesis bound gives a GF(2) circuit for the 59 output bits, then a LUT circuit.
  obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
    (f := fun (j : Fin 59) (x : Fin nIn → Bool) =>
      (fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)).getLsbD j) hsynth
  obtain ⟨c, hc, hcost⟩ := hbridge d
  have hspec : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      BitVec.ofFnLE (c.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
        twoOfFour o (guessCoset g) (guessSel g) := by
    intro o g
    obtain ⟨hO, hC, hS⟩ := hdecode o g
    rw [hc, hd]
    simp only [hO, hC, hS, hfast]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  /- Coverage (the `twoOfFour_covers_iff` argument, re-proved without `bv_decide`): every
  world's target is a member of its coset, that member is consistent with the world's own
  observation, and with at most two consistent members one of the two selectors reaches it. -/
  -- Every target is `candidate c δ`: fold out the `V₀` coordinate, delete bits 23 and 24.
  have hsurj : ∀ T : BitVec 59, ∃ (c : BitVec 57) (δ : BitVec 2), candidate c δ = T := by
    intro T
    refine ⟨(((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)).setWidth 23).setWidth 57 |||
        (((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)) >>> 25).setWidth 57 <<< 23)),
      T.extractLsb' 23 2 ^^^ 3#2, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [candidate, BitVec.getLsbD_xor, hrep _ i hi]
    by_cases h23 : i < 23
    · simp only [h23, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, show i < 57 by omega, decide_true,
        Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      generalize T.getLsbD i = a
      generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
      cases a <;> cases b <;> rfl
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp [v0Target]
        · simp [v0Target]
      · simp only [h23, h25, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
          show i - 2 < 57 by omega, show ¬ i - 2 < 23 by omega, show i - 2 - 23 < 57 by omega,
          show 25 + (i - 2 - 23) = i by omega, decide_true, decide_false, Bool.true_and,
          Bool.not_false, Bool.false_and, Bool.false_or]
        generalize T.getLsbD i = a
        generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
        cases a <;> cases b <;> rfl
  -- A world is recovered from its observation and its own high 59 bits.
  have hworld : ∀ w : u64, worldOf (decorationSeed w 1 0) (w.extractLsb' 5 59) = w := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h5 : i < 5
    · rw [hlow5 _ _ i h5, hdec, h16]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h4 : i < 4
      · simp [h4, show i ≠ 4 by omega]
      · have hi4 : i = 4 := by omega
        subst hi4
        simp
    · simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb', hi, h5, show i - 5 < 64 by omega, show i - 5 < 59 by omega,
        show 5 + (i - 5) = i by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
        Bool.false_and, Bool.or_false]
  -- With at most two marked members, the two selector values reach every marked member.
  have hpc : ∀ (p : BitVec 2 → Bool) (δ : BitVec 2), p δ = true →
      (([0, 1, 2, 3] : List (BitVec 2)).filter p).length ≤ 2 → ∃ t : Bool, pick p t = δ := by
    intro p δ hδ hlen
    have h4 : ∀ δ : BitVec 2, δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by decide
    simp only [pick, Bool.exists_bool]
    rcases h4 δ with rfl | rfl | rfl | rfl <;>
    cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    simp_all [List.filter]
  -- Guesses are `g = 2c + t`.
  have hguess : ∀ (c : BitVec 57) (t : Bool),
      ∃ g : Fin [2 ^ 57, 2].prod, guessCoset g = c ∧ guessSel g = t := by
    intro c t
    have hc := c.isLt
    refine ⟨⟨2 * c.toNat + t.toNat, ?_⟩, ?_, ?_⟩
    · cases t <;> simp [List.prod] <;> omega
    · apply BitVec.eq_of_toNat_eq
      cases t <;> simp [guessCoset] <;> omega
    · cases t <;> simp [guessSel]
  refine ⟨[2 ^ 57, 2], c, by simp [List.prod], by simp [List.prod], hcost.trans hsize,
    fun w => ?_⟩
  obtain ⟨c', δ, hcδ⟩ := hsurj (w.extractLsb' 5 59)
  have hδ : consistent (decorationSeed w 1 0) (candidate c' δ) = true := by
    rw [consistent, hcδ, hworld]
    exact beq_self_eq_true _
  obtain ⟨t, ht⟩ := hpc _ δ hδ (htri _ c')
  obtain ⟨g, hg1, hg2⟩ := hguess c' t
  exact ⟨g, by rw [hspec, hg1, hg2, twoOfFour, ht, hcδ]⟩
-- [END_PROOF]