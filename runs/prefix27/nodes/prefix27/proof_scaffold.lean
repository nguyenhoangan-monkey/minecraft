-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Reference
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
set_option maxHeartbeats 4000000

/-!
# Seed recovery from state observations via 27-bit prefixes

Statements from the note "Minecraft seed recovery from state observations". The world seed `s`
is turned into the xoroshiro128++ state `(L, H) = xSetSeed s` by two SplitMix64 calls on
`x = s ⊕ S` and `X = x + G`. In the note's notation

  `a = x ⊕ (x ≫ 30)`, `b = a·M1`, `c = b ⊕ (b ≫ 27)`, `d = c·M2`, `L = J d`,

and likewise `A, B, C, D, H` from `X`, where `J z = z ⊕ (z ≫ 31)`.

The note enumerates the pairs `(a mod 2²⁷, A mod 2²⁷)` with a small carry automaton, then uses
the observation to read off `d mod 2^r₁` and `D mod 2^r₂` (up to a few guessed bits), which
pins down `a mod 2^(27+r₁)` and `A mod 2^(27+r₂)`. "The low `n` bits of `v`" is written
`v.setWidth n` throughout.
-/

/-! ## SplitMix64 pieces -/

/-- The xorshift `z ↦ z ⊕ (z ≫ k)`. SplitMix64 uses it with `k = 30, 27, 31`; the note's `J`
is `xorShift 31`. -/
def xorShift (k : Nat) (z : u64) : u64 := z ^^^ (z >>> k)

/-- The note's `a`: the first SplitMix64 input `x = s ⊕ S` after its first xorshift. -/
def aLo (s : u64) : u64 := xorShift 30 (s ^^^ kSilver)

/-- The note's `A`: the second SplitMix64 input `X = x + G` after its first xorshift. -/
def aHi (s : u64) : u64 := xorShift 30 ((s ^^^ kSilver) + kGolden)

/-- The middle of SplitMix64, `a ↦ d = c·M2` with `b = a·M1` and `c = b ⊕ (b ≫ 27)`.
So `mix64 x = J (mixTail (x ⊕ (x ≫ 30)))`, and `xSetSeed s = (J (mixTail (aLo s)),
J (mixTail (aHi s)))`. -/
def mixTail (a : u64) : u64 := xorShift 27 (a * kMix1) * kMix2

/-! ## The note's carry automaton

Write `kᵢ` for the carry into bit `i` of `x + G`. Then `Xᵢ = xᵢ ⊕ Gᵢ ⊕ kᵢ`, so bit `i` of the
pair `(a, A)` depends only on `(xᵢ, xᵢ₊₃₀)` and the carry pair `(kᵢ, kᵢ₊₃₀)`. The automaton reads
`(aᵢ, Aᵢ)` for `i = 0, …, 26` and keeps the set of carry pairs that are still consistent with
what it has read. A carry pair is written `(kᵢ, kᵢ₊₃₀)` as a `Bool × Bool`. -/

/-- The carry out of one bit of an adder with inputs `x`, `g` and carry-in `k`: it is set when at
least two of the three are set, i.e. `⌊(x + g + k) / 2⌋`. -/
def carryOut (x g k : Bool) : Bool := (x && g) || (x && k) || (g && k)

/-- What happens at bit position `i` for carry pair `k = (kᵢ, kᵢ₊₃₀)` and guessed input bits
`xb = (xᵢ, xᵢ₊₃₀)`. The first component is the emitted pair `(aᵢ, Aᵢ)`, where
`aᵢ = xᵢ ⊕ xᵢ₊₃₀` and `Aᵢ = Xᵢ ⊕ Xᵢ₊₃₀`; the second is the next carry pair
`(kᵢ₊₁, kᵢ₊₃₁)`. -/
def carryTransition (i : Nat) (k xb : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  let gLo := kGolden.getLsbD i
  let gHi := kGolden.getLsbD (i + 30)
  ((xb.1 ^^ xb.2, (xb.1 ^^ gLo ^^ k.1) ^^ (xb.2 ^^ gHi ^^ k.2)),
   (carryOut xb.1 gLo k.1, carryOut xb.2 gHi k.2))

/-- One step of the automaton: from the set `K` of possible carry pairs at bit `i`, keep every
choice of `(xᵢ, xᵢ₊₃₀)` that emits the observed pair `aA = (aᵢ, Aᵢ)` and collect the carry pairs
these choices lead to. Grouping by the emitted pair rather than by `(xᵢ, xᵢ₊₃₀)` is what makes
the enumeration visit each prefix pair only once. -/
def carryStep (i : Nat) (K : Finset (Bool × Bool)) (aA : Bool × Bool) : Finset (Bool × Bool) :=
  ((K ×ˢ (Finset.univ : Finset (Bool × Bool))).filter
      fun kx => (carryTransition i kx.1 kx.2).1 = aA).image
    fun kx => (carryTransition i kx.1 kx.2).2

/-- The automaton's set after reading the lowest `n` bits of the prefix pair `(a, A)`. It starts
from `{(0, 0), (0, 1)}`: the addition has no carry into bit 0, but `k₃₀` is not yet known. -/
def carryRun (a A : BitVec 27) : Nat → Finset (Bool × Bool)
  | 0 => {(false, false), (false, true)}
  | n + 1 => carryStep n (carryRun a A n) (a.getLsbD n, A.getLsbD n)

/-- The prefix pairs the note's enumeration produces: those for which the automaton's set is
still nonempty after all 27 bits. Once the set is empty it stays empty, so these are exactly the
leaves of the note's recursion. -/
def paperAccepted : Finset (BitVec 27 × BitVec 27) :=
  Finset.univ.filter fun p => (carryRun p.1 p.2 27).Nonempty

/-! ## The example observation -/

/-- The bits of the new low state word that the example observes (20 bits). -/
def loMask : u64 := 0x07FD000003FE0001

/-- The bits of the new high state word that the example observes (44 bits). -/
def hiMask : u64 := 0xFEBFE03FFC7FD01F

/-- The state after one xoroshiro128++ step, taken from `next64`:
`(lo, hi) ↦ (rotl lo 49 ⊕ h ⊕ (h ≪ 21), rotl h 28)` with `h = hi ⊕ lo`. This map is linear over
GF(2), which is what lets the note treat the observation as a matrix. -/
def stateUpdate (st : u64 × u64) : u64 × u64 := (next64.run st).run.2

/-- The note's example observation `M (L, H)ᵀ` with `M = P T`: advance the state once, then keep
the bits selected by `loMask` and `hiMask`. The 64 observed bits are kept in place in the two
masked words, so no bit-packing order is needed. -/
def observe (st : u64 × u64) : u64 × u64 :=
  let st' := stateUpdate st
  (st'.1 &&& loMask, st'.2 &&& hiMask)

/-! ## The claims -/

/-- **Low-bit propagation** (note, p. 2). Since `c = b ⊕ (b ≫ 27)`, bit `i + 27` of `b` is
`bᵢ ⊕ cᵢ`, so the low 27 bits of `b` and the low `r` bits of `c` give the low `27 + r` bits of
`b`; as `M1` is odd, the same holds for `a`. The bound `r ≤ 37` keeps `27 + r` within the
word.

The second part is the step "the low `r` bits of `d` are equivalent to the low `r` bits of `c`":
multiplication by the odd constant `M2` is a bijection modulo `2^r`. Forwards, the low bits of a
product depend only on the low bits of the factors; backwards, multiplying by the inverse of `M2`
modulo `2^r` recovers `c` from `d`. -/
def LowBitPropagation : Prop :=
  (∀ r ≤ 37, ∀ a a' : u64,
      a.setWidth 27 = a'.setWidth 27 →
      (mixTail a).setWidth r = (mixTail a').setWidth r →
      a.setWidth (27 + r) = a'.setWidth (27 + r)) ∧
  (∀ (r : Nat) (c c' : u64),
      c.setWidth r = c'.setWidth r ↔ (c * kMix2).setWidth r = (c' * kMix2).setWidth r)

/-- **The note's enumeration.** It is complete: for every seed, the true carry pairs
`(kᵢ, kᵢ₊₃₀)` stay in the automaton's set, so the seed's prefix pair is accepted. And it
accepts exactly 42,235,816,407,968 ≈ 2^45.26 pairs, the figure given in the note. -/
def PaperEnumeration : Prop :=
  (∀ s : u64, ((aLo s).setWidth 27, (aHi s).setWidth 27) ∈ paperAccepted) ∧
  paperAccepted.card = 42235816407968

/-- **Exact prefix count.** Only 32,093,389,114,384 ≈ 2^44.87 pairs `(a mod 2²⁷, A mod 2²⁷)`
actually occur, the figure in the note's footnote. The automaton overcounts because it
forgets which value of `k₃₀` it started from: bits 27–29 of `G` are `111`, so `k₂₇ = 1` forces
`k₃₀ = 1`, and some accepted pairs are only reachable with a `k₃₀` that contradicts the final
`k₂₇`. -/
def ExactPrefixCount : Prop :=
  (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)).card =
    32093389114384

/-- **Example: the observation pins the low bits up to one guess.** For the example masks with
`r₁ = r₂ = 10`, the observation gives `R = rank Q − rank Q_high = 19` independent equations on
the 20 bits `d mod 2¹⁰`, `D mod 2¹⁰`, so at most `2^(20 − 19) = 2` values of these bits are
consistent with any observation. -/
def ExampleLowBitsPinned : Prop :=
  ∀ y : u64 × u64,
    ((Finset.univ.filter fun dD : u64 × u64 =>
        observe (xorShift 31 dD.1, xorShift 31 dD.2) = y).image
      fun dD => (dD.1.setWidth 10, dD.2.setWidth 10)).card ≤ 2

/-- **Example: end-to-end bound.** Seeds with the same observation have at most
`2 · 32,093,389,114,384` distinct pairs `(a mod 2³⁷, A mod 2³⁷)`: each such pair comes from one of
the occurring 27-bit prefix pairs together with one of the at most two choices of
`(d mod 2¹⁰, D mod 2¹⁰)`, by low-bit propagation with `r = 10`. The note's own bound
`2 · 42,235,816,407,968` follows since the true count is smaller. -/
def ExampleEndToEnd : Prop :=
  ∀ s : u64,
    ((Finset.univ.filter fun s' : u64 => observe (xSetSeed s') = observe (xSetSeed s)).image
      fun s' => ((aLo s').setWidth 37, (aHi s').setWidth 37)).card ≤ 2 * 32093389114384

/--
The claims of "Minecraft seed recovery from state observations": low bits of `a` propagate from
low bits of `d`; the note's carry automaton is complete and accepts 42,235,816,407,968 prefix
pairs; only 32,093,389,114,384 of them occur; and for the note's example observation, a seed's
observation leaves at most `2 · 32,093,389,114,384` candidates for `(a mod 2³⁷, A mod 2³⁷)`.
-/
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- `carryRun` started from an arbitrary set of carry pairs. (No docstring here: the immutable
-- header ends with a dangling docstring that attaches to the first declaration of this block.)
def carryRunFrom (K₀ : Finset (Bool × Bool)) (a A : BitVec 27) : Nat → Finset (Bool × Bool)
  | 0 => K₀
  | n + 1 => carryStep n (carryRunFrom K₀ a A n) (a.getLsbD n, A.getLsbD n)

/-- The prefix pair produced by `xl = x mod 2²⁷`, the bits `xh` of `x` at positions 30..56, and the carry
`c` into bit 30 of `x + G`. -/
def prefixMap (xl xh : BitVec 27) (c : Bool) : BitVec 27 × BitVec 27 :=
  (xl ^^^ xh,
   (xl + kGolden.setWidth 27) ^^^
     (xh + (kGolden >>> 30).setWidth 27 + (BitVec.ofBool c).setWidth 27))

/-- A deterministic automaton reading the bit pairs `(aᵢ, Aᵢ)`, `i = 0, 1, …`, of two `N`-bit words. -/
def autRun {S : Type} (δ : Nat → S → Bool × Bool → S) (s₀ : S) {N : Nat} (a A : BitVec N) :
    Nat → S
  | 0 => s₀
  | n + 1 => δ n (autRun δ s₀ a A n) (a.getLsbD n, A.getLsbD n)

/-- Add `c` to the count of state `s` in an association list. -/
def addEntry {S : Type} [DecidableEq S] (s : S) (c : Nat) : List (S × Nat) → List (S × Nat)
  | [] => [(s, c)]
  | e :: L => if e.1 = s then (e.1, e.2 + c) :: L else e :: addEntry s c L

/-- One level of the dynamic program: every entry `(s, c)` sends `c` to each of its four successors. -/
def dpStep {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (n : Nat) :
    List (S × Nat) → List (S × Nat)
  | [] => []
  | e :: L =>
    addEntry (δ n e.1 (false, false)) e.2 <| addEntry (δ n e.1 (false, true)) e.2 <|
      addEntry (δ n e.1 (true, false)) e.2 <| addEntry (δ n e.1 (true, true)) e.2 <|
        dpStep δ n L

/-- The dynamic-programming table after `n` levels: a list of (state, number of `n`-bit word pairs
reaching that state). -/
def dpTable {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (s₀ : S) :
    Nat → List (S × Nat)
  | 0 => [(s₀, 1)]
  | n + 1 => dpStep δ n (dpTable δ s₀ n)

/-- Total count of the entries whose state satisfies `P`. -/
def wcount {S : Type} (P : S → Bool) : List (S × Nat) → Nat
  | [] => 0
  | e :: L => (if P e.1 then e.2 else 0) + wcount P L

/-- The pair automaton `(R_false, R_true)`. -/
def pairStep (n : Nat) (s : Finset (Bool × Bool) × Finset (Bool × Bool)) (aA : Bool × Bool) :
    Finset (Bool × Bool) × Finset (Bool × Bool) :=
  (carryStep n s.1 aA, carryStep n s.2 aA)

/-- The start state of the pair automaton: `k₃₀ = false` in the first component, `k₃₀ = true` in the
second. -/
def pairStart : Finset (Bool × Bool) × Finset (Bool × Bool) := ({(false, false)}, {(false, true)})

/-- Paper acceptance read off the pair state: some carry pair survives. -/
def paperB (s : Finset (Bool × Bool) × Finset (Bool × Bool)) : Bool :=
  decide (s.1.Nonempty ∨ s.2.Nonempty)

/-- Exact occurrence read off the pair state: a run that started with `k₃₀ = true` survives, or a run
that started with `k₃₀ = false` survives with final `k₂₇ = false`. -/
def exactB (s : Finset (Bool × Bool) × Finset (Bool × Bool)) : Bool :=
  decide (s.2.Nonempty ∨ (false, false) ∈ s.1 ∨ (false, true) ∈ s.1)

/-- Parity of the set bits of a 64-bit word. -/
def parity64 (x : u64) : Bool := (List.range 64).foldr (fun i b => x.getLsbD i ^^ b) false

/-- A GF(2)-linear decoder: entry `(p, wl, wh)` sets bit `p` to `parity (wl &&& y.1) ⊕ parity (wh &&& y.2)`. -/
def decode (ms : List (Nat × u64 × u64)) (y : u64 × u64) : u64 :=
  ms.foldr (fun e acc =>
    (if parity64 (e.2.1 &&& y.1) ^^ parity64 (e.2.2 &&& y.2) then BitVec.twoPow 64 e.1 else 0) ^^^ acc) 0

/-- Parity masks reading bits 1..9 of `d` off the example observation. -/
def decLoMasks : List (Nat × u64 × u64) :=
  [(1, 0x0005000000020000, 0x0280200000005000), (2, 0x0008000000040000, 0x0400400000008000),
   (3, 0x0010000000080000, 0x0800800000010000), (4, 0x0020000000100000, 0x1001000000020000),
   (5, 0x0040000000200000, 0x2002000010040000), (6, 0x0080000000400000, 0x4004000020080000),
   (7, 0x0100000000800000, 0x8008000040100000), (8, 0x0200000001000000, 0x0010000080200001),
   (9, 0x0400000002000000, 0x0020000100400002)]

/-- Parity masks reading bits 0..9 of `D ⊕ (d &&& 1)` off the example observation. -/
def decHiMasks : List (Nat × u64 × u64) :=
  [(0, 0x0000000000000000, 0x0800000014000000), (1, 0x0005000000020000, 0x1280200028005000),
   (2, 0x0008000000040000, 0x2400400040008000), (3, 0x0010000000080000, 0x4800800080010000),
   (4, 0x0020000000100000, 0x9001000100020000), (5, 0x0040000000200000, 0x2002000210040001),
   (6, 0x0080000000400000, 0x4004000420080002), (7, 0x0100000000800000, 0x8008000840100004),
   (8, 0x0200000001000000, 0x0010001080200009), (9, 0x0400000002000000, 0x0020002100400012)]
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- [END_SUBGOALS]

-- [START_PROOF]
theorem prefix27 :
    LowBitPropagation ∧ PaperEnumeration ∧ ExactPrefixCount ∧ ExampleLowBitsPinned ∧
      ExampleEndToEnd :=
by
  /- Elaboration note. A proposition such as `t ∈ carryRunFrom K a A 27` or `p ∈ univ.filter _` gets
  whnf'd at default transparency when a term of that type is elaborated (`elabAppArgs` looks for
  trailing binders) and when it is the type of a named binder (`linter.constructorNameAsVariable`).
  That whnf evaluates the `Finset` itself: 27 nested levels of `carryStep`, or a list of `2^54`
  elements. So below such memberships only ever occur as goals and inside `simp`/`rw` rewrites,
  never as named hypotheses. -/
  /- s1: multiplying by an invertible 64-bit constant is a bijection modulo `2^r`. Forwards, the
  low `r` bits of a product only see the low `r` bits of the factors (for `r > 64`, `setWidth r`
  is injective); backwards, multiply by the inverse. -/
  have mul_setWidth_iff : ∀ (m m' : u64), m * m' = 1 → ∀ (r : Nat) (c c' : u64),
      c.setWidth r = c'.setWidth r ↔ (c * m).setWidth r = (c' * m).setWidth r := by
    intro m m' hm r c c'
    have F : ∀ (m c c' : u64), c.setWidth r = c'.setWidth r →
        (c * m).setWidth r = (c' * m).setWidth r := by
      intro m c c' h
      by_cases hr : r ≤ 64
      · rw [BitVec.setWidth_mul _ _ hr, BitVec.setWidth_mul _ _ hr, h]
      · have hc : c = c' := by
          apply BitVec.eq_of_toNat_eq
          have h' := congrArg BitVec.toNat h
          have hlt : 2 ^ 64 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (lt_of_lt_of_le c.isLt hlt),
            Nat.mod_eq_of_lt (lt_of_lt_of_le c'.isLt hlt)] at h'
          exact h'
        rw [hc]
    refine ⟨F m c c', fun h => ?_⟩
    simpa [BitVec.mul_assoc, hm] using F m' _ _ h
  /- s2: bit `27 + j` of `b` is `bⱼ ⊕ cⱼ` for `c = b ⊕ (b ≫ 27)`, so by strong induction on the
  bit position the low 27 bits of `b` and the low `r` bits of `c` give the low `27 + r` bits. -/
  have xorShift27_propagate : ∀ (r : Nat) (b b' : u64), b.setWidth 27 = b'.setWidth 27 →
      (xorShift 27 b).setWidth r = (xorShift 27 b').setWidth r →
      b.setWidth (27 + r) = b'.setWidth (27 + r) := by
    intro r b b' h27 hr
    have key : ∀ i, i < 27 + r → b.getLsbD i = b'.getLsbD i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        by_cases h : i < 27
        · have h1 := congrArg (fun x => x.getLsbD i) h27
          simpa [BitVec.getLsbD_setWidth, h] using h1
        · obtain ⟨j, rfl⟩ : ∃ j, i = 27 + j := ⟨i - 27, by omega⟩
          have h1 := congrArg (fun x => x.getLsbD j) hr
          simp only [xorShift, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
            BitVec.getLsbD_ushiftRight, show j < r by omega, decide_true, Bool.true_and] at h1
          rw [ih j (by omega) (by omega)] at h1
          simpa using h1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    exact key i hi
  /- s3: low-bit propagation. Both multipliers are invertible modulo `2^64` (closed products). -/
  have hM1 : kMix1 * 0x96DE1B173F119089#64 = 1 := by decide +kernel
  have hM2 : kMix2 * 0x319642B2D24D8EC3#64 = 1 := by decide +kernel
  have hLB : LowBitPropagation := by
    refine ⟨?_, fun r c c' => mul_setWidth_iff kMix2 _ hM2 r c c'⟩
    intro r _ a a' h27 hr
    -- `mixTail a = xorShift 27 (a * kMix1) * kMix2`: strip `kMix2`, propagate through the
    -- xorshift, then strip `kMix1`.
    have hc : (xorShift 27 (a * kMix1)).setWidth r = (xorShift 27 (a' * kMix1)).setWidth r :=
      (mul_setWidth_iff kMix2 _ hM2 r _ _).mpr hr
    have hb : (a * kMix1).setWidth 27 = (a' * kMix1).setWidth 27 :=
      (mul_setWidth_iff kMix1 _ hM1 27 a a').mp h27
    exact (mul_setWidth_iff kMix1 _ hM1 (27 + r) a a').mpr (xorShift27_propagate r _ _ hb hc)
  /- s6: the automaton's set is the union of the runs started from `k₃₀ = false` and from
  `k₃₀ = true`, and the pair automaton tracks both runs. -/
  have carryStep_union : ∀ (i : Nat) (K K' : Finset (Bool × Bool)) (aA : Bool × Bool),
      carryStep i (K ∪ K') aA = carryStep i K aA ∪ carryStep i K' aA := by
    intro i K K' aA
    unfold carryStep
    rw [Finset.union_product, Finset.filter_union, Finset.image_union]
  have carryRun_eq_union : ∀ (a A : BitVec 27) (n : Nat),
      carryRun a A n =
        carryRunFrom {(false, false)} a A n ∪ carryRunFrom {(false, true)} a A n := by
    intro a A n
    induction n with
    | zero => exact Finset.insert_eq _ _
    | succ n ih => simp only [carryRun, carryRunFrom, ih, carryStep_union]
  have autRun_pair : ∀ (a A : BitVec 27) (n : Nat),
      autRun pairStep pairStart a A n =
        (carryRunFrom {(false, false)} a A n, carryRunFrom {(false, true)} a A n) := by
    intro a A n
    induction n with
    | zero => rfl
    | succ n ih => simp only [autRun, carryRunFrom, pairStep, ih]
  /- s5: the automaton is the subset construction of the 27-bit adder pair. A carry pair `t`
  survives `n` steps of the run started from `{(false, g)}` iff some adder inputs `(xl, xh)`
  reproduce the low `n` bits of `(a, A)` and have carries `t` into bit `n`. Forwards, the witness
  is extended at bit `n` by the guessed input pair; carries only see lower bits. -/
  have mem_carryRunFrom_iff : ∀ (g : Bool) (a A : BitVec 27) (n : Nat), n ≤ 27 →
      ∀ (t : Bool × Bool), t ∈ carryRunFrom {(false, g)} a A n ↔
        ∃ xl xh : BitVec 27,
          (∀ i < n, a.getLsbD i = (prefixMap xl xh g).1.getLsbD i ∧
            A.getLsbD i = (prefixMap xl xh g).2.getLsbD i) ∧
          t = (BitVec.carry n xl (kGolden.setWidth 27) false,
            BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g) := by
    intro g a A n hn t
    -- (H1) one automaton step: `t` is reached from some `k ∈ K` by some guessed input pair `xb`
    have H1 : ∀ (i : Nat) (K : Finset (Bool × Bool)) (aA t : Bool × Bool),
        t ∈ carryStep i K aA ↔ ∃ k ∈ K, ∃ xb : Bool × Bool,
          (carryTransition i k xb).1 = aA ∧ (carryTransition i k xb).2 = t := by
      intro i K aA t
      simp only [carryStep, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨k, xb⟩, ⟨hk, he⟩, ht⟩
        exact ⟨k, hk, xb, he, ht⟩
      · rintro ⟨k, hk, xb, he, ht⟩
        exact ⟨(k, xb), ⟨hk, he⟩, ht⟩
    -- (H2) the bits of `prefixMap`
    have H2a : ∀ (xl xh : BitVec 27) (c : Bool) (i : Nat),
        (prefixMap xl xh c).1.getLsbD i = (xl.getLsbD i ^^ xh.getLsbD i) := by
      intro xl xh c i
      simp only [prefixMap, BitVec.getLsbD_xor]
    have H2b : ∀ (xl xh : BitVec 27) (c : Bool) (i : Nat), i < 27 →
        (prefixMap xl xh c).2.getLsbD i =
          ((xl.getLsbD i ^^ (kGolden.getLsbD i ^^ BitVec.carry i xl (kGolden.setWidth 27) false)) ^^
            (xh.getLsbD i ^^ (kGolden.getLsbD (i + 30) ^^
              BitVec.carry i xh ((kGolden >>> 30).setWidth 27) c))) := by
      intro xl xh c i hi
      simp only [prefixMap, BitVec.getLsbD_xor]
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add_add_bool hi]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
        Bool.true_and, Nat.add_comm 30 i]
    -- (H3) `carry i` only sees the bits below `i`
    have H3 : ∀ (i : Nat) (x x' y : BitVec 27) (c : Bool), (∀ j < i, x.getLsbD j = x'.getLsbD j) →
        BitVec.carry i x y c = BitVec.carry i x' y c := by
      intro i
      induction i with
      | zero => intro x x' y c _; simp
      | succ i ih =>
        intro x x' y c h
        rw [BitVec.carry_succ, BitVec.carry_succ, h i (by omega),
          ih x x' y c (fun j hj => h j (by omega))]
    -- (H4) replacing bit `n` of a 27-bit word
    have H4 : ∀ (x : BitVec 27) (n : Nat) (b : Bool), n < 27 →
        ∃ x' : BitVec 27, ∀ i, x'.getLsbD i = if i = n then b else x.getLsbD i := by
      intro x n b hn
      by_cases hb : x.getLsbD n = b
      · refine ⟨x, fun i => ?_⟩
        by_cases hi : i = n
        · subst hi; simp [hb]
        · simp [hi]
      · refine ⟨x ^^^ BitVec.twoPow 27 n, fun i => ?_⟩
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
        by_cases hi : i = n
        · subst hi
          cases b <;> cases h : x.getLsbD i <;> simp_all
        · simp [hi, Ne.symm hi]
    induction n generalizing t with
    | zero =>
      simp only [carryRunFrom, Finset.mem_singleton, BitVec.carry_zero]
      constructor
      · rintro rfl
        exact ⟨0, 0, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
      · rintro ⟨xl, xh, -, rfl⟩
        rfl
    | succ n ih =>
      rw [carryRunFrom, H1]
      constructor
      · rintro ⟨k, hk, xb, he, rfl⟩
        obtain ⟨xl, xh, hag, rfl⟩ := (ih (by omega) k).mp hk
        obtain ⟨xl', hxl'⟩ := H4 xl n xb.1 (by omega)
        obtain ⟨xh', hxh'⟩ := H4 xh n xb.2 (by omega)
        have hcl : BitVec.carry n xl' (kGolden.setWidth 27) false =
            BitVec.carry n xl (kGolden.setWidth 27) false :=
          H3 n _ _ _ _ (fun j hj => by rw [hxl']; simp [Nat.ne_of_lt hj])
        have hch : BitVec.carry n xh' ((kGolden >>> 30).setWidth 27) g =
            BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g :=
          H3 n _ _ _ _ (fun j hj => by rw [hxh']; simp [Nat.ne_of_lt hj])
        simp only [carryTransition, Prod.mk.injEq] at he
        refine ⟨xl', xh', fun i hi => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · have hcl' : BitVec.carry i xl' (kGolden.setWidth 27) false =
                BitVec.carry i xl (kGolden.setWidth 27) false :=
              H3 i _ _ _ _ (fun j hj => by rw [hxl']; simp [show j ≠ n by omega])
            have hch' : BitVec.carry i xh' ((kGolden >>> 30).setWidth 27) g =
                BitVec.carry i xh ((kGolden >>> 30).setWidth 27) g :=
              H3 i _ _ _ _ (fun j hj => by rw [hxh']; simp [show j ≠ n by omega])
            obtain ⟨h1, h2⟩ := hag i hi
            rw [H2a] at h1
            rw [H2b _ _ _ _ (by omega)] at h2
            rw [H2a, H2b _ _ _ _ (by omega), hcl', hch']
            simp only [hxl', hxh', show i ≠ n by omega, ite_false]
            exact ⟨h1, h2⟩
          · rw [H2a, H2b _ _ _ _ (by omega), hcl, hch, ← he.1, ← he.2]
            simp only [hxl', hxh', ite_true, Bool.xor_assoc, and_self]
        · simp only [carryTransition, BitVec.carry_succ, hxl', hxh', hcl, hch, ite_true,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show n < 27 by omega, decide_true,
            Bool.true_and, Nat.add_comm 30 n]
          rfl
      · rintro ⟨xl, xh, hag, rfl⟩
        refine ⟨(BitVec.carry n xl (kGolden.setWidth 27) false,
            BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g),
          (ih (by omega) _).mpr ⟨xl, xh, fun i hi => hag i (by omega), rfl⟩,
          (xl.getLsbD n, xh.getLsbD n), ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := hag n (by omega)
          rw [h1, h2, H2a, H2b _ _ _ _ (by omega)]
          simp only [carryTransition, Bool.xor_assoc]
        · simp only [carryTransition, BitVec.carry_succ, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, show n < 27 by omega, decide_true, Bool.true_and,
            Nat.add_comm 30 n]
          rfl
  /- The automaton semantics at the full width `n = 27`: a carry pair survives in the run started
  from `k₃₀ = g` exactly when some 27-bit adder inputs `(xl, xh)` produce the pair `(a, A)` with
  final carries equal to it. At full width, agreement on all 27 bits is equality. -/
  have mem_run27 : ∀ (g : Bool) (a A : BitVec 27) (t : Bool × Bool),
      t ∈ carryRunFrom {(false, g)} a A 27 ↔
        ∃ xl xh : BitVec 27, prefixMap xl xh g = (a, A) ∧
          t = (BitVec.carry 27 xl (kGolden.setWidth 27) false,
            BitVec.carry 27 xh ((kGolden >>> 30).setWidth 27) g) := by
    intro g a A t
    rw [mem_carryRunFrom_iff g a A 27 le_rfl t]
    constructor
    · rintro ⟨xl, xh, hag, rfl⟩
      refine ⟨xl, xh, Prod.ext ?_ ?_, rfl⟩
      · exact BitVec.eq_of_getLsbD_eq fun i hi => (hag i hi).1.symm
      · exact BitVec.eq_of_getLsbD_eq fun i hi => (hag i hi).2.symm
    · rintro ⟨xl, xh, h, rfl⟩
      refine ⟨xl, xh, fun i _ => ?_, rfl⟩
      rw [h]
      exact ⟨rfl, rfl⟩
  /- s4: the 64-bit -> 27-bit reduction. With `x = s ⊕ S`, the prefix pair is `prefixMap` of the
  low 27 bits of `x`, its 27 bits from position 30, and the carry `c` into bit 30 of `x + G`
  (bitwise carry-chain identity `hK`). Bits 27..29 of `G` are set, so a carry into bit 27 forces
  `c = 1`: the triple is valid. Conversely a valid triple is realized by
  `x = xl + 2^27 c + 2^30 xh`. -/
  have seedPrefix_image_eq :
      (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) =
      ((Finset.univ : Finset (BitVec 27 × BitVec 27 × Bool)).filter fun t =>
          t.2.2 = true ∨ BitVec.carry 27 t.1 (kGolden.setWidth 27) false = false).image
        fun t => prefixMap t.1 t.2.1 t.2.2 := by
    have hK : ∀ x : u64, ((xorShift 30 x).setWidth 27, (xorShift 30 (x + kGolden)).setWidth 27) =
        prefixMap (x.setWidth 27) ((x >>> 30).setWidth 27) (BitVec.carry 30 x kGolden false) := by
      intro x
      have hcarry : ∀ i, i ≤ 27 → BitVec.carry (30 + i) x kGolden false =
          BitVec.carry i ((x >>> 30).setWidth 27) ((kGolden >>> 30).setWidth 27)
            (BitVec.carry 30 x kGolden false) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi
          rw [show 30 + (i + 1) = (30 + i) + 1 by omega, BitVec.carry_succ, BitVec.carry_succ,
            ← ih (by omega)]
          simp [BitVec.getLsbD_ushiftRight, show i < 27 by omega]
      have hhi : ((x + kGolden) >>> 30).setWidth 27 = (x >>> 30).setWidth 27 +
          (kGolden >>> 30).setWidth 27 +
          (BitVec.ofBool (BitVec.carry 30 x kGolden false)).setWidth 27 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_add_add_bool hi, ← hcarry i (by omega)]
        simp [BitVec.getLsbD_ushiftRight, hi, BitVec.getLsbD_add (show 30 + i < 64 by omega)]
      unfold xorShift prefixMap
      rw [BitVec.setWidth_xor, BitVec.setWidth_xor, BitVec.setWidth_add _ _ (by omega), hhi]
    have hg : kGolden.toNat = 11400714819323198485 := rfl
    have hc27 : ∀ x : u64, BitVec.carry 27 (x.setWidth 27) (kGolden.setWidth 27) false =
        BitVec.carry 27 x kGolden false := by
      intro x
      simp only [BitVec.carry, BitVec.toNat_setWidth, Nat.mod_mod]
    have hc30 : ∀ x : u64, BitVec.carry 27 x kGolden false = true →
        BitVec.carry 30 x kGolden false = true := by
      intro x h
      have e : BitVec.carry 30 x kGolden false = (x.getLsbD 29).atLeastTwo (kGolden.getLsbD 29)
          ((x.getLsbD 28).atLeastTwo (kGolden.getLsbD 28)
            ((x.getLsbD 27).atLeastTwo (kGolden.getLsbD 27) (BitVec.carry 27 x kGolden false))) := by
        rw [← BitVec.carry_succ, ← BitVec.carry_succ, ← BitVec.carry_succ]
      have g27 : kGolden.getLsbD 27 = true := by decide
      have g28 : kGolden.getLsbD 28 = true := by decide
      have g29 : kGolden.getLsbD 29 = true := by decide
      rw [e, h, g27, g28, g29]
      simp [Bool.atLeastTwo]
    ext ⟨a, A⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨((s ^^^ kSilver).setWidth 27, ((s ^^^ kSilver) >>> 30).setWidth 27,
        BitVec.carry 30 (s ^^^ kSilver) kGolden false), ?_, ?_⟩
      · show BitVec.carry 30 (s ^^^ kSilver) kGolden false = true ∨
          BitVec.carry 27 ((s ^^^ kSilver).setWidth 27) (kGolden.setWidth 27) false = false
        rw [hc27]
        cases h : BitVec.carry 27 (s ^^^ kSilver) kGolden false
        · exact Or.inr rfl
        · exact Or.inl (hc30 _ h)
      · rw [← hs]
        exact (hK (s ^^^ kSilver)).symm
    · rintro ⟨⟨xl, xh, c⟩, hv, hpm⟩
      have hxl : xl.toNat < 134217728 := xl.isLt
      have hxh : xh.toNat < 134217728 := xh.isLt
      have hx : (BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat) ^^^
          kSilver) ^^^ kSilver =
          BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat) := by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have e1 : (BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat)).setWidth 27
          = xl := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
        cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      have e2 : ((BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat)) >>>
          30).setWidth 27 = xh := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, Nat.reducePow]
        cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      have e3 : BitVec.carry 30
          (BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat)) kGolden false
          = c := by
        have h27 : c = true ∨ xl.toNat + 122321941 < 134217728 := by
          rcases hv with hv | hv
          · exact Or.inl hv
          · right
            simp only [BitVec.carry, BitVec.toNat_setWidth, hg, Nat.reducePow, Nat.reduceMod,
              Bool.toNat_false, Nat.add_zero, decide_eq_false_iff_not, Nat.not_le] at hv
            omega
        cases c
        · have h27' : xl.toNat + 122321941 < 134217728 := h27.resolve_left (by simp)
          simp only [BitVec.carry, BitVec.toNat_ofNat, hg, Nat.reducePow, Nat.reduceMod,
            Bool.toNat_false, Nat.add_zero, Nat.mul_zero, decide_eq_false_iff_not, Nat.not_le]
          omega
        · simp only [BitVec.carry, BitVec.toNat_ofNat, hg, Nat.reducePow, Nat.reduceMod,
            Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.mul_one, decide_eq_true_eq]
          omega
      refine ⟨BitVec.ofNat 64 (xl.toNat + 134217728 * c.toNat + 1073741824 * xh.toNat) ^^^ kSilver,
        ?_⟩
      rw [← hpm]
      unfold aLo aHi
      rw [hx, hK, e1, e2, e3]
  /- Every seed's prefix pair is `prefixMap xl xh c` for some adder triple (from s4). -/
  have hpre : ∀ s : u64, ∃ (xl xh : BitVec 27) (c : Bool),
      prefixMap xl xh c = ((aLo s).setWidth 27, (aHi s).setWidth 27) := by
    intro s
    have key := congrArg (fun F => ((aLo s).setWidth 27, (aHi s).setWidth 27) ∈ F)
      seedPrefix_image_eq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at key
    obtain ⟨⟨xl, xh, c⟩, -, hpm⟩ := key.mp ⟨s, rfl⟩
    exact ⟨xl, xh, c, hpm⟩
  /- s8: counting through a dynamic program. For a deterministic automaton reading bit pairs, the
  number of `N`-bit word pairs whose final state satisfies `P` is the weighted count of
  `dpTable` at level `N`. Induction on `N` (for all `P`): an `(N+1)`-bit pair is a top bit pair
  `(b, B)` on top of an `N`-bit pair, whose run it extends by one step `δ N · (b, B)`. -/
  have card_filter_autRun : ∀ {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (s₀ : S)
      (P : S → Bool) (N : Nat),
      (Finset.univ.filter fun p : BitVec N × BitVec N => P (autRun δ s₀ p.1 p.2 N) = true).card =
        wcount P (dpTable δ s₀ N) := by
    intro S _ δ s₀ P N
    -- (D1) adding an entry adds its count to the weight
    have D1 : ∀ (P : S → Bool) (s : S) (c : Nat) (L : List (S × Nat)),
        wcount P (addEntry s c L) = (if P s then c else 0) + wcount P L := by
      intro P s c L
      induction L with
      | nil => simp [addEntry, wcount]
      | cons e L ih =>
        by_cases h : e.1 = s
        · subst h
          simp only [addEntry, wcount, ite_true]
          cases P e.1 <;> simp <;> omega
        · simp only [addEntry, h, ite_false, wcount, ih]
          omega
    -- (D2) one DP level sends each weight to the four successor states
    have D2 : ∀ (P : S → Bool) (n : Nat) (L : List (S × Nat)), wcount P (dpStep δ n L) =
        wcount (fun s => P (δ n s (false, false))) L + wcount (fun s => P (δ n s (false, true))) L +
          wcount (fun s => P (δ n s (true, false))) L + wcount (fun s => P (δ n s (true, true))) L := by
      intro P n L
      induction L with
      | nil => simp [dpStep, wcount]
      | cons e L ih =>
        simp only [dpStep, D1, ih, wcount]
        omega
    -- (D3) prepending a top bit does not change the first `N` steps of the run
    have D3 : ∀ (N : Nat) (a A : BitVec N) (b B : Bool),
        autRun δ s₀ (BitVec.cons b a) (BitVec.cons B A) (N + 1) = δ N (autRun δ s₀ a A N) (b, B) := by
      intro N a A b B
      have h : ∀ k, k ≤ N → autRun δ s₀ (BitVec.cons b a) (BitVec.cons B A) k = autRun δ s₀ a A k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          simp only [autRun, ih (by omega), BitVec.getLsbD_cons, show k ≠ N by omega, ite_false]
      simp only [autRun, h N le_rfl, BitVec.getLsbD_cons, ite_true]
    -- (D5) splitting a count over `Bool × Y` by the first coordinate
    have D5 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Q : Bool × Y → Prop) [DecidablePred Q],
        (Finset.univ.filter Q).card =
          (Finset.univ.filter fun y => Q (false, y)).card +
            (Finset.univ.filter fun y => Q (true, y)).card := by
      intro Y _ _ Q _
      have inj : ∀ b : Bool, Function.Injective fun y : Y => (b, y) :=
        fun b _ _ h => (Prod.mk.inj h).2
      have h : Finset.univ.filter Q =
          (Finset.univ.filter fun y => Q (false, y)).image (fun y => (false, y)) ∪
            (Finset.univ.filter fun y => Q (true, y)).image (fun y => (true, y)) := by
        ext ⟨b, y⟩
        cases b <;> simp
      rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (inj false),
        Finset.card_image_of_injective _ (inj true)]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨y1, -, rfl⟩ := hp1
      obtain ⟨y2, -, h2⟩ := hp2
      exact absurd (congrArg Prod.fst h2) (by simp)
    induction N generalizing P with
    | zero =>
      have hu : (Finset.univ : Finset (BitVec 0 × BitVec 0)).card = 1 := by decide
      by_cases h : P s₀ = true
      · have e : (Finset.univ.filter fun p : BitVec 0 × BitVec 0 =>
            P (autRun δ s₀ p.1 p.2 0) = true) = Finset.univ := Finset.filter_true_of_mem fun _ _ => h
        rw [e, hu]
        simp [dpTable, wcount, h]
      · have e : (Finset.univ.filter fun p : BitVec 0 × BitVec 0 =>
            P (autRun δ s₀ p.1 p.2 0) = true) = ∅ := Finset.filter_false_of_mem fun _ _ => h
        rw [e, Finset.card_empty]
        simp [dpTable, wcount, h]
    | succ N ih =>
      have step : ∀ σ : Bool × Bool,
          (Finset.univ.filter fun p : BitVec N × BitVec N =>
            P (δ N (autRun δ s₀ p.1 p.2 N) σ) = true).card =
          wcount (fun s => P (δ N s σ)) (dpTable δ s₀ N) := fun σ => ih (fun s => P (δ N s σ))
      have e : (Finset.univ.filter fun p : BitVec (N + 1) × BitVec (N + 1) =>
            P (autRun δ s₀ p.1 p.2 (N + 1)) = true).card =
          (Finset.univ.filter fun q : Bool × Bool × (BitVec N × BitVec N) =>
            P (δ N (autRun δ s₀ q.2.2.1 q.2.2.2 N) (q.1, q.2.1)) = true).card := by
        refine Finset.card_nbij' (fun p => (p.1.msb, p.2.msb, p.1.setWidth N, p.2.setWidth N))
          (fun q => (BitVec.cons q.1 q.2.2.1, BitVec.cons q.2.1 q.2.2.2)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
          rw [← D3, BitVec.cons_msb_setWidth, BitVec.cons_msb_setWidth]
          exact hp
        · intro q hq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
          rw [D3]
          exact hq
        · intro p _
          simp
        · intro q _
          simp
      rw [e, D5, D5, D5]
      simp only
      rw [step, step, step, step, dpTable, D2]
      omega
  /- s9: the two weighted counts of the pair-state table at level 27 (at most 9 states per level),
  evaluated by the kernel. -/
  have dpTable_pair_values : wcount paperB (dpTable pairStep pairStart 27) = 42235816407968 ∧
      wcount exactB (dpTable pairStep pairStart 27) = 32093389114384 := by
    decide +kernel
  /- s10: the paper count is the DP count for the predicate `paperB`. -/
  have hPaperEq : paperAccepted = Finset.univ.filter fun p : BitVec 27 × BitVec 27 =>
      paperB (autRun pairStep pairStart p.1 p.2 27) = true := by
    unfold paperAccepted
    apply Finset.filter_congr
    intro p _
    rw [autRun_pair, carryRun_eq_union, Finset.union_nonempty]
    simp [paperB]
  /- s7 + s10. Completeness: a seed's prefix pair is `prefixMap xl xh c` for its own adder triple,
  whose final carries survive in the run started from `k₃₀ = c`, and `carryRun` is the union of
  both runs. -/
  have hPaper : PaperEnumeration := by
    refine ⟨fun s => ?_, ?_⟩
    · simp only [paperAccepted, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [carryRun_eq_union, Finset.union_nonempty]
      simp only [Finset.Nonempty, mem_run27]
      -- (`obtain` only now: `cases` would otherwise whnf the membership goal.)
      obtain ⟨xl, xh, c, hpm⟩ := hpre s
      cases c
      · exact Or.inl ⟨_, xl, xh, hpm, rfl⟩
      · exact Or.inr ⟨_, xl, xh, hpm, rfl⟩
    · rw [hPaperEq, card_filter_autRun, dpTable_pair_values.1]
  /- s11: the occurring prefix pairs are those the pair automaton accepts with `exactB`: a valid
  triple with `c = 1` leaves a carry pair in the `k₃₀ = true` run, and one with `c = 0` (hence
  `k₂₇ = 0`) leaves a pair `(false, _)` in the `k₃₀ = false` run; conversely each of these comes
  from a valid triple. -/
  have hExactEq : (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) =
      Finset.univ.filter fun p : BitVec 27 × BitVec 27 =>
        exactB (autRun pairStep pairStart p.1 p.2 27) = true := by
    rw [seedPrefix_image_eq]
    ext ⟨a, A⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, autRun_pair,
      exactB, decide_eq_true_eq]
    simp only [Finset.Nonempty, mem_run27]
    constructor
    · rintro ⟨⟨xl, xh, c⟩, hv, hpm⟩
      cases c with
      | true => exact Or.inl ⟨_, xl, xh, hpm, rfl⟩
      | false =>
        have h27 : BitVec.carry 27 xl (kGolden.setWidth 27) false = false := by
          simpa using hv
        cases hk : BitVec.carry 27 xh ((kGolden >>> 30).setWidth 27) false
        · exact Or.inr (Or.inl ⟨xl, xh, hpm, by rw [h27, hk]⟩)
        · exact Or.inr (Or.inr ⟨xl, xh, hpm, by rw [h27, hk]⟩)
    · rintro (⟨t, xl, xh, hpm, -⟩ | ⟨xl, xh, hpm, hk⟩ | ⟨xl, xh, hpm, hk⟩)
      · exact ⟨(xl, xh, true), Or.inl rfl, hpm⟩
      · exact ⟨(xl, xh, false), Or.inr (congrArg Prod.fst hk).symm, hpm⟩
      · exact ⟨(xl, xh, false), Or.inr (congrArg Prod.fst hk).symm, hpm⟩
  /- s12: the exact count is the DP count for the predicate `exactB`. -/
  have hExact : ExactPrefixCount := by
    unfold ExactPrefixCount
    rw [hExactEq, card_filter_autRun, dpTable_pair_values.2]
  /- s13: the decoder certificate. Both sides of each identity are GF(2)-linear in `(d, D)`: the
  observation is built from xors, shifts, rotations and masks, and the decoder from parities of
  masked words. A linear map on 64-bit words that vanishes on the 64 unit vectors vanishes, so it
  suffices to check the 4 × 64 unit-vector instances, which the kernel evaluates. -/
  have decode_observe : ∀ d D : u64,
      d &&& 0x3FE = decode decLoMasks (observe (xorShift 31 d, xorShift 31 D)) ∧
        (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks (observe (xorShift 31 d, xorShift 31 D)) := by
    intro d D
    -- xor rearrangements and distributivity
    have bxx : ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e)) = ((a ^^ c) ^^ (b ^^ e)) := by decide
    have xx : ∀ a b c e : u64, (a ^^^ b) ^^^ (c ^^^ e) = (a ^^^ c) ^^^ (b ^^^ e) := by
      intro a b c e
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_xor]
      exact bxx _ _ _ _
    have and_xor : ∀ x y m : u64, (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
      intro x y m
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
    have and_xor' : ∀ m x y : u64, m &&& (x ^^^ y) = (m &&& x) ^^^ (m &&& y) := by
      intro m x y
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]
    -- the observation map is GF(2)-linear
    have xs_xor : ∀ (k : Nat) (x y : u64), xorShift k (x ^^^ y) = xorShift k x ^^^ xorShift k y := by
      intro k x y
      simp only [xorShift, BitVec.ushiftRight_xor_distrib]
      exact xx _ _ _ _
    have rotl_xor : ∀ (r : Nat) (x y : u64), r < 64 → rotl (x ^^^ y) r = rotl x r ^^^ rotl y r := by
      intro r x y hr
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [rotl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_xor]
      by_cases h : i < r
      · simp [h]
      · have e : ∀ z : u64, z.getLsbD (64 - r + i) = false :=
          fun z => BitVec.getLsbD_of_ge z _ (by omega)
        simp [h, hi, e]
    have hsu : ∀ lo hi : u64, stateUpdate (lo, hi) =
        (rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21), rotl (hi ^^^ lo) 28) := fun _ _ => rfl
    have OA : ∀ lo hi lo' hi' : u64, observe (lo ^^^ lo', hi ^^^ hi') =
        ((observe (lo, hi)).1 ^^^ (observe (lo', hi')).1,
          (observe (lo, hi)).2 ^^^ (observe (lo', hi')).2) := by
      intro lo hi lo' hi'
      simp only [observe, hsu]
      rw [xx hi hi' lo lo', rotl_xor 49 _ _ (by omega), rotl_xor 28 _ _ (by omega),
        BitVec.shiftLeft_xor_distrib (hi ^^^ lo) (hi' ^^^ lo') 21]
      refine Prod.ext ?_ ?_ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right,
          Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
    -- the decoder is GF(2)-linear
    have par_xor : ∀ x y : u64, parity64 (x ^^^ y) = (parity64 x ^^ parity64 y) := by
      intro x y
      unfold parity64
      generalize List.range 64 = l
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.foldr_cons]
        rw [ih, BitVec.getLsbD_xor]
        exact bxx _ _ _ _
    have ite_xor : ∀ (b b' : Bool) (T : u64), (if (b ^^ b') = true then T else 0) =
        (if b = true then T else 0) ^^^ (if b' = true then T else 0) := by
      intro b b' T
      cases b <;> cases b' <;> simp
    have DA : ∀ (ms : List (Nat × u64 × u64)) (y y' : u64 × u64),
        decode ms (y.1 ^^^ y'.1, y.2 ^^^ y'.2) = decode ms y ^^^ decode ms y' := by
      intro ms y y'
      induction ms with
      | nil => simp [decode]
      | cons e ms ih =>
        have hc : ∀ z : u64 × u64, decode (e :: ms) z =
            (if (parity64 (e.2.1 &&& z.1) ^^ parity64 (e.2.2 &&& z.2)) = true
              then BitVec.twoPow 64 e.1 else 0) ^^^ decode ms z := fun _ => rfl
        rw [hc, hc, hc, ih]
        simp only [and_xor', par_xor]
        rw [bxx, ite_xor]
        exact xx _ _ _ _
    -- an additive map on 64-bit words that kills the unit vectors is zero
    have ext0 : ∀ F : u64 → u64, (∀ x y, F (x ^^^ y) = F x ^^^ F y) →
        (∀ k < 64, F (BitVec.twoPow 64 k) = 0) → ∀ x, F x = 0 := by
      intro F hadd hunit x
      have h0 : F 0 = 0 := by simpa using hadd 0 0
      have step : ∀ n, n ≤ 64 → F ((x.setWidth n).setWidth 64) = 0 := by
        intro n
        induction n with
        | zero =>
          intro _
          have e : (x.setWidth 0).setWidth 64 = 0 := by
            apply BitVec.eq_of_getLsbD_eq
            intro i _
            simp
          rw [e, h0]
        | succ n ih =>
          intro hn
          by_cases hx : x.getLsbD n = true
          · have e : (x.setWidth (n + 1)).setWidth 64 =
                (x.setWidth n).setWidth 64 ^^^ BitVec.twoPow 64 n := by
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, hi,
                decide_true, Bool.true_and, show n < 64 by omega]
              by_cases hin : i < n
              · simp [hin, show i < n + 1 by omega, show n ≠ i by omega]
              · by_cases hieq : i = n
                · subst hieq
                  simp [hx]
                · simp [show ¬ i < n + 1 by omega, hin, Ne.symm hieq]
            rw [e, hadd, ih (by omega), hunit n (by omega)]
            simp
          · have e : (x.setWidth (n + 1)).setWidth 64 = (x.setWidth n).setWidth 64 := by
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
              by_cases hin : i < n
              · simp [hin, show i < n + 1 by omega]
              · by_cases hieq : i = n
                · subst hieq
                  simp [hx]
                · simp [show ¬ i < n + 1 by omega, hin]
            rw [e, ih (by omega)]
      have := step 64 le_rfl
      rwa [BitVec.setWidth_eq, BitVec.setWidth_eq] at this
    -- linear maps agreeing with the decoder on unit vectors agree everywhere
    have key : ∀ (L : u64 → u64 → u64) (ms : List (Nat × u64 × u64)),
        (∀ d d' D D', L (d ^^^ d') (D ^^^ D') = L d D ^^^ L d' D') →
        (∀ k < 64, L (BitVec.twoPow 64 k) 0 ^^^
              decode ms (observe (xorShift 31 (BitVec.twoPow 64 k), xorShift 31 0)) = 0 ∧
            L 0 (BitVec.twoPow 64 k) ^^^
              decode ms (observe (xorShift 31 0, xorShift 31 (BitVec.twoPow 64 k))) = 0) →
        ∀ d D, L d D = decode ms (observe (xorShift 31 d, xorShift 31 D)) := by
      intro L ms hL hunit d D
      have hΔ : ∀ d d' D D', L (d ^^^ d') (D ^^^ D') ^^^
            decode ms (observe (xorShift 31 (d ^^^ d'), xorShift 31 (D ^^^ D'))) =
          (L d D ^^^ decode ms (observe (xorShift 31 d, xorShift 31 D))) ^^^
            (L d' D' ^^^ decode ms (observe (xorShift 31 d', xorShift 31 D'))) := by
        intro d d' D D'
        rw [hL, xs_xor, xs_xor, OA, DA]
        exact xx _ _ _ _
      have hF := ext0 (fun x => L x 0 ^^^ decode ms (observe (xorShift 31 x, xorShift 31 0)))
        (fun x y => by simpa using hΔ x y 0 0) (fun k hk => (hunit k hk).1)
      have hG := ext0 (fun x => L 0 x ^^^ decode ms (observe (xorShift 31 0, xorShift 31 x)))
        (fun x y => by simpa using hΔ 0 0 x y) (fun k hk => (hunit k hk).2)
      have hF' : L d 0 ^^^ decode ms (observe (xorShift 31 d, xorShift 31 0)) = 0 := hF d
      have hG' : L 0 D ^^^ decode ms (observe (xorShift 31 0, xorShift 31 D)) = 0 := hG D
      have h1 : L d D ^^^ decode ms (observe (xorShift 31 d, xorShift 31 D)) =
          (L d 0 ^^^ decode ms (observe (xorShift 31 d, xorShift 31 0))) ^^^
            (L 0 D ^^^ decode ms (observe (xorShift 31 0, xorShift 31 D))) := by
        have h := hΔ d 0 0 D
        have e1 : d ^^^ (0 : u64) = d := by simp
        have e2 : (0 : u64) ^^^ D = D := by simp
        rwa [e1, e2] at h
      have h2 : L d D ^^^ decode ms (observe (xorShift 31 d, xorShift 31 D)) = 0 := by
        rw [h1, hF', hG']
        simp
      exact BitVec.xor_eq_zero_iff.mp h2
    have hunits : ∀ k < 64,
        (BitVec.twoPow 64 k &&& 0x3FE) ^^^
            decode decLoMasks (observe (xorShift 31 (BitVec.twoPow 64 k), xorShift 31 0)) = 0 ∧
          (0 &&& 0x3FE) ^^^
            decode decLoMasks (observe (xorShift 31 0, xorShift 31 (BitVec.twoPow 64 k))) = 0 ∧
          ((0 ^^^ (BitVec.twoPow 64 k &&& 1)) &&& 0x3FF) ^^^
            decode decHiMasks (observe (xorShift 31 (BitVec.twoPow 64 k), xorShift 31 0)) = 0 ∧
          ((BitVec.twoPow 64 k ^^^ (0 &&& 1)) &&& 0x3FF) ^^^
            decode decHiMasks (observe (xorShift 31 0, xorShift 31 (BitVec.twoPow 64 k))) = 0 := by
      decide +kernel
    refine ⟨key (fun d _ => d &&& 0x3FE) decLoMasks ?_ ?_ d D,
      key (fun d D => (D ^^^ (d &&& 1)) &&& 0x3FF) decHiMasks ?_ ?_ d D⟩
    · intro d d' _ _
      exact and_xor d d' _
    · exact fun k hk => ⟨(hunits k hk).1, (hunits k hk).2.1⟩
    · intro d d' D D'
      show ((D ^^^ D') ^^^ ((d ^^^ d') &&& 1)) &&& 0x3FF =
        ((D ^^^ (d &&& 1)) &&& 0x3FF) ^^^ ((D' ^^^ (d' &&& 1)) &&& 0x3FF)
      rw [and_xor d d' 1, xx D D' (d &&& 1) (d' &&& 1), and_xor]
    · exact fun k hk => ⟨(hunits k hk).2.2.1, (hunits k hk).2.2.2⟩
  /- s14: by the decoder, `(d mod 2¹⁰, D mod 2¹⁰)` is determined by the observation and the single
  bit `d &&& 1 ∈ {0, 1}`. -/
  have hone : ∀ i < 64, (1 : u64).getLsbD i = decide (i = 0) := by decide +kernel
  have hLoBits : ∀ i < 10, ∀ x : Bool,
      ((x && (0x3FE : u64).getLsbD i) ^^ (x && (1 : u64).getLsbD i)) = x := by decide +kernel
  have hHiBits : ∀ i < 10, ∀ x z : Bool,
      (((z ^^ (x && (1 : u64).getLsbD i)) && (0x3FF : u64).getLsbD i) ^^
        (x && (1 : u64).getLsbD i)) = z := by decide +kernel
  have hPinned : ExampleLowBitsPinned := by
    intro y
    have hsub : ((Finset.univ.filter fun dD : u64 × u64 =>
          observe (xorShift 31 dD.1, xorShift 31 dD.2) = y).image
            fun dD => (dD.1.setWidth 10, dD.2.setWidth 10)) ⊆
        ({0, 1} : Finset u64).image fun e : u64 =>
          ((decode decLoMasks y ^^^ e).setWidth 10, (decode decHiMasks y ^^^ e).setWidth 10) := by
      intro p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro ⟨⟨d, D⟩, hobs, rfl⟩
      have h₁ : d &&& 0x3FE = decode decLoMasks y :=
        (decode_observe d D).1.trans (congrArg _ hobs)
      have h₂ : (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks y :=
        (decode_observe d D).2.trans (congrArg _ hobs)
      rw [← h₁, ← h₂]
      refine ⟨d &&& 1, ?_, ?_⟩
      · cases h0 : d.getLsbD 0
        · left
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_and, hone i hi]
          rcases i with _ | i
          · simpa using h0
          · simp
        · right
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_and, hone i hi]
          rcases i with _ | i
          · simpa using h0
          · simp
      · refine Prod.ext ?_ ?_
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi,
            decide_true, Bool.true_and]
          exact hLoBits i hi _
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi,
            decide_true, Bool.true_and]
          exact hHiBits i hi _ _
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ({0, 1} : Finset u64).card := Finset.card_image_le
      _ ≤ 2 := Finset.card_le_two
  /- s15: the end-to-end bound. A seed `s'` in the observation class of `s` has its 37-bit pair
  determined (by low-bit propagation with `r = 10`) by its 27-bit prefix pair, which is one of the
  occurring ones, and the low 10 bits of its `d`, `D`, which are one of at most two values. -/
  have hEnd : ExampleEndToEnd := by
    /- Counting through a factorization: if `g` is determined by `h` on `T`, then `T.image g` is
    no larger than `T.image h` (the pairs `(h a, g a)` project onto both, injectively onto the
    first). -/
    have card_le_of_factor : ∀ {α β γ : Type} [DecidableEq β] [DecidableEq γ] (T : Finset α)
        (g : α → γ) (h : α → β), (∀ a ∈ T, ∀ b ∈ T, h a = h b → g a = g b) →
        (T.image g).card ≤ (T.image h).card := by
      intro α β γ _ _ T g h hfac
      calc (T.image g).card = ((T.image fun a => (h a, g a)).image Prod.snd).card := by
            rw [Finset.image_image]; rfl
        _ ≤ (T.image fun a => (h a, g a)).card := Finset.card_image_le
        _ = ((T.image fun a => (h a, g a)).image Prod.fst).card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro x1 hx1 x2 hx2 heq
            rw [Finset.mem_coe, Finset.mem_image] at hx1 hx2
            obtain ⟨a1, ha1, rfl⟩ := hx1
            obtain ⟨a2, ha2, rfl⟩ := hx2
            exact Prod.ext heq (hfac a1 ha1 a2 ha2 heq)
        _ = (T.image h).card := by rw [Finset.image_image]; rfl
    have hP : (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)).card =
        32093389114384 := hExact
    intro s
    refine le_trans (card_le_of_factor _ _ (fun s' => (((aLo s').setWidth 27, (aHi s').setWidth 27),
      ((mixTail (aLo s')).setWidth 10, (mixTail (aHi s')).setWidth 10))) ?_) ?_
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab
      exact ⟨hLB.1 10 (by omega) _ _ h1 h3, hLB.1 10 (by omega) _ _ h2 h4⟩
    · calc _ ≤ ((Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) ×ˢ
            ((Finset.univ.filter fun dD : u64 × u64 =>
                observe (xorShift 31 dD.1, xorShift 31 dD.2) = observe (xSetSeed s)).image
              fun dD => (dD.1.setWidth 10, dD.2.setWidth 10))).card := Finset.card_le_card ?_
        _ = _ := Finset.card_product _ _
        _ ≤ 32093389114384 * 2 := by
            rw [hP]
            exact Nat.mul_le_mul_left _ (hPinned _)
        _ = 2 * 32093389114384 := Nat.mul_comm _ _
      -- `xSetSeed s' = (J (mixTail (aLo s')), J (mixTail (aHi s')))` holds definitionally.
      intro x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      rintro ⟨s', hs', rfl⟩
      exact ⟨⟨s', rfl⟩, ⟨(mixTail (aLo s'), mixTail (aHi s')), hs', rfl⟩⟩
  /- s16: assembly. -/
  exact ⟨hLB, hPaper, hExact, hPinned, hEnd⟩
-- [END_PROOF]