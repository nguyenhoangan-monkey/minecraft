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
theorem mul_setWidth_iff_of_mul_eq_one (m m' : u64) (hm : m * m' = 1) (r : Nat) (c c' : u64) :
    c.setWidth r = c'.setWidth r ↔ (c * m).setWidth r = (c' * m).setWidth r := sorry

theorem xorShift27_setWidth_propagate (r : Nat) (b b' : u64)
    (h27 : b.setWidth 27 = b'.setWidth 27)
    (hr : (xorShift 27 b).setWidth r = (xorShift 27 b').setWidth r) :
    b.setWidth (27 + r) = b'.setWidth (27 + r) := sorry

theorem seedPrefix_image_eq :
    (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) =
      ((Finset.univ : Finset (BitVec 27 × BitVec 27 × Bool)).filter fun t =>
          t.2.2 = true ∨ BitVec.carry 27 t.1 (kGolden.setWidth 27) false = false).image
        fun t => prefixMap t.1 t.2.1 t.2.2 := sorry

theorem mem_carryRunFrom_iff (g : Bool) (a A : BitVec 27) (n : Nat) (hn : n ≤ 27)
    (t : Bool × Bool) :
    t ∈ carryRunFrom {(false, g)} a A n ↔
      ∃ xl xh : BitVec 27,
        (∀ i < n, a.getLsbD i = (prefixMap xl xh g).1.getLsbD i ∧
          A.getLsbD i = (prefixMap xl xh g).2.getLsbD i) ∧
        t = (BitVec.carry n xl (kGolden.setWidth 27) false,
          BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g) := sorry

theorem card_filter_autRun {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (s₀ : S)
    (P : S → Bool) (N : Nat) :
    (Finset.univ.filter fun p : BitVec N × BitVec N => P (autRun δ s₀ p.1 p.2 N) = true).card =
      wcount P (dpTable δ s₀ N) := sorry

theorem dpTable_pair_values :
    wcount paperB (dpTable pairStep pairStart 27) = 42235816407968 ∧
      wcount exactB (dpTable pairStep pairStart 27) = 32093389114384 := sorry

theorem decode_observe (d D : u64) :
    d &&& 0x3FE = decode decLoMasks (observe (xorShift 31 d, xorShift 31 D)) ∧
      (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks (observe (xorShift 31 d, xorShift 31 D)) :=
  sorry

theorem endToEnd_of_parts (hLB : LowBitPropagation) (hE : ExactPrefixCount)
    (hP : ExampleLowBitsPinned) : ExampleEndToEnd := sorry
-- [END_SUBGOALS]

-- TESTS
theorem s13_test (d D : u64) :
    d &&& 0x3FE = decode decLoMasks (observe (xorShift 31 d, xorShift 31 D)) ∧
      (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks (observe (xorShift 31 d, xorShift 31 D)) := by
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
