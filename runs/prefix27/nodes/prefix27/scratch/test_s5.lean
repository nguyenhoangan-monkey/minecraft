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
#check @BitVec.getLsbD_twoPow
theorem s5_test (g : Bool) (a A : BitVec 27) (n : Nat) (hn : n ≤ 27) (t : Bool × Bool) :
    t ∈ carryRunFrom {(false, g)} a A n ↔
      ∃ xl xh : BitVec 27,
        (∀ i < n, a.getLsbD i = (prefixMap xl xh g).1.getLsbD i ∧
          A.getLsbD i = (prefixMap xl xh g).2.getLsbD i) ∧
        t = (BitVec.carry n xl (kGolden.setWidth 27) false,
          BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g) := by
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
          simp only [hxl', hxh', show i ≠ n by omega, if_false]
          exact ⟨h1, h2⟩
        · rw [H2a, H2b _ _ _ _ (by omega), hcl, hch, ← he.1, ← he.2]
          simp only [hxl', hxh', if_true, Bool.xor_assoc, and_self]
      · simp only [carryTransition, BitVec.carry_succ, hxl', hxh', hcl, hch, if_true,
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
