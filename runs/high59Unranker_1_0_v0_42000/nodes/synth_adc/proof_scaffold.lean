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
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) :=
by
  -- A single XOR or AND gate on two available wires.
  have hxor : ∀ {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
    intro s f g hf hg
    refine (Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg)
      Gf2Op.xor).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    funext x
    simp [gf2Interp]
  have hand : ∀ {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Synthesis gf2Interp s {fun x => f x && g x} 1 := by
    intro s f g hf hg
    refine (Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg)
      Gf2Op.and).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    funext x
    simp [gf2Interp]
  -- Full adder with five gates: `g1 = b ⊕ c`, sum `a ⊕ g1`, `u = b ∧ c`, `v = a ∧ g1`, and
  -- carry `u ⊕ v`, which is the majority of `a, b, c`.
  have hFA : ∀ a b c : (Fin n → Bool) → Bool, Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5 := by
    intro a b c
    have h1 := hxor (s := {a, b, c}) (f := b) (g := c) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have h2 := hxor (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
      (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
    have h3 := hand (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := b) (g := c)
      (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
    have h4 := hand (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
      (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
    have h5 := hxor (s := ({a, b, c} ∪ {fun x => b x ^^ c x}) ∪
        ({fun x => a x ^^ (b x ^^ c x)} ∪ {fun x => b x && c x} ∪ {fun x => a x && (b x ^^ c x)}))
      (f := fun x => b x && c x) (g := fun x => a x && (b x ^^ c x))
      (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
    refine (h1.comp (((h2.union h3).union h4).comp h5)).mono subset_rfl ?_ (by norm_num)
    rintro f (rfl | rfl)
    · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
    · refine Or.inr (Or.inr ?_)
      funext x
      cases a x <;> cases b x <;> cases c x <;> rfl
  -- Ripple-carry invariant: after `k ≤ w` full adders (`5 * k` gates) we hold the carry into
  -- position `k` and every sum bit below `k`.
  have hpre : ∀ k, k ≤ w → Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      ({fun x => BitVec.carry k (A x) (B x) (cin x)} ∪
        {f | ∃ j < k, f = fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD j})
      (5 * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (Synthesis.of_subset ?_).mono subset_rfl subset_rfl (by simp)
      rintro f (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr (funext fun x => BitVec.carry_zero)
      · exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      have hkw : k < w := by omega
      refine ((ih (by omega)).comp ((hFA (fun x => (A x).getLsbD k) (fun x => (B x).getLsbD k)
        (fun x => BitVec.carry k (A x) (B x) (cin x))).mono ?hsub subset_rfl le_rfl)).mono
          subset_rfl ?htgt (by omega)
      case hsub =>
        rintro f (rfl | rfl | rfl)
        · exact Or.inl (Or.inl (Or.inl ⟨⟨k, hkw⟩, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨k, hkw⟩, rfl⟩))
        · exact Or.inr (Or.inl rfl)
      case htgt =>
        rintro f (rfl | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr (funext fun x => BitVec.carry_succ k (A x) (B x) (cin x)))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl
              (funext fun x => BitVec.getLsbD_add_add_bool hkw (A x) (B x) (cin x)))
  -- At `k = w` every sum bit is produced; drop the final carry.
  refine (hpre w le_rfl).mono subset_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨i.val, i.isLt, rfl⟩
-- [END_PROOF]