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
-- (The header's dangling docstring attaches to the first declaration here.)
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

/-- What the circuit outputs. -/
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
theorem fastTwoOfFour_eq_twoOfFour (o : u64) (c : BitVec 57) (t : Bool) :
    fastTwoOfFour o c t = twoOfFour o c t := sorry

theorem synth_fastTwoOfFour :
    Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000 :=
by
  intro htri
  -- GF(2) → affine-LUT bridge: every GF(2) gate is an affine-LUT gate of cost 1.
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
  -- The decoders read the observation, the coset and the selector back from the wires.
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
  -- The synthesis bound gives a GF(2) circuit for the 59 output bits.
  obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
    (f := fun (j : Fin 59) (x : Fin nIn → Bool) =>
      (fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)).getLsbD j) synth_fastTwoOfFour
  obtain ⟨c, hc, hcost⟩ := hbridge d
  refine high59Unranker_of_twoOfFour c (hcost.trans hsize) (fun o g => ?_) htri
  obtain ⟨hO, hC, hS⟩ := hdecode o g
  rw [hc, hd]
  simp only [hO, hC, hS, fastTwoOfFour_eq_twoOfFour]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ofFnLE, hi]
-- [END_PROOF]
