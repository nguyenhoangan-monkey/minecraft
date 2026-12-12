module

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry


-- ## 3. Why selective pruning with algebra might still yield
-- ## a sub 2^40 solution anyways.
--

open CircuitIR
open scoped NNReal


-- for convenience, this move
public def maskGuessIndices (mask : Mask) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

def synthCircuitFromMask (mask : Mask) : Except String Circuit :=
  synthesizeCircuit xoroshiroSystem (maskGuessIndices mask)

def explicitMask : Mask :=
  0x0008000000080000#64 ++
  0x0000801200000002#64 ++
  0x0004018300008000#64 ++
  0x14002a0000051001#64 ++
  0x0000400020005000#64 ++
  0x8006800880004001#64 ++
  0x0000000000000000#64 ++
  0xffffffffffffffff#64 ++
  0x0000000100004000#64 ++
  0x0001000000040000#64 ++
  0x0002000080004000#64 ++
  0xffffffffffffffff#64

def rawCircOpt : Option Circuit :=
  (synthCircuitFromMask explicitMask).toOption

theorem rawCircOpt_isSome : rawCircOpt.isSome = true :=
  sorry

def explicitCirc : Circuit :=
  rawCircOpt.get rawCircOpt_isSome

theorem explicitCirc_check : explicitCirc.check xoroshiroSystem = true :=
  sorry

theorem explicitCirc_guesses_len : explicitCirc.guesses.length = 40 :=
  sorry

attribute [local irreducible] explicitCirc

public def explicitSol : BitReconstructor Xoroshiro 40 :=
  explicitCirc_guesses_len ▸ mkXoroshiroSolution explicitCirc explicitCirc_check




/-- Verified front-end unranker for a `k`-bit back-end witness map:
    - `valid`: pruned candidate domain (e.g. affine Boolean tetrahedron constraints)
    - `unrank`: maps a compact index `Fin N` into `BitVec k`
    - `witness_valid`: every true trace witness satisfies `valid`
    - `unrank_surj`: `unrank out` surjects onto all `valid out` candidates -/
structure VerifiedUnranker {k : Nat} (witness : In2 → BitVec k) (N : Nat) where
  valid         : Out2 → BitVec k → Prop
  unrank        : Out2 → Fin N → BitVec k
  witness_valid : ∀ s : In2, valid (Xoroshiro s) (witness s)
  unrank_surj   : ∀ (out : Out2) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

def rawUnranker {k : Nat} (witness : In2 → BitVec k) :
    VerifiedUnranker witness (2 ^ k) where
  valid         := fun _ _ => True
  unrank        := fun _ g => BitVec.ofFin g
  witness_valid := sorry
  unrank_surj   := sorry


/-- Pruned decoder class: composes an admissible front-end unranker
    `unrank : Out2 → Fin N → BitVec k` with a verified `CircuitIR` back-end. -/
def PrunedCircuitIRFast (UFast : UnrankerClass) : DecoderXoro :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k)
      (unrank : Out2 → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ mkXoroshiroSolution circ h).reconstruct out (unrank out g)

theorem circuitIRFast_subset_pruned
    (UFast : UnrankerClass) (hraw : AllowsRawUnrank UFast)
    (N : Nat) (decode : Out2 → Fin N → In2) :
    CircuitIRFast N decode → PrunedCircuitIRFast UFast N decode :=
  sorry

theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ circ.guesses.length) :=
  sorry

theorem pruned_circuit_gives_haveToGuess
    (UFast : UnrankerClass)
    (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
    (hk : circ.guesses.length = k)
    (N : Nat)
    (U : VerifiedUnranker (hk ▸ mkXoroshiroSolution circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) N :=
  sorry

theorem explicitCirc_pruned_gives_haveToGuess
    (UFast : UnrankerClass) (N : Nat)
    (U : VerifiedUnranker explicitSol.witness N)
    (hfast : UFast N 40 U.unrank) :
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) N :=
  sorry


def Conjecture1a_LCSRealizability (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → F2)),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ k)


def Conjecture1b_Calibration40 (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  SolvesNamedMask xoroshiroSystem 40 ∧
  HaveToGuessXTimes next64Double CircuitIRFast (2 ^ 40) ∧
  HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ 40) ∧
  (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 40 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
    ¬ next64TripleGen.Secure
        (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen proj3to2) ε)

def Conjecture1c_MaskSufficiency : Prop :=
  ∀ (k : Nat),
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → F2),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k))

def Conjecture1d_PrunedSub40Hook (UFast : UnrankerClass) : Prop :=
  ∀ (U : VerifiedUnranker explicitSol.witness (2 ^ 39)),
    UFast (2 ^ 39) 40 U.unrank →
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) (2 ^ 39) ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < ((2 ^ 39 : Nat) : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen proj3to2) ε)


theorem conjecture1a_holds (UFast : UnrankerClass) :
    Conjecture1a_LCSRealizability UFast :=
  sorry

theorem conjecture1b_holds (UFast : UnrankerClass) :
    Conjecture1b_Calibration40 UFast :=
  sorry

theorem conjecture1c_holds : Conjecture1c_MaskSufficiency :=
  sorry

theorem conjecture1d_holds (UFast : UnrankerClass) :
    Conjecture1d_PrunedSub40Hook UFast :=
  sorry
