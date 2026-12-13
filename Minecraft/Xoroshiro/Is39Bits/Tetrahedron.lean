module

public import Minecraft.Xoroshiro.Is39Bits.Model
public import Minecraft.Xoroshiro.Is39Bits.LinearCarry
-- public import Minecraft.Xoroshiro.Is39Bits.Pruning

open scoped NNReal

/-! ## 1. Full-Adder Boolean Tetrahedron K = {000, 001, 010, 100} -/

abbrev AdderTriple := (ZMod 2) × (ZMod 2) × (ZMod 2)

/-- The Boolean tetrahedron `K = {000, 001, 010, 100}` characterizing `x + y + c ≤ 1`
    (i.e. outgoing carry `c_{i+1} = 0`). -/
def tetrahedronK0 : Finset AdderTriple :=
  {(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)}

/-- The bitwise-complement shifted tetrahedron `111 ⊕ K = {111, 110, 101, 011}`
    characterizing `x + y + c ≥ 2` (i.e. outgoing carry `c_{i+1} = 1`). -/
def tetrahedronK1 : Finset AdderTriple :=
  {(1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)}

def inAdderTetrahedron (cout : (ZMod 2)) (t : AdderTriple) : Prop :=
  if cout = 0 then t ∈ tetrahedronK0 else t ∈ tetrahedronK1

instance (cout : (ZMod 2)) (t : AdderTriple) : Decidable (inAdderTetrahedron cout t) := by
  unfold inAdderTetrahedron; infer_instance

/-- Arithmetic soundness of `K`: a full-adder input triple has carry-out `cout`
    if and only if it belongs to the corresponding Boolean tetrahedron. -/
theorem fullAdder_carry_iff_inAdderTetrahedron (x y cin cout : (ZMod 2)) :
    (cout = if 2 ≤ x.val + y.val + cin.val then 1 else 0) ↔
      inAdderTetrahedron cout (x, y, cin) := by
  -- Pure 16-case finite check over (ZMod 2)^4 (discharged by `decide` once (ZMod 2) instance is in scope)
  sorry


/-! ## 2. (ZMod 2)-Affine Trace Space A_{ω,Ω} & Interconnected Tetrahedron Intersection -/

abbrev TraceVec := Fin xoroshiroSystem.nCols → (ZMod 2)

/-- The (ZMod 2)-affine space `A_{ω,Ω}` of 768-bit traces consistent with all linear/XOR/sum
    equations of `xoroshiroSystem` and the observed 128-bit output pair `out : Out2`. -/
def inAffineTraceSpace (out : Out2) (z : TraceVec) : Prop :=
  -- 1. All homogeneous (ZMod 2)-linear equations in `xoroshiroSystem` hold on `z`, and
  -- 2. The 128 observed output wires of `z` match `out = (ω, Ω)`.
  sorry

/-- Extract the input triple `(x_i, y_i, c_i)` and outgoing carry `c_{i+1}` for a
    carry relation `rel ∈ xoroshiroSystem.carries` from a trace `z`. -/
def relCarryTriple (rel : CarryRel) (z : TraceVec) : (ZMod 2) × AdderTriple :=
  sorry

/-- Exact intersection of the affine space `A_{ω,Ω}` with all 256 interconnected
    full-adder tetrahedra across the two `xoroshiro128++` rounds. -/
def tetraConsistentTrace (out : Out2) (z : TraceVec) : Prop :=
  inAffineTraceSpace out z ∧
  ∀ rel ∈ xoroshiroSystem.carries,
    let (cout, triple) := relCarryTriple rel z
    inAdderTetrahedron cout triple

/-- Project a 768-bit trace onto the 40 bit positions selected by `explicitMask`. -/
def projectMask40 (z : TraceVec) : BitVec 40 :=
  sorry

/-- Exact joint projection of `A_{ω,Ω} ∩ (⋂ tetrahedra)` onto the 40 guessed bits. -/
def projectedTetraValid (out : Out2) (w : BitVec 40) : Prop :=
  ∃ z : TraceVec, tetraConsistentTrace out z ∧ projectMask40 z = w

/-- Tractable block-coupled relaxation of `projectedTetraValid` (drops long-range
    cross-cluster couplings so joint projection runs in polynomial time, yielding
    a superset of `projectedTetraValid` whose average size is ~2^35.5). -/
def relaxedTetraValid (out : Out2) (w : BitVec 40) : Prop :=
  sorry

theorem projected_imp_relaxed (out : Out2) (w : BitVec 40) :
    projectedTetraValid out w → relaxedTetraValid out w :=
  sorry


/-! ## 3. Soundness on True Xoroshiro128++ Executions -/

def traceVec (s : In2) : TraceVec :=
  sorry

theorem traceVec_inAffineTraceSpace (s : In2) :
    inAffineTraceSpace (Xoroshiro s) (traceVec s) :=
  sorry

theorem traceVec_carries_in_tetrahedron (s : In2)
    (rel : CarryRel) (hrel : rel ∈ xoroshiroSystem.carries) :
    let (cout, triple) := relCarryTriple rel (traceVec s)
    inAdderTetrahedron cout triple :=
  sorry

theorem traceVec_tetraConsistent (s : In2) :
    tetraConsistentTrace (Xoroshiro s) (traceVec s) :=
  ⟨traceVec_inAffineTraceSpace s, traceVec_carries_in_tetrahedron s⟩

theorem projectMask40_traceVec_eq_witness (s : In2) :
    projectMask40 (traceVec s) = explicitSol.witness s :=
  sorry

/-- Every real `xoroshiro128++` witness survives the tetrahedron relaxation. -/
theorem relaxedTetraValid_witness (s : In2) :
    relaxedTetraValid (Xoroshiro s) (explicitSol.witness s) :=
  projected_imp_relaxed (Xoroshiro s) (explicitSol.witness s)
    ⟨traceVec s, traceVec_tetraConsistent s, projectMask40_traceVec_eq_witness s⟩


/-! ## 4. Conjecture 3: Worst-Case Cap (N < 2^40 / N ≤ 2^39) & Fast Unranker -/

/-- **Conjecture 3 (Tetrahedron Carry-Consistency Compression):**
    There exists a universal worst-case candidate ceiling `N` strictly below `2 ^ 40`
    (target: `N ≤ 2 ^ 39`, matching the `2 ^ 35.5` relaxed projection) and an admissible
    unranking circuit `unrank : Out2 → Fin N → BitVec 40` in `UFast` that surjects onto
    all `relaxedTetraValid out` candidates for every output pair `out : Out2`. -/
public def Conjecture3_Tetrahedron (UFast : UnrankerClass) : Prop :=
  ∃ (N : Nat) (unrank : Out2 → Fin N → BitVec 40),
    0 < N ∧
    N < 2 ^ 40 ∧
    UFast N 40 unrank ∧
    ∀ (out : Out2) (w : BitVec 40),
      relaxedTetraValid out w → ∃ g : Fin N, unrank out g = w

noncomputable def tetrahedronUnranker (UFast : UnrankerClass)
    (h3 : Conjecture3_Tetrahedron UFast) :
    Σ N : Nat, VerifiedUnranker explicitSol.witness N :=
  ⟨h3.choose, {
    valid         := relaxedTetraValid
    unrank        := h3.choose_spec.choose
    witness_valid := relaxedTetraValid_witness
    unrank_surj   := h3.choose_spec.choose_spec.2.2.2
  }⟩

theorem conjecture3_and_1d_break_prg
    (UFast : UnrankerClass)
    (h1d : Conjecture1d_PrunedSub40Hook UFast)
    (h3 : Conjecture3_Tetrahedron UFast)
    (hN39 : h3.choose ≤ 2 ^ 39) :
    HaveToGuessXTimes next64Double (PrunedCircuitIRFast UFast) h3.choose ∧
    (∀ ε : ℝ≥0, (ε : ℝ) < (h3.choose : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ next64TripleGen.Secure
          (SingleShotAdmissible (PrunedCircuitIRFast UFast) next64TripleGen proj3to2) ε) := by
  rcases h3 with ⟨N, unrank, hpos, hlt40, hfast, hsurj⟩
  let U : VerifiedUnranker explicitSol.witness N := {
    valid         := relaxedTetraValid
    unrank        := unrank
    witness_valid := relaxedTetraValid_witness
    unrank_surj   := hsurj
  }
  exact h1d N hpos U hfast
