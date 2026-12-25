# Findings: decoration_seed_3_2pow58_impossible

## Established Facts (Revision 1)
1. **Repository visibility checks**:
   - `Minecraft/Computability/Unranker.lean`: `ConcreteUFast`, `Gf2Fast`, `CircuitDecoder`, `circuitDecoder_bitVec_iff`, `Gf2Op`, `gf2Sig`, `gf2Interp`, `AffineLUTOp`, `affineLUTSig`, `affineLUTInterp`, `affineLUTCost`, `lutCost`, `lutLo`, `lutHi`, `digitWidth`, `digitBits`, `inputWires` are `public`. However, `concreteUFast_gf2Fast`, `LUTCircuit.exists_gf2`, `gf2_simulatesWithCost`, and `synthesis_lut` are `private` (cannot be cited externally).
   - `Cslib/Computability/Circuit/{Basic,Program,Simulation}.lean` (`@[expose] public section`): `Circuit.exists_simulationWithCost`, `Program.wireSupport`, `Program.trace_congr`, `Program.lines`, `Program.lines_eval` are all `public`.
   - `Minecraft/Computability/CircuitIR.lean`: `gf2InnerProduct`, `gf2Dot_xor`, `gf2Dot_xor_right`, `gf2Dot_unit`, `gf2Dot_zero`, `gf2Dot_zero_right` are all `public`.
   - `Minecraft/Decoration/SeedSpace.lean`: `decorationSeed_xor_mask_setWidth` is `public`.
2. **Complete proof mechanism established and empirically verified**:
   - Reduction to `Gf2Circuit (64 + digitWidth rs) 64` of size $g \le 3$ inverting `decorationSeed · 1 0` with `0 < rs.prod ≤ 2 ^ 58`.
   - On the 64 concrete seeds `B0 ∪ B1` (`B0 = {0..31}`, `B1 = {0xffffffffffffffff ^ t : t < 32}`), the $64 \times 66$ GF(2) matrix `[o_0..o_63, 1, v_hi]` has rank $64$, nullspace dimension $2$, and minimum nonzero linear dependency weight **$29$** (explicit dual-row certificate `dualRows` computed and verified in Python, `u62 = 0x213b40f2cde1868a` wt 29, `u65 = 0xfdfbb20107d94f3c` wt 37, `u62 ^ u65 = 0xdcc0f2f3ca38c9b6` wt 36).
   - All 10 properties in `DecObsProps (decorationObs 1 0)` hold with 0 failures on `B0 ∪ B1` (cross-checked against `missMaskVal 1 0 = 0x3e00ec83` from `Minecraft/Decoration/Naive.lean`).
   - Note on accidental collisions avoided: on `B0` alone, `(l=23, i=51)` satisfies `o_23 → o_51`, so `(o_i && o_j) ^^ o_l = w_k` ($k \ge 5$) MUST use `B0 ∪ B1` (`(o_l ^^ v_hi) → o_i`, 0 pairs!). Also `o_i && o_j = w_4` on `B0` uses `not_one_B0_hi16` (`B0[16..31]`, 0 failures).
   - Mixed-radix `digitBits_allOnes_forcing` holds for all $M$: exhaustively verified on 939 surjective `(rs, J)` instances for $M \in \{0,1,2,3\}$ (40 nontrivial $|E| \ge 2$ cases at $M=3$, 0 violations; sharp at $N = 10 > 2^3$ via `rs = [2, 5]`).
   - Clean 7-lemma decomposition written to `scratch/blueprint.md` (no `[CRUX]`; difficulty distributed across `[s3]`–`[s7]`).


## Decomposition Realization (Formal Phase)

### 1. Mathematical Strategy
Reduce `DecorationSeedTheorem 1 0 3 (2 ^ 58)` via `circuitDecoder_bitVec_iff` and LUT-to-GF(2) simulation (`concreteUFast_to_gf2Fast`) to a 3-gate `Gf2Circuit` inverting `decorationObs 1 0` on `rs.prod ≤ 2 ^ 58` guesses. Isolate the concrete 64-seed GF(2) + nonlinear properties of `decorationObs 1 0` in `DecObsProps` (`decorationSeed_empirical_props`). Syntactically classify wires by `Program.wireSupport` (`obsOnly_gate_bounds`) to prove `2 ^ (S_guess c).card ≤ rs.prod` and narrow surviving circuits to two mixed-gate regimes (`|S_guess c| = 58` and `|S_guess c| = 57`). Close the `|S_guess c| = 58` regime using `digitBits_pow_two_bijective` + `mixed_regime_card58_impossible`, and close the `|S_guess c| = 57` regime by proving `guessInIndices c` has cardinality 57 with surjective `digitBits` restriction inline, then applying `digitBits_allOnes_forcing` + `mixed_regime_card57_impossible`.

### 2. Proposed Lemmas (All 7 Independent & Parallelizable)
1. `concreteUFast_to_gf2Fast`: `ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f`.
2. `digitBits_pow_two_bijective`: `rs.prod = 2 ^ M → digitWidth rs = M ∧ Function.Bijective (digitBits rs)`.
3. `digitBits_allOnes_forcing`: `0 < rs.prod → rs.prod ≤ 2 ^ (M + 1) → J.card = M → Surjective (g ↦ (j : J) ↦ digitBits rs g j.val) → digitWidth rs ≤ M + 1 ∨ (all-ones on J forces false outside J)`.
4. `decorationSeed_empirical_props`: `DecObsProps (decorationObs 1 0)`.
5. `obsOnly_gate_bounds`: From `DecObsProps obs`, `0 < rs.prod ≤ 2 ^ 58`, `c.size ≤ 3`, `CircuitInverts obs rs c`, concludes `Injective c.outputs`, non-empty `wireSupport` on every output, `2 ^ (S_guess c).card ≤ rs.prod`, and the two-way split (`|S_guess c| = 58` vs `|S_guess c| = 57`).
6. `mixed_regime_card58_impossible`: Refutes both `|S_guess c| = 58` subregimes given `rs.prod = 2 ^ 58`, `digitWidth rs = 58`, and `Bijective (digitBits rs)`.
7. `mixed_regime_card57_impossible`: Refutes the `|S_guess c| = 57` all-mixed 3-gate regime given the `digitWidth rs ≤ 58 ∨ all-ones forcing` disjunction on `guessInIndices c`.

### 3. Integration Plan
In `-- [START_PROOF]`: unpack `DecorationSeedTheorem 1 0 3 (2 ^ 58)`, apply `circuitDecoder_bitVec_iff` and `concreteUFast_to_gf2Fast` to get `rs, c` with `0 < rs.prod ≤ 2 ^ 58` and `CircuitInverts (decorationObs 1 0) rs c`, obtain `DecObsProps (decorationObs 1 0)` from `decorationSeed_empirical_props`, and invoke `obsOnly_gate_bounds`.
- In the `|S_guess c| = 58` branch: deduce `rs.prod = 2 ^ 58` from `2 ^ (S_guess c).card ≤ rs.prod ≤ 2 ^ 58`, apply `digitBits_pow_two_bijective`, and close with `mixed_regime_card58_impossible`.
- In the `|S_guess c| = 57` branch: deduce `c.size = 3`, prove `(guessInIndices c).card = 57` (via `S_guess c ↔ guessInIndices c` using `G_guess = ∅` and `Program.wireSupport_input`) and surjectivity of `digitBits rs` on `guessInIndices c` (via `BitVec.ofFnLE` witness construction and `Program.trace_input`), apply `digitBits_allOnes_forcing`, and close with `mixed_regime_card57_impossible`.

### 4. Divergence
- **Added `gf2DotAux` and `gf2InnerProduct` in `-- [START_DEFINITIONS]`**: `Minecraft.Computability.CircuitIR` is not imported in the immutable scaffold header, so `gf2InnerProduct` is not in scope; we define it identically to `CircuitIR.lean` in `-- [START_DEFINITIONS]`.
- **Tightened `obsOnly_gate_bounds` conclusion**: We expose `2 ^ (S_guess c).card ≤ rs.prod` directly (already proved in blueprint Step 5.2) so `-- [START_PROOF]` deduces `rs.prod = 2 ^ 58` immediately without duplicating the `trace_congr` surjectivity proof, and omit the redundant intermediate summary conjuncts (`(S_guess c).card ≤ 58`, `S_obs c ⊆ {0,1,2,3,4}`, `(G_const c).card + (G_obs c).card ≤ 2`) that are immediate corollaries of the two-way split.
- **Omitted unused internal abbreviations (`S_obsIn`, `S_obsGate`, `S_guessIn`, `S_guessGate`) from `-- [START_DEFINITIONS]`**: None of the 7 subgoal signatures mention them, keeping the tree-wide shared header minimal.
- **Where the `[CRUX]` went**: As noted in `scratch/blueprint.md` Section 2, no single step is tagged `[CRUX]`; the mathematical difficulty is distributed across `[s3]`–`[s7]`, all 5 of which are realized verbatim as dedicated child lemmas in `-- [START_SUBGOALS]` alongside `[s1]` and `[s2]`.
