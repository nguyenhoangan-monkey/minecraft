# Findings: mixed_regime_card57_impossible

## Revision 1 (informal planning)
- Mechanism (adapted from parent blueprint `[s7]`, `nodes/decoration_seed_3_2pow58_impossible/scratch/blueprint.md`): gates 0 and 1 must be XORs each consuming an extra guess wire outside `J = guessInIndices c`; `hforce` then closes (Case A: `D ≤ 58` ⇒ shared extra wire ⇒ `hOne`/`hPair` contradiction; Case B: all-ones forcing on `B1[:16]` ⇒ `o_{i₀} ≡ 1` there, contradicting `not_one_B1_16`). Gate 2 is never needed.
- Hypotheses actually needed: `hobs, hsize, hinv, hinj, hobsSet, hguessCard, hmixCard, hGguess, hforce`. `hpos, hle, hGmix, hGconst, hGobs` are unused.
- The target does NOT state `|guessInIndices c| = 57`; `57 ≤ |J|` must be derived (from `hGguess`, `hinj`, `hguessCard`), exactly as the parent integration code's `hJcard` does.
- Proof-graph scaffold does not import `Minecraft.Computability.CircuitIR`; `gf2InnerProduct` is a local def there, so `gf2Dot_xor`/`gf2Dot_unit` are unavailable and must be re-proved where needed (only child `card57_obs_pair_highBits`).
- All 8 child statements were elaborated as Props with `#check` against `Minecraft.Slop` (no errors).
- Numerical check (`scratch/test_cases.py`, `obsTable` from `Minecraft/Slop.lean`): s1/s2/s3 conclusions hold on the real observation function over the seed families used.

## Revision 1 re-verification (resumed dispatch after API cut-off)
- Re-checked every case of s6/s7/s8 by hand and re-ran `scratch/test_cases.py` (all four obs-fact checks True).
- `#check` probe confirmed all Cslib names used by s4 (`Program.lines_eval`, `lines_gate_last`, `lines_gate_castSucc`, `Line.mapWires_wires`, `Wire.castSucc_*`) and that `Program.wireSupport` is `trace (supportInterpretation ..) (fun i => {i})` with `supportInterpretation _ _ _ s = univ.biUnion s`.
- Peers `mixed_regime_card58_impossible`, `obsOnly_gate_bounds` have no findings.md; `decorationSeed_empirical_props` findings confirm the same scaffold caveat (no CircuitIR import, `gf2Dot_*` must be re-proved locally).

## Formal phase (prover, attempt 1)
- **Mathematical Strategy**: as blueprint §2 (two earliest gates each consume an extra guess wire outside `J`; forcing disjunction closes). No `[CRUX]` in the blueprint; difficulty is distributed over s3 (lin_indep application), s4 (Cslib program structure) and s7 (gate-1 case table).
- **Proposed Lemmas**: exactly the blueprint's s1-s8, statements copied verbatim: `card57_obs_and_highBit`, `card57_obs_eq_highBits`, `card57_obs_pair_highBits`, `card57_gf2_gate_cases`, `card57_output_structure`, `card57_gate0_extra`, `card57_gate1_extra`, `card57_close`. Each is a closed, self-contained statement (pure `DecObsProps` facts, a generic Gf2-program fact, a Finset-cardinality fact, or a small Boolean case table with all needed facts passed as hypotheses); none restates the target, which needs all of them plus the wire-semantics bookkeeping below.
- **Integration Plan (done, compiles)**: the s9 `[ELEM]` assembly is fully proved in `-- [START_PROOF]`: `choose g hg using hinv`; output-bit equation `hbit` from `BitVec.getLsbD_ofFnLE`; input values via `inputWires_castAdd`/`inputWires_natAdd`; `hsplit` (every input index is `castAdd i` or `natAdd 64 j`); gates 0/1 from s5 carry `w_a`, `w_b` with `a ≠ b`; `hJw` (each `j ∈ J` equals `w_m`, `m ≠ a, b`); gate 0 via s4 + 4-way input split into s6; gate 1 via a descriptor lemma `desc` (gate 0 / obs input / guess input) into s7; close with s8 using `hforce.imp id (fun h w => h (g w))`. Verified: only `sorryAx` from the 8 declared subgoals.
- **Divergence**: none from the blueprint's structure. Small Lean detail: `wireUsesObs`/`wireUsesGuess` are abbrevs, so `rw` cannot see the support inside them; unfold with `simp only [wireUsesObs, wireUsesGuess, ...]` first.
- Unused target hypotheses (as predicted): `hpos, hle, hGmix, hGconst, hGobs`.
