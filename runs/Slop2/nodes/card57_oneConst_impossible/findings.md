# Findings: card57_oneConst_impossible

## Established Facts (Revision 1)
1. **Clean 2-child orthogonal decomposition**:
   - `card57_oneConst_impossible` decomposes cleanly into two completely independent, domain-separated `[LEMMA]` subgoals plus a ~110-line semantic synthesis proof:
     1. `oneConst_obs_affine_ne_highBit`: pure `DecObsProps11` + `BitVec` GF(2) affine exclusion (zero `Gf2Circuit`, zero `rs`, zero `hforce1`), generalized to `L.length ≤ 4` and arbitrary `T` with `∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b`.
     2. `oneConst_circuit_structure`: pure `Gf2Circuit` topological/support decomposition (zero `obs`, zero `DecObsProps11`, zero `rs`, zero `hforce1`), establishing `|guessInIndices c| = 57`, constant trace `b₀` at `κ` via `wireSupport (.gate κ) = ∅` + `Program.trace_congr` (without needing opcode `const`), earliest mixed gate `r₀` reading strictly `(obs i₀, guess α₀)` (never `κ`), and second mixed gate `r₁` reading only inputs or gates in `{κ, r₀}`.
2. **Verified edge cases & exact numerical checks (`scratch/verify_oneConst.py`)**:
   - Verified bit-exact against `Minecraft/Reference.lean` (`obs(seed64 0) = 0xa7b093feab808800`, `obs(seed64 63) = 0xaeb59e2ee1f8a540`): all 64 bits pass `not_zero_B0`, `not_one_B1`, `not_zero_B1`; all 8,580 tuples `(L, c₀, χ)` with `|L| ≤ 2` pass `lin_indep`.
   - Exhaustively enumerated all 50 valid 3-gate `oneConst` DAG skeletons (`κ = 0`: 18, `κ = 1`: 18, `κ = 2`: 14): 50/50 have `r₀` reading strictly `(obs_input, guess_input)` and `r₁` referencing only gates in `{κ, r₀}`.
   - Verified all 25 `(u, v)` wire-pair combinations for `r₁` under both `AND` and `XOR` and both `b₀ ∈ {false, true}`, including degenerate cases (`u = v`, `u = κ` with `b₀ = true`, `L = [i, i]` cancellation, `i₀ < 5`, `D = 57` handled without case split, and `hnonconst` omitted).
3. **Source attribution**: Proof structure adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.

## Formal proof (prover, direct)
- `card57_oneConst_impossible` is **proved directly** in `proof_scaffold.lean` (subgoal block empty); axioms: propext, Classical.choice, Quot.sound. Compiled first try, no warnings.
- **Divergence** from blueprint: neither `[LEMMA]` (s1 `oneConst_obs_affine_ne_highBit`, s2 `oneConst_circuit_structure`) was split out; both are realised inline.
  - s1 is replaced by an abstract affine form instead of `List.foldr`/`obsMask`: a wire value is `dot(M, obs w) ⊕ s(w) ⊕ d` with `wt M ≤ 1`, `s(seed64 r) = e ∧ [32 ≤ r]`, `s(2^b) = 0`. Two such forms XOR to one with weight ≤ 2 (`wt_xor`, `gf2Dot_xor`), and `lin_indep` (mask `M ⊕ M'`, `c1 = d ⊕ d'`, `chi = ¬(e ⊕ e')`) followed by evaluating at `w = 2^b` refutes `w_b` (Boolean steps `brel`, `bfin`).
  - s2 is the topology block plus `main r₀ r₁` (for `r₀ < r₁` with `G_mix = {r₀, r₁}`, applied in both orders). Non-mixed gates have empty support (`nonmix_empty`, since `G_obs = G_guess = ∅`), so `trace_congr` makes them constant (`nonmix_const`). `|G_const| = 1` is only used in the gate count.
  - s3–s6 are `hxy`/`hX0`/`hα`/`hαJ` (gate r₀), `hcover` (hforce1), and `argcls` plus the final AND/XOR split (gate r₁). No `[CRUX]` was tagged and nothing was delegated.
- Reusable pattern for siblings: `argcls` (each argument is affine with ≤ 1 obs bit, and is either refutable as an AND factor of `w_b` or identically true), together with the XOR closure through `lin_indep`.
