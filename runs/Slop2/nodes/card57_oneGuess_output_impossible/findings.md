# Findings: card57_oneGuess_output_impossible

## Established Facts (Revision 1)
1. **Clean 4-layer orthogonal decomposition** (all four `[LEMMA]`s mutually independent and executable in parallel):
   - `card57_oneGuess_output_structure` (`s1`): Extracts the complete circuit-free semantic specification from the 3-gate `Gf2Circuit` (`c.size = 3, G_const = G_obs = ∅, G_guess = {γ}, G_mix = {r₀, r₁}, r₀ < r₁`, outputs `k₀, a, b ≥ 5` pairwise distinct, `T = (S_guess c).erase k₀`, `J = guessInIndices c`, `|J| = 56`, plus the Boolean equations for `γ`, `r₀`, `r₁`) regardless of whether `γ` sits at index `0`, `1`, or `2`. Removes all `Cslib.Circuits` syntax from downstream steps.
   - `card57_obs_highLinear_barriers` (`s2`): Pure `DecObsProps11` + `BitVec` linear (`|L| ≤ 2`, via `lin_indep` on `seed64` + `twoPow 64 b`) and `AND`-factor (`|L| ≤ 1`, via `twoPow 64 b` / `pair_00_B1` / `pair_11_B1`) barriers for any high bit `b ≥ 5`.
   - `card57_oneGuess_r1_third_wire` (`s3`): Pure Boolean/List elimination of gate `r₁` — given any two extra wires `e₁, e₂` with high-linear forms (`|L| ≤ 1`, high bits `≠ b`), collapses all 49 non-3rd-wire argument pairs into a single invocation of `s2` and forces a third extra wire `α₁ ∉ J ∪ {e₁, e₂}` with `α₁ = w_b ⊕ o_{i₁}` or `α₁ = w_b ⊕ w_a`.
   - `card57_oneGuess_forms_impossible` (`s4`): Solves `r₀` (`α₀ ∉ J, α₀ = w_a ⊕ o_{i₀}`), classifies `γ` into Forms (1)–(4), eliminates `D ≤ 58` whenever 3 pairwise distinct extra wires exist (`56 + 3 = 59 > 58`), and refutes all cases against `hforce2` on `H = {w : ∀ m ∈ T, w_m = true}` using `allOnes`, `pair_00_B1`, `allOnes ⊕ 2^a`, and `allOnes ⊕ 2^a ⊕ 2^{k₀}`.
2. **Concrete verification (`scratch/verify_oneGuess_output.py`)**:
   - Verified `obsTable11` bit-exact against `Minecraft/Reference.lean` (`[0] = 0xa7b093feab808800`, `[63] = 0xaeb59e2ee1f8a540`).
   - Verified 0 failures across all 64 `not_zero_B0`, 64 `not_one_B1`, 64 `not_zero_B1`, 4,096 `pair_00_B1` (including diagonal `i = j`), 4,161 `lin_indep` (`|L| ≤ 2, c1 = 0, χ ∈ {0, 1}`), and 390 `linear_and_factor_ne_highBit` instances.
   - Confirmed Form (2) fails at `allOnes ⊕ 2^a` (`β = 0`) and succeeds at `allOnes ⊕ 2^a ⊕ 2^{k₀}` (`α₁ = β = 1` for all 56 `m₀ ∈ T`).
3. **Important subtle catches recorded**:
   - In `s2` (`obs_linear_ne_highBit`), duplicate obs indices `L = [i, i]` with odd `|T'|` satisfy `obsMask L = 0` and `χ = false`; always extract `obsMask L = 0` from `lin_indep` and evaluate at `BitVec.twoPow 64 b.val` rather than relying on `χ = false`.
   - In `s4`, `hbT : b ∉ T` is needed to witness `m₀ ≠ b` when applying `hr₁_third` to Form (2) (`T₂ = [k₀, m₀]`).
4. **Formal phase: proved directly, no decomposition.** The four blueprint lemmas s1-s4 are realised as
   local `have`s inside the single proof (subgoal block empty); kernel-checked with only
   `propext`, `Classical.choice`, `Quot.sound`.
   - **Divergence** (small): s1 is not one extraction lemma. It is split into generic pieces
     (`gate_cases`, `argP`/`argQ`, `mix_shape`, `γ_shape`) plus the observation that *every* gate is an
     output, so `tr (gate r) = w_{x r}`. The two mixed gates are ordered via `Finset.card_eq_two` and
     `lt_or_gt_of_ne` (a `finish r₀ r₁` closure applied in both orders), not via `min'`. s2 is
     `lin_bar`/`and_bar`, with the observation part as a fold over `L` and `obsMask L` only used
     inside `lin_bar`. s3 is `third`. s4 is `kill3`/`killO`/`form1`/`form2`/`form4c` plus the final
     case split on `γ`'s arguments. No `[CRUX]` was tagged; every step's proof lives in
     `proof_scaffold.lean`.
   - Reusable patterns for siblings: `fold_const` (an XOR-fold of bits that all equal `c` is
     `parity && c`), which avoids `% 2` arithmetic in the seed64 evaluation, and the
     `gf2InnerProduct (0 : u64)` conversion `show ... from fun v => gf2Dot_zero v` (the `lin_indep`
     conclusion uses `OfNat 0`, not `0#64`).
5. **Source attribution**: Proof architecture and Layer-3 wire helpers adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.
