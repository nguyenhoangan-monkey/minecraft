# Prover Notes: `card57_oneGuess_nonOutput_impossible`

## Core Mathematical Idea
We combine three clean structural/combinatorial steps directly:
1. **3-Gate DAG Extraction**: Cardinality counting on `G_const, G_obs, G_guess, G_mix` and `S_mix` forces `c.size = 3`, `G_const = G_obs = ∅`, `G_guess = {γ}`, `G_mix = {r₀, r₁}` with `r₀ < r₁` wired to distinct high output bits `a, b ≥ 5`. Because `γ` is not an output wire, `S_guess` maps bijectively onto `J := guessInIndices c`, so `|J| = 57`, and every `j ∈ J` is directly wired to a high output bit `m ≥ 5` with `m ≠ a, b`. Gate-order acyclicity (`j < r`) forces:
   - `γ` is a binary op (`boolBin isXor_γ`) of two guess inputs `p, q`.
   - `r₀` (earliest mixed gate) is a binary op (`boolBin isXor₀`) of an obs input `i₀` and a guess-only wire `Y ∈ {γ, guess j₀}`.
   - `r₁` (second mixed gate) is a binary op (`boolBin isXor₁`) of two wires `A, B`, each of which is an obs input, a guess input, `r₀` (`= w_a`), or `γ`.
2. **All-Ones Forcing Refutation (`B₁`)**: Under the forcing branch of `hforce1 J`, every `w_r = allOnes ^^^ ofNat 64 r` (`r < 32`) has all high bits (`≥ 5`) equal to `true`, so every `j ∈ J` has `U w_r j = true`, forcing every `e ∉ J` to `false`. Hence every guess bit `U w_r e = decide (e ∈ J)` is constant on `B₁`, making `Y w_r = c_Y` constant on `B₁`. Meanwhile `w_r[a] = true`.
   - If `isXor₀ = false` (`AND`), `pair_00_B1 i₀ i₀` gives `o_{i₀}(w_r) = false`, contradiction (`true = false`).
   - If `isXor₀ = true` (`XOR`), `c_Y = false` contradicts `pair_00_B1 i₀ i₀` and `c_Y = true` contradicts `pair_11_B1 i₀ i₀`.
3. **Small-Width Collapse (`D ≤ 58` on `T_b := B₀ ∪ {2^b}`)**:
   - First `isXor₀ = false` is killed identically on `B₁` via `pair_00_B1 i₀ i₀`, leaving `w[a] = o_{i₀}(w) ^^ Y(w)`.
   - On `T_b`, every high bit `k ≥ 5` with `k ≠ b` vanishes (`0`), so `w[a] = false`, `U w j = false` for all `j ∈ J`, and `Y(w) = o_{i₀}(w)`.
   - Since `|univ \ J| = D - 57 ≤ 1`, there is at most one index outside `J`: `∀ e₁ e₂, e₁ ∉ J → e₂ ∉ J → e₁ = e₂`.
   - By `pair_11_B0 i₀ i₀`, `o_{i₀}` is not identically `false` on `B₀`. Case-splitting on `Y` (`j₀` vs `boolBin isXor_γ (U p) (U q)` and membership in `J`) kills all cases where `Y` vanishes on `B₀` (including all `D = 57` cases) and in every remaining case exhibits `α ∉ J` with `U w α = o_{i₀}(w)` on `T_b`.
   - Consequently, on `T_b`, every obs input is `o_i`, every guess input `e` is `0` (if `e ∈ J`) or `o_{i₀}` (if `e ∉ J`, since `e = α`), `r₀ = w[a] = 0`, and `γ` is either `0` or `o_{i₀}`.
   - Hence both inputs `A, B` of `r₁` satisfy `IsTbAtom`: either `≡ false` on `T_b` or `≡ o_k` on `T_b`.
   - Finally, `w[b] = boolBin isXor₁ (A w) (B w)` on `T_b` (where `(2^b)[b] = true` and `(ofNat 64 r)[b] = false` for `r < 32`) is refuted in all cases:
     - `(0, 0)`: evaluate at `2^b` (`true = false`).
     - `(0, o_j)` or `(o_i, 0)`: if `AND`, evaluate at `2^b`; if `XOR`, contradicts `pair_11_B0` on `B₀`.
     - `(o_i, o_j)` with `AND`: contradicts `pair_11_B0 i j` on `B₀`.
     - `(o_i, o_j)` with `XOR`: if `i = j`, evaluate at `2^b` (`true = false`); if `i ≠ j`, contradicts `pair_01_B0 i j` on `B₀`.

## Lean Implementation Notes
- Build `W : InvWitness obs rs c := ⟨fun w => Classical.choose (hinv w), fun w => Classical.choose_spec (hinv w)⟩`.
- For `W.eval_eq w`, note `c.eval gf2Interp (W.env w) k = c.program.trace gf2Interp (W.env w) (c.outputs k)` by definition (`Circuit.eval`), so `(BitVec.getLsbD_ofFnLE ...)` gives `c.program.trace gf2Interp (W.env w) (c.outputs k) = w.getLsbD k.val`.
- For `inputWires_castAdd` and `inputWires_natAdd`, note `RawBits.toBits (obs w) = obs w` (definitional for `u64 = BitVec 64`).
- Use clean local `have` helpers inside `-- [START_PROOF]`, keeping `-- [START_DEFINITIONS]` and `-- [START_SUBGOALS]` empty.
