# Findings: card58_oneGuessGate_impossible

## Revision 1 (informal planning)

1. **Hypotheses actually needed:** `hobs` (only `not_zero_B0_16`), `hinv` (via a fixed `choose` witness
   `gw`), `hinj`, `hguessD`, `hobsSet`, `hGconst`, `hGobs`, `hGguess`, `hhit` (only for the minimal mixed
   gate), and `hGmix` only for nonemptiness of `G_mix`. `digitWidth rs = 58` is NOT needed; the argument
   works for every `D`.
2. **Step Z (guess-side vanishing):** with `G_const = G_obs = ∅`, `G_guess = {γ}`, injective outputs and
   `|S_guess| = D`, for every `w` whose `S_guess`-bits vanish, every guess input `digitBits rs (gw w) j`
   and `trace (gate γ)` are `false`. γ's wires are two guess inputs `u_p, u_q`. If γ is not an output,
   coverage of all guess inputs by `S_guess` outputs gives it; if γ is output `k₀`, all guess inputs but
   one (`j₀`) are covered, and the identity `w_{k₀} = u_p op u_q` either is refuted at `twoPow 64 k₀` or
   is `and, p = q = j₀` / `xor, exactly one of p, q = j₀`, which pins `u_{j₀}` to `false` under `Z`.
   Validated exhaustively in a scaled model (`scratch/test_cases.py`); each of the three side conditions
   (`k₀ ∈ S`, `m ∈ S`, `m ≠ k₀`) is necessary.
3. **Main step:** the minimal mixed gate `r₀` (an output `a ≥ 4` by `hhit`) reads an obs input `o_i` and a
   guess-side wire `Y` (guess input or a `G_guess` gate). `and` dies at `twoPow 64 a`; `xor` forces
   `o_i ≡ 0` on `ofNat 64 r`, `r < 16`, contradicting `not_zero_B0_16 i`.
4. Generic gate shape: reuse the existing node `card57_gf2_gate_cases` (dependency, verbatim statement).
5. Plan of record: `scratch/blueprint.md` (s1 dep `card57_gf2_gate_cases`, s2 `card58_wire_values`, s3
   `guess_inputs_cover` (parent blueprint's verbatim statement), s4 `card58_guessGate_inputs`, s5
   `card58_guessGate_bool`, s6 `card58_guessWires_vanish` [CRUX], s7 `card58_minMixGate_contra`, s8 ELEM).
   All seven statements elaborate against `Minecraft.Slop` (`scratch/probe.lean`).

## Formal attempt 1 (prover)
- **Everything except the generic gate-shape lemma is proved inline** in `proof_scaffold.lean`
  (compiles; only `sorryAx` comes from the dependency). The subgoal block holds exactly one lemma,
  `card57_gf2_gate_cases`, copied verbatim from the existing unproved node of that name (a DAG edge,
  not a new child). **Reduction:** the target is reduced to that generic Cslib fact (every gate is a
  constant with empty support, or `xor`/`and` of two earlier wires with union support), which is a
  separate, circuit-generic result already owned by another node; nothing about `obs`, the witness or
  the counting is delegated.
- **Divergence from blueprint:** s2 (wire values), s3 (coverage), s4 (shape of γ), s5 (Boolean table),
  s6 [CRUX] (Step Z) and s7 (minimal mixed gate) are all discharged inside `-- [START_PROOF]`
  instead of as children. The [CRUX] s6 is the `have hZ` block. s3 is the `have hcov` block
  (image-cardinality argument); s5 is done in place with the uncovered index `j` (no `j₀` choice:
  `|univ \ Cov| ≤ 1` gives "every `j' ≠ j` is covered"). `wire_class_facts` is not in scope in the
  scaffold header, so its guess-output conjunct was reproved inline (`have hSg'`).
- Reusable glue facts (all compiled): `hbit` (output k carries `w_k`), `hnoObs`/`hObsMix` (with
  `G_const = G_obs = ∅`, `G_guess = {γ}`: no-obs gate is γ, obs gate is mixed), BF0/BF1 bit facts.
