# Findings: card57_oneObs_impossible

## Established Facts (Revision 1)
1. **Clean 5-subgoal orthogonal decomposition (zero new shared definitions needed)**:
   - `card57_oneObs_impossible` decomposes into 5 mutually independent, parallel subgoals using only the root scaffold vocabulary (`DecObsProps11`, `boolBin`, `obsMask`, `seed64`, `InvWitness`, `G_*`, `S_*`, `guessInIndices`) and public `gf2Dot_*` from `Minecraft.Computability.CircuitIR`:
     1. `card57_oneObs_circuit_extract`: pure GF(2) circuit structural extraction (`c.size = 3`, `G_const = G_guess = ∅`, `G_obs = {r_o}`, `G_mix = {r₀, r₁}` with `r₀ < r₁`, `|guessInIndices c| = 57`, `r_o = boolBin isXor_o o_p o_q` independent of `r_o.val ∈ {0, 1, 2}`, earliest mixed gate `r₀` and second mixed gate `r₁` shapes). Zero `DecObsProps11` or `hforce1`.
     2. `oneObs_r0_extra_wire_and_forcing`: pure `r₀` + `hforce1` elimination proving `α₀ ∉ J ∧ digitWidth rs ≤ 58 ∧ ∀ w, digitBits rs (g_wit w) α₀ = w_a ^^ Y₀ w` using only `pair_00_B1`, `pair_11_B0`, `pair_01_B0`, and `2^a`. Zero circuits, zero `r₁`, zero `lin_indep`.
     3. `oneObs_r1_and_impossible`: pure single-factor `AND` refutation for `r₁` on `B_1 ∪ {2^b}` using `pair_00_B1`, `pair_11_B1`, `pair_01_B1`, and `2^b` (explicitly handling `p = q` at `2^b`).
     4. `oneObs_r1_xor_linear_impossible`: pure GF(2) linear refutation (`isXor_o = true`) combining wires into `(L, T)` with `|L| ≤ 4` and `∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b`, applying `hobs.lin_indep` on `seed64` to force `obsMask L = 0` globally (works for both even and odd `|T|` and duplicate `L`), then refuting at `2^b`.
     5. `oneObs_r1_xor_obsAnd_impossible`: pure `B_0 ∪ {2^b}` low-degree refutation (`isXor_o = false`) collapsing wires on `B_0 ∪ {2^b}` to `{0, o_i, o_p ∧ o_q}` and closing all $3 \times 3$ XOR pairs via `pair_11_B0`, `pair_01_B0`, and `2^b` (explicitly handling `p = q = l` and `i = j` at `2^b`).
2. **Verified edge cases & hypothesis sufficiency (`scratch/verify_oneObs.py`)**:
   - Confirmed `hnonconst` is NOT needed anywhere in `card57_oneObs_impossible`.
   - Confirmed `r_o` reads zero earlier gates for all three positions `r_o.val ∈ {0, 1, 2}`.
   - Confirmed all 5 required `DecObsProps11` pair checks, all `Y₀` checks (including `p = q`), all `r₁` `AND`-factor checks, all $64^3$ `(o_p ∧ o_q) ⊕ o_l` checks on `B_0 ∪ {2^b}`, and parity/`obsMask` identities pass with 0 failures on `decorationObs 1 1`.
   - Confirmed `digitWidth rs = 57` is automatically excluded once `α₀ ∉ J` and `J.card = 57` are proved in `oneObs_r0_extra_wire_and_forcing`.
3. **Source attribution**: Proof structure adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.

## Formal phase (prover)
- **Mathematical Strategy**: separate circuit topology (s1) from observation barriers (s2, s4–s6).
  The glue builds `W : InvWitness` from `hinv` via `Classical.choose`, applies s1 and s2, proves the
  pigeonhole step s3 inline (`j ∉ J, j ≠ α₀` would give 59 distinct elements of `Fin D`, `D ≤ 58`),
  rewrites branch 4 of `hf`/`hg` to `w_a ⊕ Y₀`, and splits on `isXor₁` / `isXor_o`
  (`boolBin` reduces definitionally).
- **Proposed Lemmas** (verbatim blueprint statements, binder form): `card57_oneObs_circuit_extract`,
  `oneObs_r0_extra_wire_and_forcing`, `oneObs_r1_and_impossible`,
  `oneObs_r1_xor_linear_impossible`, `oneObs_r1_xor_obsAnd_impossible`.
- **Integration Plan**: realised in `proof_scaffold.lean`; the glue compiles (VALID) with the five
  subgoals as axioms.
- **Divergence**: none. All `[LEMMA]` steps became subgoals; `[ELEM]` steps s3 and s7 are proved
  inline. The blueprint has no `[CRUX]` tag; the hardest pieces are s1 (circuit extraction, needs
  local copies of the private `Example_1_0.lean` program lemmas) and s5 (lin_indep on seed64), and
  each is its own child.
- Gate-set check: `Gf2Op` is exactly `const | xor | and` (see `gf2_gate_cases` in
  `Example_1_0.lean`), so every gate with nonempty support is `boolBin isXor v v'` of earlier wires —
  s1 is true as stated.
