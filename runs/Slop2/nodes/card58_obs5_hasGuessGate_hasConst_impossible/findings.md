# Findings: card58_obs5_hasGuessGate_hasConst_impossible

## Checkpoint (informal phase, interrupted by user before blueprint was written)

- The parent blueprint's [s2] relies on Example_1_0.lean helpers (oneGuessGate_zero_of_output,
  guessInput_cover_card_le, trace_const_of_empty_support, gf2_gate_nonempty_cases). problem.lean
  does NOT import Example_1_0.lean, so they are unavailable. The planned route avoids them.
- Verified by #check: Program.lines_eval, trace_input, wireSupport_input, lines_gate_last,
  inputWires_castAdd/natAdd, BitVec.getLsbD_twoPow/allOnes/ofNat/zero/ofFnLE, Finset.card_eq_one,
  card_image_of_injective, card_le_card_of_injOn, eq_of_subset_of_card_le, card_erase_of_mem.

## Planned decomposition (not yet written to blueprint.md)
Main (ELEM): gate partition => G_const={κ}, G_guess={γ}, G_mix={ρ}, G_obs=∅; S_mix={b}, b≥5,
b∉S_guess, S_guess ⊆ {≥5}; G w := choose (hinv w); outputs evaluate to w bits; outputs b = gate ρ.
Children:
1. hasConst_constGate_trace: G_const c = {κ} → ∃ b0, ∀ x, trace x (gate κ) = b0 (binary line would
   need an earlier empty-support gate, which is impossible).
2. mixGate_obs_guess_shape: G_mix c = {ρ}, G_obs c = ∅ → ∃ isXor i u, u guess-only and
   ∀ x, trace x (gate ρ) = boolBin isXor (x (Fin.castAdd D i)) (trace x u).
3. guessGate_args_shape: G_guess={γ}, G_const={κ} → γ = boolBin of two args, each gate κ or a guess
   input, with at least one a guess input.
4. guess_input_cover: hinj, |S_guess| = D, G_guess ⊆ {γ}, j1 not an output → some k0 outputs gate γ,
   and j1 is the only uncovered guess input (count image of S_guess inside insert (gate γ) of the
   guess-input wires).
5. guessOnly_value_classification (semantic, no circuits): every guess-only value U is either zero
   whenever the S_guess bits are zero, or equals !w_m for some m ∈ S_guess. Case 2A: all digits
   covered. Case 2B: γ = w_{k0}, one uncovered j*, test words 0 and 2^{k0}. Brute-force checked
   (scratch/check_classification.py, n=3: 0 failures; negative controls show the hypothesis that
   γ reads a guess input, and the k ≠ k0 covering condition, are both needed).
6. obs_bin_guessClass_ne_highBit (killer): if w_b = boolBin isXor (obs w)_i (U w) for all w, with
   U in the class from 5, b≥5, b∉S, S⊆{≥5} → False. AND: test 2^b / allOnes; XOR: ofNat r for r<32
   plus pair_pattern_lo.
