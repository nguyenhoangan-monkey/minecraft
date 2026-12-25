# Prover notes: mixed_regime_card57_impossible

Mathematical idea: case analysis on the two earliest gates (gate order invariant: gate r reads
only inputs and gates < r), each must be an XOR consuming an "extra" guess wire outside
J = guessInIndices c; the forcing disjunction then closes (shared extra wire when D <= 58,
all-ones forcing on B1[:16] otherwise). Full closed argument: scratch/blueprint.md §3, steps
s1-s9, which I re-audited case by case:

- s1: at w = allOnes ^^^ ofNat r (r<16, from not_one_B1_16 i), o_i(w) = false so LHS = false,
  but w_x = true for 4 <= x < 64. Closed.
- s2: on B0 = ofNat r (r<32) bits >= 5 vanish; p = 4 uses ne_w4_B0, p >= 5 uses not_zero_B0_16.
  XOR version: one of p,q is 4 -> other bit is 0 on B0 -> reduces to part 1 shape; both >= 5 ->
  RHS false, not_zero_B0_16 gives true. Closed.
- s3: i0 = i1 -> twoPow a gives false = true. Both a,b >= 5: mask e_i0+e_i1 weight <= 2, inner
  product on seed64 r = d ^^ d = false -> mask = 0, but bit i0 of mask is 1. a = 4: mask
  e_i0+e_i1+e_4, c1 = chi = true, expression = (!o4 ^^ d ^^ o4) ^^ true ^^ d = false -> c1 = false,
  contradiction. (Works also if i0 or i1 equals 4: IP1 is formal linearity.) Closed.
- s4: structural Cslib fact (lines_eval, lines_gate_*). Closed modulo Cslib API.
- s5: input wires are never mixed; S_mix image (card 3, injective) sits in the 3 gate wires, so
  equals them; guess outputs are inputs (G_guess empty) giving an injection S_guess -> J.
- s6/s7: Bool case tables, every case either contradicts hAnd/hTwo, an obs/guess-use condition,
  or (at w = twoPow b) a W-argument identity, or yields the extra wire. Closed.
- s8: Case A: |J^c| <= 58 - 57, so alpha0 = alpha1; cancel to hOne / hPair. Case B: at
  w in B1[:16] with o_i0(w) = false, all J wires are 1, so U w alpha0 = false, but
  h0 gives true ^^ false. Closed.
- s9 assembly (this node's Lean work): choose g, output-bit equation, input values, then feed
  gate 0 and gate 1 through s4 into s6/s7, and close with s8.
