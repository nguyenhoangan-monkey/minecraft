# Findings: card58_obs5_hasGuessGate_noConst_impossible

- Planned (Revision 1) with 4 lemmas: gf2_gate_line_cases (structural), lowGate_shape_of_below_guess (gate shape when all lower gates are guess-only), obs_pairGate_zeroOnTests_ne_highBit and obs_mixChain_zeroOnTests_ne_highBit (bit-level kills on seeds 2^b, ofNat r, allOnes^^^ofNat r), plus ELEM glue.
- Model check (scratch/check_kills.py): all K1/K2/K3 shapes refuted by pair patterns alone; the shape w_b = (O_p op O_q) op O_l is NOT refutable by pair patterns (24 survivors) and must be excluded by support (rO reads a guess input).
- hw, hinj, hcard58 are not needed given hzero.
