# Findings: regime57_obs4_allMix_impossible

- Direct inline proof plan (all `[ELEM]`, zero `[LEMMA]` children) written in `scratch/blueprint.md` and verified in `scratch/verify_obs4_allMix.py`.
- Key mechanism: `G_mix c = Finset.univ` pins all 3 gates as distinct mixed outputs `a, b, c_out` and gives a covered guess-input set `J` of size 57. Splitting on the unique missing low bit `u ∈ {0..4} \ S_obs c` (`u ∈ S_guess c` vs `u ∈ {a, b, c_out}`) and applying `gate_extra_wire_over_obs_and_bit` + `allOnes_forcing_plus1` closes both `D ≤ 58` and `D ≥ 59` (with `i_0 = u` handled via `allOnes_64 ^^ 2^a` and `i_0 ≠ u` via `pair_pattern_hi u i_0 true false`).
