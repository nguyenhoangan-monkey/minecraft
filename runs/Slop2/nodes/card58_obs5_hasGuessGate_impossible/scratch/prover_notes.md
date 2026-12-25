# Prover notes: card58_obs5_hasGuessGate_impossible

Idea: gate-count partition (cardinality argument) separating two regimes.

[s1] Gates of c are partitioned by (usesObs, usesGuess) into G_const, G_obs, G_guess, G_mix
(pairwise disjoint, union = univ), so |G_const|+|G_obs|+|G_guess|+|G_mix| = c.size <= 3.
S_mix c has one element b. Output wire c.outputs b uses obs (support index < 64) and guess
(support index >= 64). If it were `input i`, its support is {i} (checked: simp [wireSupport]),
so i < 64 and 64 <= i, impossible. Hence c.outputs b = gate r and r is in G_mix c, so
|G_mix| >= 1. With |G_guess| >= 1 (hGg) we get |G_const| <= 1, i.e. |G_const| = 1 or
G_const = empty.

[s4] Case |G_const| = 1: lemma [s2] (blueprint, closed case analysis in blueprint sec. 3).
Case G_const = empty: lemma [s3] with `hzero rfl` (blueprint sec. 3).

Both [s2] and [s3] are blueprint [LEMMA] steps; they are each fully argued in the blueprint
(truth-table checks, H0-lo / H0-hi / H5-alg killers). Each is strictly easier than the target:
[s2] fixes the gate profile to (1,0,1,1) with c.size = 3 and drops hzero; [s3] removes constant
gates and has hzero already instantiated, leaving three profiles.
