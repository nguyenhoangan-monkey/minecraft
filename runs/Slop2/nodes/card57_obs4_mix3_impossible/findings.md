# Findings: card57_obs4_mix3_impossible

## Established Facts (Revision 1)
1. **Unified predecessor invariant collapses `l₀ ∈ S_guess` and `l₀ ∈ S_mix`**:
   - From `|S_mix c| = 3 ≤ |G_mix c| ≤ c.size ≤ 3` and `|S_obs c| = 4` (`S_obs c ⊆ {0..4}`), the circuit has `c.size = 3`, `G_mix c = univ`, `G_guess c = ∅`, `|guessInIndices c| = 57`, and a unique missing low bit `l₀ ∈ {0..4} \ S_obs c`.
   - Whether `l₀ ∉ S_mix c` (choose `(r_a, r_b) = (0, 1)`) or `l₀ ∈ S_mix c` at gate `r_l ∈ {0, 1, 2}` (choose `r_a < r_b` to be the other two gates, using `W.tr w (.gate r_l) = w_{l₀} = o_{l₀}(w)` by `hobs.low_lt5`), we obtain two distinct high mixed outputs `a, b ≥ 5` at gates `r_a, r_b ∈ G_mix c` satisfying the exact same predecessor invariants: every gate `< r_a` evaluates to some `o_i(w)`, and every gate `< r_b` evaluates to some `o_i(w)` or to `w_a`.
   - Consequently, `card57_obs4_mix3_impossible` decomposes into 5 completely independent, parallel subgoals: `obs4_mix3_topology` (`s1`), `first_high_mix_extra_wire` (`s2`), `second_high_mix_extra_wire` (`s3`), `obs_extra_wire_collision_impossible` (`s4`), and `obs_allOnes_forcing_witness` (`s5`).
2. **Unified all-ones forcing witness (`s5`)**:
   - For any `l₀ < 5`, `a ≥ 5`, and `i₀ : Fin 64`, there exists `w : u64` with `w_{l₀} = true`, `∀ m ≥ 5, m ≠ a → w_m = true`, and `w_a ⊕ o_{i₀}(w) = true` (taking `allOnes ⊕ 2^a` when `i₀ = l₀`, and `pair_01_B1 i₀ l₀` when `i₀ ≠ l₀`). This closes the all-ones forcing branch uniformly whether `l₀ ∈ S_guess c` or `l₀ ∈ S_mix c`.
3. **Empirical verification (`scratch/verify_obs4_mix3.py`)**:
   - Verified against bit-exact `decorationObs 1 1` from `Minecraft/Reference.lean`: 0 failures across all 237,888 triples of `obs_xor_ne_highBit_bit`, all 241,664 triples of `obs_xor2_ne_highBit`, all 4,032 pairs of `obs_pair_xor_ne_highBits`, and all 18,880 triples of `obs_allOnes_forcing_witness`.
   - Confirmed via a concrete `D = 60` toy circuit that `hforce1` is mathematically essential.
4. **Source attribution**: Proof structure adapted from `Minecraft/Decoration/Example_1_0.lean` (`mixed_allThree_impossible`, lines 3545–3601) and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.

## Formal proof (prover, direct)
- `card57_obs4_mix3_impossible` is **proved directly** in `proof_scaffold.lean` (no subgoals); axioms: propext, Classical.choice, Quot.sound.
- **Divergence** from blueprint: s1-s5 were not split into child nodes. They are realised as local `have`s in one proof:
  `s1` = the topology block (`hsize3`, `hGmix_all`, `honto`, `l₀`/`hcls`, `hJcard`, `hJ`) plus the three-way choice of gates at the end;
  `s2` and `s3` are merged into one extraction `extract`, parametrised by a Prop `A` (the "earlier gate equals w_a" class is allowed only when `A`); the first gate uses `A := False`, the second `A := True`. Its Boolean case analysis is `core`.
  `s4`/`s5` are the two branches of `finish` (the `hforce1` pigeonhole branch and the all-ones forcing branch). No `[CRUX]` was tagged; nothing was delegated.
- Reusable pattern for siblings: `gate_cases` (an xor/and gate of two earlier wires with union support), `gate_lt`, `tr_out`/`tr_obs`/`tr_guess`, and the barriers `and_bar`, `xor2_bar` (lin_indep with mask `twoPow i₁ ^^^ twoPow i₂`, c1=false, chi=true), and `xb_bar` are all self-contained inside the proof and can be copied.
