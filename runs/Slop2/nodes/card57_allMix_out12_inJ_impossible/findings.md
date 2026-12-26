# Findings: card57_allMix_out12_inJ_impossible

## Informal plan, Revision 1 (no children)
1. The target is true and needs no decomposition: a single finite case analysis, all steps `[ELEM]`
   (see `scratch/blueprint.md`).
2. Step A (gate 1 = `w_a`): evaluating at `B0`, `B1`, `2^a` kills every argument pair except
   `XOR(P, d_{α₁})` with `α₁ ∉ J`, `P ∈ {o_{i₁}, g0}`; hence `d_{α₁} = w_a ⊕ P`. This holds with no use of
   `hforceJ` (so `D = 57` dies here). AND is killed on `B1` alone (`pair_00_B1` / `pair_11_B1`).
   Gate 1 obs-usage (`hGmix`, natAdd inputs have support `{64 + j}`) orients the pair.
3. Forcing branch: on `B1` all `J`-digits are 1, so `d_{α₁} = 0`, so `P ≡ 1` on `B1`; contradiction.
4. `D ≤ 58` branch: `α₁` unique outside `J`; on `S_b = B0 ∪ {2^b}` every wire before gate 2 is `0` or
   a single `o_q`; gate 2 (AND/XOR of two such) cannot equal `w_b` (0 on `B0`, 1 at `2^b`).
5. Unlike the parent's sketch, `lin_indep` / `obs_linear_ne_highBit` is NOT needed: case `(O i₁, G0)`
   with `isXor₀ = true` closes by `by_cases i₁ = i₀` (`2^a`) / `pair_01_B0 i₁ i₀`.
6. Case table mechanically checked with all index-coincidence patterns: `scratch/check_cases.py` (PASS).
7. DecObsProps11 fields used: only `pair_11_B0`, `pair_01_B0`, `pair_00_B1`, `pair_11_B1`.

## Formal proof (proved directly, no children)
- Proved in one file, with no subgoals. Axioms: propext, Classical.choice, Quot.sound.
- Divergence (structural only): blueprint s3 (XOR, non-survivor cases) and s7 are both instances of one
  local fact `hkey`. Call a word t-low when every seed bit s >= 5 other than t is 0. If f and g both equal
  `κ && o_q` on t-low words, then no AND/XOR of f and g equals w_t. Proof: test at `2^t` and at `B0 r`
  with pair_11_B0 / pair_01_B0 (8 cases). Wires o_i, J-digits, gate 0 (uses m₀ ≠ a,b) and, under D<=58,
  gate 1 and d_{α₁} all have this form, so s3 uses `hkey a`, s7 uses `hkey b`. The [CRUX] (Step A, s3)
  is the `hA` block of the proof: orient gate 1 so that P is obs-using, kill AND on B1, the survivor gives
  d_{α₁} = w_a ^^ pv, and every other XOR case dies by `hkey a`.
