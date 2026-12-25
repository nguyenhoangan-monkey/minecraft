# Findings: regime_card57_impossible

## Key Mathematical Findings & Adversarial Fixes (Revision 1)

Independent verification script: `scratch/verify_card57.py` (all checks passed).

1. **Five-way disjoint topology decomposition:**
   From `S_obs c ⊆ {0..4}`, `(S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`, `(S_obs c).card + 57 + (S_mix c).card = 64`, and `gate_classes_card`, the target splits cleanly into five mutually exclusive, parallel subregimes:
   - `regime57_obs4_allMix_impossible`: `|S_obs| = 4, |S_mix| = 3, c.size = 3, G_mix = univ` (`R57a`).
   - `regime57_obs5_twoMix_noGuess_impossible`: `S_obs = {0..4}, |S_mix| = 2, |G_mix| = 2, G_guess = ∅` (`R57b.1 + R57b.2`).
   - `regime57_obs5_twoMix_oneGuess_impossible`: `S_obs = {0..4}, |S_mix| = 2, |G_mix| = 2, |G_guess| = 1, c.size = 3` (`R57b.3`).
   - `regime57_obs5_threeMix_gate0Out_impossible`: `S_obs = {0..4}, |S_mix| = 2, G_mix = univ, c.size = 3`, gate `0` is an output (`R57b.4` Choice `(0,1)` and `(0,2)`).
   - `regime57_obs5_threeMix_gate0Unused_impossible`: `S_obs = {0..4}, |S_mix| = 2, G_mix = univ, c.size = 3`, gate `0` is unused (`R57b.4` Choice `(1,2)`).

2. **Fixed gap from parent blueprint in `R57b.4` Choice `(1, 2)` (`j₀ ∈ J, isXor₀ = false, u = r₀`):**
   When `r₀ = o_{i₀} ∧ w_{m₀}` and `r₁` reads `u = r₀`, the extra wire is `digit α₁ = w_a ⊕ (o_{i₀} ∧ w_{m₀})`, which is **nonlinear** (not a `LinWire2` wire). Refuted cleanly by observing that EVERY wire in `Z = {J, w_a, r₀, α₁}` vanishes both on all `0..31` and at `w = 2^b`, so `(Z, Z)` fails at `2^b`, `(o_l, Z)` fails at `obs_single_lo l true`, and `(o_l, o_{l'})` is syntactically forbidden (`r₂ ∈ G_mix c`).

3. **Upgraded `unified_final_gate_impossible` to `wt(maskO) ≤ 2` (`LinWire2 obs b`):**
   Representing wires as `gf2InnerProduct maskO (obs w) ^^ gf2InnerProduct maskW w` with `wt(maskO) ≤ 2`, `(maskW)_b = false`, and `∀ l < 5, (maskW)_l = false` unifies linear/AND exclusion across `R57b.3` (Subcase 3a.1/3a.2/3b), `R57b.4` Choice `(0,1)/(0,2)` (`isXor₁ = true`), and `R57b.4` Choice `(1,2)` (States 1-xor, 2, 3, and non-`j₀` State 4).

4. **Syntactic `wireUsesObs` edge cases audited:**
   - In `R57a` (`u = b < 5`), `r₁ = o_u` syntactically lies in `G_mix c`, so `(r₁, o_i)` and `(r₁, r₁)` are syntactically valid arguments for `r₂`; both are discharged by `obs_and_ne_highBit` and `obs_mask_ne_high_seed_mask`.
   - In `R57b.3` Shapes (ii) and (iii.1), guess inputs `α₀, p, q` do NOT satisfy `wireUsesObs`, so `r₁ ∈ G_mix c` pairing a new `α₁` with another wire must pair it with `{o_{i₁}, r₀ (= w_a)}`.


## Formal Decomposition Plan (Prover)

### 1. Mathematical Strategy
Realize the Plan of Record in `scratch/blueprint.md` directly: prove the gate-class cardinality identity `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size` inline (`[s1]`), combine it with `hobsSub`, `hmixle`, `hsize`, `hsum`, and `hcard57` to split into the five exhaustive, mutually exclusive circuit topologies, and discharge each topology via its dedicated `[LEMMA]` subgoal (`[s2]`–`[s6]`) in `-- [START_SUBGOALS]` (`[s7]`). No new global definitions are added to `-- [START_DEFINITIONS]`, keeping the shared header clean and avoiding any risk of global symbol collision.

### 2. Proposed Lemmas
1. `regime57_obs4_allMix_impossible`: `|S_obs| = 4`, `|S_guess| = 57`, `|S_mix| = 3`, `c.size = 3`, `G_mix = Finset.univ` (`[s2]`).
2. `regime57_obs5_twoMix_noGuess_impossible`: `S_obs = {0..4}`, `|S_guess| = 57`, `|S_mix| = 2`, `|G_mix| = 2`, `G_guess = ∅` (`[s3]`).
3. `regime57_obs5_twoMix_oneGuess_impossible`: `S_obs = {0..4}`, `|S_guess| = 57`, `|S_mix| = 2`, `|G_mix| = 2`, `|G_guess| = 1`, `c.size = 3` (`[s4]`).
4. `regime57_obs5_threeMix_gate0Out_impossible`: `S_obs = {0..4}`, `|S_guess| = 57`, `|S_mix| = 2`, `c.size = 3`, `G_mix = Finset.univ`, `∃ a : Fin 64, c.outputs a = Cslib.Circuits.Wire.gate ⟨0, by omega⟩` (`[s5]`).
5. `regime57_obs5_threeMix_gate0Unused_impossible`: `S_obs = {0..4}`, `|S_guess| = 57`, `|S_mix| = 2`, `c.size = 3`, `G_mix = Finset.univ`, `∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate ⟨0, by omega⟩` (`[s6]`).

### 3. Integration Plan
In `-- [START_PROOF]`, prove `hgate_card : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size` via three `Finset.card_filter_add_card_filter_not` splits on `Finset.univ : Finset (Fin c.size)`. Derive `(S_obs c).card ≤ 5` from `hobsSub`, `(S_mix c).card ≤ 3` from `hmixle`, `hgate_card`, and `hsize`, and split `((S_obs c).card, (S_mix c).card)` into `(4, 3)` (Branch A → `regime57_obs4_allMix_impossible`) and `(5, 2)` (Branch B, giving `S_obs c = {0,1,2,3,4}`). Inside Branch B, split `(G_mix c).card ∈ {2, 3}`: for `2`, split `(G_guess c).card ∈ {0, 1}` (B1 → `regime57_obs5_twoMix_noGuess_impossible`, B2 → `regime57_obs5_twoMix_oneGuess_impossible`); for `3`, split on whether gate `0` is an output (B3a → `regime57_obs5_threeMix_gate0Out_impossible`, B3b → `regime57_obs5_threeMix_gate0Unused_impossible`).

### 4. Divergence
None. Every `[ELEM]` step (`[s1]`, `[s7]`) is proved inline in `-- [START_PROOF]`, and every `[LEMMA]` step (`[s2]`–`[s6]`) is realized verbatim in `-- [START_SUBGOALS]`. (Note: the blueprint has no single `[CRUX]` tag because the difficulty is distributed across the five independent topology subgoals `[s2]`–`[s6]`, all five of which are preserved faithfully.)
