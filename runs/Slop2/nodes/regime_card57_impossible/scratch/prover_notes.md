# Prover Notes: `regime_card57_impossible`

## Core Mathematical Idea
Structural cardinality partitioning of the circuit's output wire classes (`S_obs`, `S_guess`, `S_mix`) and gate wire classes (`G_const`, `G_obs`, `G_guess`, `G_mix`), realizing the Plan of Record in `scratch/blueprint.md` (`[s1]`–`[s7]`) into five mutually exclusive, parallel circuit-topology lemmas (`[s2]`–`[s6]`).

## Closed Informal Proof of the Top-Level Partition (`[s1]` + `[s7]`)

We are given a GF(2) circuit `c : Gf2Circuit (64 + digitWidth rs) 64` with:
- `hobs : DecObsProps11 obs`, `hprod : rs.prod ≤ 2 ^ 58`, `hsupp` (mixed-radix true-bit support bound),
- `hsize : c.size ≤ 3`, `hinv : CircuitInverts obs rs c`, `hinj : Function.Injective c.outputs`,
- `hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`,
- `hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64`,
- `hmixle : (S_mix c).card ≤ (G_mix c).card`,
- `hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`,
- `hcard57 : (S_guess c).card = 57`.

### Step 1: Gate-class partition identity (`gate_classes_card`)
Consider the four gate classes `G_const c`, `G_obs c`, `G_guess c`, `G_mix c`, defined as filters of `(Finset.univ : Finset (Fin c.size))` by the four truth assignments to the pair of predicates
`P r := wireUsesObs c (Cslib.Circuits.Wire.gate r)` and `Q r := wireUsesGuess c (Cslib.Circuits.Wire.gate r)`:
- `G_const c = Finset.univ.filter (fun r => ¬ P r ∧ ¬ Q r)`
- `G_obs c   = Finset.univ.filter (fun r => P r ∧ ¬ Q r)`
- `G_guess c = Finset.univ.filter (fun r => ¬ P r ∧ Q r)`
- `G_mix c   = Finset.univ.filter (fun r => P r ∧ Q r)`

Using `Finset.card_filter_add_card_filter_not` three times (first partitioning `Finset.univ` by `P`, then partitioning each half by `Q`, noting `Finset.filter_filter`):
- `(Finset.univ.filter P).card + (Finset.univ.filter (fun r => ¬ P r)).card = (Finset.univ : Finset (Fin c.size)).card = c.size`,
- `(G_mix c).card + (G_obs c).card = (Finset.univ.filter P).card`,
- `(G_guess c).card + (G_const c).card = (Finset.univ.filter (fun r => ¬ P r)).card`.
Summing gives:
`(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.

### Step 2: Cardinality bounds and 5-way exhaustive split
1. From `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}`, `Finset.card_le_card hobsSub` gives `(S_obs c).card ≤ ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5`.
2. From `gate_classes_card`, `hsize : c.size ≤ 3`, and `hmixle : (S_mix c).card ≤ (G_mix c).card`, we obtain `(S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`.
3. From `hsum` and `hcard57`, `(S_obs c).card + (S_mix c).card = 7`.

By integer arithmetic (`omega`), there are exactly two possibilities for `((S_obs c).card, (S_mix c).card)`:

- **Branch A (`(S_obs c).card = 4` and `(S_mix c).card = 3`):**
  Since `3 = (S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`, we have `(G_mix c).card = 3` and `c.size = 3`.
  By `Finset.eq_univ_of_card` (with `Fintype.card (Fin c.size) = c.size = 3`), `G_mix c = Finset.univ`.
  This satisfies all hypotheses of **`regime57_obs4_allMix_impossible`**, deriving `False`.

- **Branch B (`(S_obs c).card = 5` and `(S_mix c).card = 2`):**
  Since `S_obs c ⊆ {0, 1, 2, 3, 4}` and `({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 ≤ (S_obs c).card`, `Finset.eq_of_subset_of_card_le` gives `S_obs c = {0, 1, 2, 3, 4}`.
  From `2 = (S_mix c).card ≤ (G_mix c).card ≤ c.size ≤ 3`, either `(G_mix c).card = 2` or `(G_mix c).card = 3`:
  - **Branch B1 (`(G_mix c).card = 2` and `(G_guess c).card = 0`):**
    By `Finset.card_eq_zero.mp`, `G_guess c = ∅`.
    This satisfies all hypotheses of **`regime57_obs5_twoMix_noGuess_impossible`**, deriving `False`.
  - **Branch B2 (`(G_mix c).card = 2` and `(G_guess c).card = 1`):**
    From `gate_classes_card` and `hsize : c.size ≤ 3`, `2 + 1 ≤ c.size ≤ 3`, so `c.size = 3`.
    This satisfies all hypotheses of **`regime57_obs5_twoMix_oneGuess_impossible`**, deriving `False`.
    (Note: `(G_guess c).card ≥ 2` is impossible because `(G_mix c).card + (G_guess c).card ≤ c.size ≤ 3`.)
  - **Branch B3 (`(G_mix c).card = 3`):**
    From `gate_classes_card` and `hsize`, `c.size = 3`, and `Finset.eq_univ_of_card` gives `G_mix c = Finset.univ`.
    By excluded middle on `∃ a : Fin 64, c.outputs a = Cslib.Circuits.Wire.gate ⟨0, by omega⟩`:
    - **Branch B3a (gate 0 is an output):** satisfies all hypotheses of **`regime57_obs5_threeMix_gate0Out_impossible`**, deriving `False`.
    - **Branch B3b (gate 0 is not an output):** `∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate ⟨0, by omega⟩`, satisfying all hypotheses of **`regime57_obs5_threeMix_gate0Unused_impossible`**, deriving `False`.

All five branches are exhaustive and derive `False`.

## Verification of Subgoal Soundness & Completeness
All five subgoals `[s2]`–`[s6]` in `scratch/blueprint.md` were independently audited:
- Every subgoal has a closed bedrock mathematical proof in `scratch/blueprint.md` (with all nonlinear and low-bit edge cases resolved and verified against `obsTable11`).
- No subgoal depends on any sibling; all 5 can be dispatched in parallel.
- No new global definitions are needed in `-- [START_DEFINITIONS]` — all 5 signatures use only the shared header's definitions (`DecObsProps11`, `trueBits`, `G_mix`, `G_guess`, `S_obs`, `S_guess`, `S_mix`, `CircuitInverts`) and standard Mathlib/Cslib types.
