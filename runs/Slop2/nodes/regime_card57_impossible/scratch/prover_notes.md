# Prover Notes: `regime_card57_impossible`

## 1. Mathematical Idea & Decomposition Structure

The target theorem `regime_card57_impossible` asserts that no GF(2) circuit `c` of size `≤ 3` over a mixed-radix base list `rs` with `rs.prod ≤ 2 ^ 58` can invert an observation function `obs : u64 → u64` satisfying `DecObsProps11 obs` when:
- `c.outputs` is injective (`hinj`) and every output has nonempty wire support (`hnonconst`),
- `2 ^ (S_guess c).card ≤ rs.prod` (`hcap`),
- `S_obs c ⊆ {0, 1, 2, 3, 4}` (`hobsSub`),
- `(S_guess c).card = 57` (`h57`).

The mathematical argument combines two orthogonal mechanisms:
1. **Generalized mixed-radix all-ones support forcing (`digitBits_allOnes_forcing_k`)**: a pure arithmetic lemma on `List ℕ` and `digitBits`. For any `rs : List ℕ`, `M k : ℕ`, `J : Finset (Fin (digitWidth rs))` with `rs.prod ≤ 2 ^ (M + k)` and `J.card = M`, either `digitWidth rs ≤ M + k` or every guess `g : Fin rs.prod` with `∀ j ∈ J, digitBits rs g j = true` sets strictly fewer than `k` bits outside `J` to `true`.
   - At `(M, k) = (57, 1)` (using `rs.prod ≤ 2 ^ 58`): either `digitWidth rs ≤ 58`, or on any guess setting all 57 bits of `J` to `true`, every extra bit `e ∉ J` must be `false` (`hforce1`).
   - At `(M, k) = (56, 2)` (using `rs.prod ≤ 2 ^ 58`): either `digitWidth rs ≤ 58`, or on any guess setting all 56 bits of `J` to `true`, no two distinct extra bits `e₁ ≠ e₂` outside `J` can both be `true` (`hforce2`).
2. **Exact topological partition of 3-gate circuits at `|S_guess| = 57`**:
   - **Output partition**: Because every output wire has nonempty wire support (`hnonconst`), each `k : Fin 64` uses at least one observation or guess input. Partitioning `Finset.univ : Finset (Fin 64)` first by `wireUsesObs c (c.outputs k)` and then by `wireUsesGuess c (c.outputs k)` (with the `(¬obs, ¬guess)` class empty by `hnonconst`) yields:
     `|(S_obs c)| + |(S_guess c)| + |(S_mix c)| = 64`.
     With `|(S_guess c)| = 57`, this gives `|(S_obs c)| + |(S_mix c)| = 7`.
   - **Gate partition**: Partitioning `Finset.univ : Finset (Fin c.size)` by `wireUsesObs c (.gate r)` and `wireUsesGuess c (.gate r)` yields:
     `|(G_const c)| + |(G_obs c)| + |(G_guess c)| + |(G_mix c)| = c.size ≤ 3`.
   - **Mixed output bound**: Every `k ∈ S_mix c` has `c.outputs k` using both an observation input (`< 64`) and a guess input (`≥ 64`). An input wire `Wire.input idx` has singleton support `{idx}`, so it cannot use both; hence `c.outputs k = Wire.gate r` for some `r ∈ G_mix c`. By injectivity of `c.outputs` and `Wire.gate`, `|(S_mix c)| ≤ |(G_mix c)| ≤ c.size ≤ 3`.
   - **Obs-only output bound**: Since `S_obs c ⊆ {0, 1, 2, 3, 4}` and `|{0, 1, 2, 3, 4}| = 5`, we have `|(S_obs c)| ≤ 5`.
   - **Exhaustive 6-way split**: From `|(S_obs c)| + |(S_mix c)| = 7`, `|(S_obs c)| ≤ 5`, and `|(S_mix c)| ≤ 3`, exactly two `(S_obs, S_mix)` cardinality pairs are possible:
     1. `|S_obs c| = 4 ∧ |S_mix c| = 3` → discharged by `card57_obs4_mix3_impossible` (with `hforce1`).
     2. `|S_obs c| = 5 ∧ |S_mix c| = 2`: then `S_obs c = {0, 1, 2, 3, 4}` (by `Finset.eq_of_subset_of_card_le`) and `|G_mix c| ≥ |S_mix c| = 2`, so `|G_const c| + |G_obs c| + |G_guess c| ≤ 1`. Thus the non-mixed gate counts split exhaustively into five pairwise-disjoint cases:
        - `|G_obs c| = 1` → discharged by `card57_oneObs_impossible` (with `hforce1`).
        - `|G_const c| = 1` → discharged by `card57_oneConst_impossible` (with `hforce1`).
        - `|G_guess c| = 1` and `∃ r ∈ G_guess c, ∃ k, c.outputs k = .gate r` → discharged by `card57_oneGuess_output_impossible` (with `hforce2`).
        - `|G_guess c| = 1` and `∀ r ∈ G_guess c, ∀ k, c.outputs k ≠ .gate r` → discharged by `card57_oneGuess_nonOutput_impossible` (with `hforce1`).
        - `|G_const c| = 0 ∧ |G_obs c| = 0 ∧ |G_guess c| = 0` → discharged by `card57_allMix_impossible` (with `hforce1`).

## 2. Detailed Verification of Glue (`s2`, `s9`)

1. **Deriving `hforce1` from `digitBits_allOnes_forcing_k`**:
   Given `J : Finset (Fin (digitWidth rs))` with `hJ : J.card = 57`, apply `digitBits_allOnes_forcing_k rs 57 1 J hprod_le hJ`.
   - Left branch: `digitWidth rs ≤ 57 + 1 = 58`.
   - Right branch: given `g : Fin rs.prod`, `hg : ∀ j ∈ J, digitBits rs g j = true`, `e : Fin (digitWidth rs)`, `he : e ∉ J`:
     Case split on `hbit : digitBits rs g e`. If `false`, done. If `true`, then `e ∈ Finset.univ.filter (fun x => x ∉ J ∧ digitBits rs g x = true)`, so that filter has cardinality `≥ 1`, contradicting `< 1`.
2. **Deriving `hforce2` from `digitBits_allOnes_forcing_k`**:
   Given `J : Finset (Fin (digitWidth rs))` with `hJ : J.card = 56`, apply `digitBits_allOnes_forcing_k rs 56 2 J hprod_le hJ`.
   - Left branch: `digitWidth rs ≤ 56 + 2 = 58`.
   - Right branch: given `g`, `hg`, `e₁`, `e₂`, `he₁`, `he₂`, `hne`, `⟨h1, h2⟩`:
     Both `e₁` and `e₂` lie in `E := Finset.univ.filter (fun x => x ∉ J ∧ digitBits rs g x = true)`, so `{e₁, e₂} ⊆ E`. By `Finset.card_pair hne`, `2 = ({e₁, e₂}).card ≤ E.card < 2`, contradiction.
3. **Inline cardinality bounds**:
   - `output_classes_card`: exact 3-filter partition on `Finset.univ : Finset (Fin 64)`, using `hnonconst` to show the `(¬obs, ¬guess)` filter is empty.
   - `gate_classes_card`: exact 3-filter partition on `Finset.univ : Finset (Fin c.size)`.
   - `S_mix_card_le`: show every `k ∈ S_mix c` maps under `c.outputs` into `(G_mix c).image Wire.gate` (since `Wire.input idx` has support `{idx}` by `Cslib.Circuits.Program.wireSupport_input`, contradicting `idx.val < 64 ∧ 64 ≤ idx.val`), then compare image cardinalities via `hinj` and `Cslib.Circuits.Wire.gate.inj`.
   - `card5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide`.

## 3. Audit of All 7 Subgoals (`s1`, `s3`–`s8`)

- `digitBits_allOnes_forcing_k`: verified for `rs = []`, `0 ∈ rs`, `1 ∈ rs`, `k = 0`, `M = 0`. Unconditionally true.
- `card57_obs4_mix3_impossible`: verified both subcases `l₀ ∈ S_guess` (including `i₀ = l₀` via `allOnes ⊕ 2^{a₀}`) and `l₀ ∈ S_mix` (including `r_p`/`r_q` reading `r_l` and an obs input).
- `card57_allMix_impossible`: verified `(0, 1)`, `(0, 2)`, and `(1, 2)` (`α₀ ∈ J` and `α₀ ∉ J`, `isXor₀ = false` and `true`, including `2^a ⊕ 2^b` and `p = q`).
- `card57_oneObs_impossible`: verified arbitrary position of `r_o`, both `isXor_o = true` and `false`, and `p = q` in `w_a ⊕ o_p ⊕ o_q`.
- `card57_oneConst_impossible`: verified arbitrary position of `κ` and `b₀ = true` in `AND(κ, v)`.
- `card57_oneGuess_nonOutput_impossible`: verified arbitrary position of `γ`, `D = 57` boundary case, and `D = 58` for both `Y = guess α` and `Y = .gate γ`.
- `card57_oneGuess_output_impossible`: verified arbitrary position of `γ`, `J = guessInIndices c` of size `56`, `H` constraining only `(S_guess c).erase k₀`, and all four forms (1)–(4).

All 7 subgoals are directly realized from `scratch/blueprint.md` with zero divergence.
