# Prover Notes: `card57_oneConst_impossible`

## Core Mathematical Idea
We prove `card57_oneConst_impossible` **directly inline** inside `-- [START_PROOF]` (leaving `-- [START_SUBGOALS]` empty), realizing the entire mathematical proof of `scratch/blueprint.md` cleanly in one file:
1. **GF(2) affine exclusion (`affine_barrier`)**: Using `DecObsProps11.lin_indep` on `seed64` and a single unit-vector evaluation at `BitVec.twoPow 64 b.val`, no high seed bit `w_b` (`5 ≤ b.val`) can equal an affine GF(2) combination of `≤ 4` observation bits, arbitrarily many high seed bits `m ≠ b`, and a constant `c₀`.
2. **Rigid 3-gate circuit topology**: From `c.size ≤ 3`, `|S_mix| = 2 ≤ |G_mix|`, and `|G_const| = 1`, we get `c.size = 3`, `|G_mix| = 2`, `G_obs = G_guess = ∅`, `|guessInIndices c| = 57` (each `j ∈ J` corresponding to a direct guess output `m ∈ S_guess c` with `5 ≤ m.val`), a unique empty-support gate `κ` evaluating to a constant `b₀`, and ordered mixed gates `r₀ < r₁` outputting distinct high bits `a, b ∈ S_mix c` (`5 ≤ a.val, b.val`). Gate `r₀` cannot read `κ` (empty support) or any later gate, so `r₀` must be a binary `xor`/`and` of one obs input `i₀` and one guess input `α₀`; gate `r₁` is a binary `xor`/`and` of two wires whose gate arguments lie in `{κ, r₀}`.
3. **Cross-domain semantic refutation**:
   - On `r₀`: `AND` is refuted by `pair_00_B1 i₀ i₀` (`w_a = true`, `o_{i₀} = false`), so `r₀` is `XOR`. Membership `α₀ ∈ J` is refuted by `pair_11_B0 i₀ i₀` (`w_a = w_m = false`, `o_{i₀} = true`), so `α₀ ∉ J` and `digit(α₀) = w_a ^^ o_{i₀}`.
   - Applying `hforce1` to `J`: the all-ones forcing branch fails on `pair_00_B1 i₀ i₀` (where all `j ∈ J` are `true` yet `digit(α₀) = true ^^ false = true`). Thus `digitWidth rs ≤ 58`, forcing `insert α₀ J = Finset.univ`, so every guess index is in `J ∪ {α₀}`.
   - On `r₁`:
     - If `r₁` is `AND`: every non-`κ` wire `z` before `r₁` (whether `o_i`, `w_m` with `m ≠ b`, `w_a ^^ o_{i₀}`, or `w_a`) admits a witness `w` with `w_b = true` and `tr(w, z) = false` (via `pair_00_B1`, `2^b`, `pair_11_B1`, `2^b` respectively), contradicting `w_b = u && v`. If both inputs are `κ`, `w_b` is constant, contradicted by `0#64` vs `2^b`.
     - If `r₁` is `XOR`: every wire before `r₁` is affine with `≤ 1` obs bit and high seed bits `≠ b`, so `w_b = u ^^ v` is affine with `≤ 2 ≤ 4` obs bits and high seed bits `≠ b`, refuted by `affine_barrier`.

## Detailed Step-by-Step Verification

### Part 1: GF(2) Affine Exclusion (`affine_barrier`)
Let `b : Fin 64` with `5 ≤ b.val`, `L : List (Fin 64)` with `L.length ≤ 4`, `T : List (Fin 64)` with `∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b`, and `c₀ : Bool`. Assume:
`heq : ∀ w : u64, w.getLsbD b.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T.foldr (fun m acc => w.getLsbD m.val ^^ acc) c₀)`.

1. **Mask-dot identity**: By induction on `L`,
   `L.foldr (fun i acc => v.getLsbD i.val ^^ acc) acc = (gf2InnerProduct (obsMask L) v ^^ acc)`.
   - `[]`: `obsMask [] = 0#64`, `gf2Dot_zero` gives `false ^^ acc = acc`.
   - `i :: L'`: `obsMask (i :: L') = BitVec.twoPow 64 i.val ^^^ obsMask L'`. Using `gf2Dot_xor`, `gf2Dot_unit`, IH, and `Bool.xor_assoc`.
2. **Weight bound**: By induction on `L`,
   `(Finset.univ.filter (fun j : Fin 64 => (obsMask L).getLsbD j.val = true)).card ≤ L.length`.
   - `[]`: filter is empty (`BitVec.getLsbD_zero`).
   - `i :: L'`: filter for `BitVec.twoPow 64 i.val ^^^ obsMask L'` is a subset of `insert i` of the filter for `obsMask L'` (for `j ≠ i`, `(BitVec.twoPow 64 i.val).getLsbD j.val = false` by `BitVec.getLsbD_twoPow`). Apply `Finset.card_le_card` and `Finset.card_insert_le`.
3. **High bits of `B₀`, `B₁`, and `seed64`**:
   - For `r : Fin 32` and `m : Fin 64` with `5 ≤ m.val`: `r.val < 32 = 2^5 ≤ 2^m.val`, so `(BitVec.ofNat 64 r.val).getLsbD m.val = false` (via `BitVec.getLsbD_ofNat` and `Nat.testBit_lt_two_pow`) and `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD m.val = true`.
   - Consequently, for all `r : Fin 64` and `m : Fin 64` with `5 ≤ m.val`, `(seed64 r).getLsbD m.val = decide (32 ≤ r.val)`.
4. **Constant XOR fold**: By induction on `T`,
   `T.foldr (fun _ acc => x ^^ acc) c₀ = (c₀ ^^ (decide (T.length % 2 = 1) && x))`.
   Also by induction on `T` using `hT`,
   `T.foldr (fun m acc => (seed64 r).getLsbD m.val ^^ acc) c₀ = T.foldr (fun _ acc => decide (32 ≤ r.val) ^^ acc) c₀`.
5. **Apply `hobs.lin_indep`**: Let `χ := decide (T.length % 2 = 0)`. Then `decide (T.length % 2 = 1) = !χ`. From `heq (seed64 r)`, `decide (32 ≤ r.val) = gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ (c₀ ^^ (!χ && decide (32 ≤ r.val)))`, which by finite Boolean check gives `(gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ c₀ ^^ (χ && decide (32 ≤ r.val))) = false`. Since weight `≤ L.length + 1 + 1 ≤ 6`, `hobs.lin_indep` yields `obsMask L = 0#64` and `c₀ = false`.
6. **Unit-vector evaluation**: Specializing `heq (BitVec.twoPow 64 b.val)` gives LHS `= true` (`BitVec.getLsbD_twoPow`, `b.isLt`) and RHS `= false ^^ T.foldr (fun m acc => (BitVec.twoPow 64 b.val).getLsbD m.val ^^ acc) false = false` (since `∀ m ∈ T, m ≠ b` implies every bit is `false`). Contradiction `true = false`.

### Part 2: Circuit Topology
1. Gate partition: `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.
2. Every `k ∈ S_mix c` has `c.outputs k = .gate r` with `r ∈ G_mix c` (an input wire has singleton support, impossible for both `< 64` and `≥ 64`). Injectivity of `c.outputs` and `Wire.gate` gives `2 = (S_mix c).card ≤ (G_mix c).card`.
3. With `hsize : c.size ≤ 3` and `hGc1 : (G_const c).card = 1`, `omega` gives `c.size = 3`, `(G_mix c).card = 2`, `(G_obs c).card = 0`, `(G_guess c).card = 0`, so `G_obs c = ∅` and `G_guess c = ∅`.
4. Bijection `S_guess c ≃ guessInIndices c`: Every `k ∈ S_guess c` cannot map to `.gate r` (else `r ∈ G_guess c = ∅`), so `c.outputs k = .input (Fin.natAdd 64 j)` for unique `j : Fin D`. Conversely every `j ∈ guessInIndices c` has `m` with `c.outputs m = .input (Fin.natAdd 64 j)`, which has `m ∈ S_guess c` and `5 ≤ m.val` (since `m ∉ S_obs c = {0, 1, 2, 3, 4}`). By `Finset.card_bij`, `(guessInIndices c).card = 57`.
5. `G_const c = {κ}` has `wireSupport (.gate κ) = ∅`, so by `Program.trace_congr`, `∀ x, trace x (.gate κ) = b₀`.
6. `G_mix c = {r₀, r₁}` with `r₀ < r₁`. Every `k : Fin c.size` lies in `{κ, r₀, r₁}`, so `k < r₀ → k = κ` and `k < r₁ → k = κ ∨ k = r₀`. Equality of images `(S_mix c).image c.outputs = (G_mix c).image Wire.gate` yields `a, b ∈ S_mix c` with `c.outputs a = .gate r₀`, `c.outputs b = .gate r₁`, `a ≠ b`, `5 ≤ a.val`, `5 ≤ b.val`.
7. By `program_wire_gate_lt` and `gf2_gate_cases`:
   - `r₁` is `boolBin isXor₁ (trace u) (trace v)` with gate arguments of `u, v` in `{κ, r₀}`.
   - `r₀` is `boolBin isXor₀ (trace w₁) (trace w₂)` with `wireSupport (.gate r₀) = wireSupport w₁ ∪ wireSupport w₂` and gate arguments `< r₀` (hence `= κ`, empty support). Neither `w₁` nor `w₂` can use both obs and guess, so one is obs-only (must be `.input (Fin.castAdd D i₀)` since `G_obs = ∅` and `κ` has empty support) and the other is guess-only (must be `.input (Fin.natAdd 64 α₀)` since `G_guess = ∅` and `κ` has empty support). By `boolBin_comm`, `trace x (.gate r₀) = boolBin isXor₀ (x (Fin.castAdd D i₀)) (x (Fin.natAdd 64 α₀))`.

### Part 3: Semantic Refutation
Define `W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩` and `J := guessInIndices c`.
- `hr₀_eq w : w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀)`
- `hr₁_eq w : w.getLsbD b.val = boolBin isXor₁ (W.tr w u) (W.tr w v)`
- `hκ_eq w : W.tr w (.gate κ) = b₀`
- `isXor₀ = false` contradicts `hobs.pair_00_B1 i₀ i₀`. Hence `isXor₀ = true`.
- `α₀ ∈ J` contradicts `hobs.pair_11_B0 i₀ i₀`. Hence `α₀ ∉ J` and `W.digit w α₀ = w.getLsbD a.val ^^ (obs w).getLsbD i₀.val`.
- `hforce1 J hJcard`: right branch contradicts `hobs.pair_00_B1 i₀ i₀` (all `j ∈ J` are `true`, forcing `W.digit w α₀ = false`, whereas `true ^^ false = true`). Left branch `D ≤ 58` forces `insert α₀ J = Finset.univ` (`∀ j, j ∈ J ∨ j = α₀`).
- If `isXor₁ = false`: every non-`κ` wire `z` before `r₁` has a witness `w` with `w_b = true` and `W.tr w z = false` (`o_i` via `pair_00_B1 i i`; `j ∈ J` via `2^b`; `α₀` via `pair_11_B1 i₀ i₀`; `r₀` via `2^b`). Thus `u ≠ .gate κ` and `v ≠ .gate κ` fail; `u = v = .gate κ` fails by `0#64` vs `2^b`.
- If `isXor₁ = true`: every wire `z` before `r₁` is represented as `(Lz, Tz, cz)` with `Lz.length ≤ 1` and `∀ m ∈ Tz, 5 ≤ m.val ∧ m ≠ b`. Appending `(Lu, Tu, cu)` and `(Lv, Tv, cv)` yields an affine representation of `w_b` with `(Lu ++ Lv).length ≤ 2 ≤ 4`, refuted by Part 1 (`affine_barrier`).
