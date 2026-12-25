# Informal Proof & Audit: `decoration_seed_3_2pow58_impossible`

## Mathematical Idea

We prove $\neg\,\mathsf{DecorationSeedTheorem}\; 1\; 0\; 3\; (2^{58})$ by **circuit-simulation reduction, syntactic wire-support classification, mixed-radix capacity/all-ones forcing, and a finite 64-seed GF(2) + nonlinear obstruction certificate**:

1. **Reduction to a 3-gate GF(2) circuit:** Unfolding `DecorationSeedTheorem 1 0 3 (2 ^ 58)` gives $N \le 2^{58}$, a guess-inversion structure `R : GuessInversion (decorationObs 1 0) (Fin N)`, and `CircuitDecoder u64 u64 3 N R.reconstruct`. Via `circuitDecoder_bitVec_iff`, this yields `ConcreteUFast u64 3 N 64 R.reconstruct`. Applying **`concreteUFast_to_gf2Fast`** (`[s1]`) simulates the `AffineLUTSpec` circuit of `affineLUTCost ≤ 3` by a `Gf2Circuit` `c` over `64 + digitWidth rs` input wires (64 observation bits + `digitWidth rs` mixed-radix guess bits) of size `c.size ≤ 3`, with `rs.prod = N ≤ 2 ^ 58` and `0 < rs.prod` (from `(R.witness 0).isLt`), satisfying `CircuitInverts (decorationObs 1 0) rs c` (taking `g := (R.witness w).cast hrs.symm`).

2. **64-seed obstruction certificate (`DecObsProps`):** Define the 64-seed test family `seed64 : Fin 64 → u64` (`r < 32` gives `BitVec.ofNat 64 r`; `32 ≤ r < 64` gives `BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r - 32)`), so bits `5..63` of `seed64 r` all equal `decide (32 ≤ r.val)`. Package the 10 required properties of `obs` in `DecObsProps obs` (low 4 bits preserved, bit 4 flipped, GF(2) linear independence up to weight 6 on `seed64` with constants `1` and `v_hi`, and 7 single-bit/pairwise nonlinear exclusions on `B0`, `B0[:16]`, `B0[16..31]`, `B1[:16]`, `B0 ∪ B1`). Lemma **`decorationSeed_empirical_props`** (`[s4]`) proves `DecObsProps (decorationObs 1 0)` using `decorationSeed_xor_mask_setWidth` and an explicit 64-word dual-matrix + bitwise certificate.

3. **Syntactic partition & obs-only classification:** Partition wires using `Program.wireSupport` into `wireUsesObs` (uses some `i < 64`) and `wireUsesGuess` (uses some `i ≥ 64`), partitioning gates into `G_const, G_obs, G_guess, G_mix` and non-constant outputs into `S_obs, S_guess, S_mix`. Lemma **`obsOnly_gate_bounds`** (`[s5]`) establishes:
   - `c.outputs` is injective and no output wire has empty `wireSupport`;
   - By `Program.trace_congr` and `Fintype.card_le_of_surjective`, `2 ^ (S_guess c).card ≤ rs.prod` (hence `(S_guess c).card ≤ 58`);
   - Obs-only outputs satisfy `S_obs c ⊆ {0,1,2,3,4}` (with bit 4 costing at least 1 `const` gate and 1 `obs` gate) and `(G_const c).card + (G_obs c).card ≤ 2`;
   - Consequently, only two regimes survive:
     - **Regime 58:** `(S_guess c).card = 58`, with either `(S_obs = {0,1,2,3,4}, g_const=1, g_obs=1, g_guess=0, g_mix=1, |S_mix|=1)` or `(S_obs ⊆ {0,1,2,3}, g_mix ≥ 2)`;
     - **Regime 57:** `S_obs = {0,1,2,3}`, `(S_guess c).card = 57`, `(S_mix c).card = 3`, `(G_mix c).card = 3`, `(G_const c).card = (G_obs c).card = (G_guess c).card = 0`.

4. **Closing Regime 58 (inline glue + `[s2]` + `[s6]`):**
   - From `2 ^ (S_guess c).card ≤ rs.prod`, `(S_guess c).card = 58`, and `rs.prod ≤ 2 ^ 58`, we obtain `rs.prod = 2 ^ 58`.
   - Lemma **`digitBits_pow_two_bijective`** (`[s2]`) yields `digitWidth rs = 58` and `Function.Bijective (digitBits rs)`.
   - Lemma **`mixed_regime_card58_impossible`** (`[s6]`) eliminates both subregimes (Subregime A and Cases B1/B2/B3 of Subregime B) against `DecObsProps`, deriving `False`.

5. **Closing Regime 57 (inline glue + `[s3]` + `[s7]`):**
   - Since `G_mix c ⊆ Finset.univ` has card `3` and `c.size ≤ 3`, we get `c.size = 3`.
   - Let `J := guessInIndices c = Finset.univ.filter (fun j : Fin (digitWidth rs) => ∃ k : Fin 64, c.outputs k = Wire.input (Fin.natAdd 64 j))`.
   - **Cardinality `J.card = 57`:** We exhibit a bijection between `S_guess c` and `J`:
     - For `k ∈ S_guess c`: `c.outputs k` cannot be `.gate r` (otherwise `r ∈ G_guess c`, contradicting `(G_guess c).card = 0`), so `c.outputs k = .input i`. Since `wireUsesGuess c (.input i)` and `wireSupport (.input i) = {i}` (`Program.wireSupport_input`), we have `64 ≤ i.val`, hence `i = Fin.natAdd 64 ⟨i.val - 64, by omega⟩` with `⟨i.val - 64, _⟩ ∈ J`.
     - Conversely, if `j ∈ J`, pick `k` with `c.outputs k = .input (Fin.natAdd 64 j)`. Since `wireSupport (.input (Fin.natAdd 64 j)) = {Fin.natAdd 64 j}` and `64 ≤ (Fin.natAdd 64 j).val`, we have `¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`, so `k ∈ S_guess c`.
     - Injectivity of `c.outputs`, `Wire.input`, and `Fin.natAdd 64` gives a bijection `S_guess c ≃ J`, whence `J.card = (S_guess c).card = 57`.
   - **Surjectivity of `g ↦ (fun j : J => digitBits rs g j.val)`:** Given `f : J → Bool`, define `w : u64` by `BitVec.ofFnLE` where bit `k` is `f ⟨j, hj⟩` if `c.outputs k = .input (Fin.natAdd 64 j)` with `hj : j ∈ J` (checked directly via matching `c.outputs k` against `.input i` and testing `64 ≤ i.val` and `⟨i.val - 64, _⟩ ∈ J`), and `false` otherwise. By `CircuitInverts`, pick `g : Fin rs.prod` with `BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (decorationObs 1 0 w) g)) = w`. For any `⟨j, hj⟩ : J`, pick `k : Fin 64` with `c.outputs k = .input (Fin.natAdd 64 j)`. Extracting bit `k.val` of both sides yields:
     `digitBits rs g j = inputWires rs _ g (Fin.natAdd 64 j) = c.program.trace gf2Interp _ (.input (Fin.natAdd 64 j)) = c.eval gf2Interp _ k = w.getLsbD k.val = f ⟨j, hj⟩`.
     Thus the restriction of `digitBits rs` to `J` is surjective.
   - Apply **`digitBits_allOnes_forcing`** (`[s3]`) at `M = 57`, `J = guessInIndices c`, using `0 < rs.prod` and `rs.prod ≤ 2 ^ (57 + 1)`, to obtain `digitWidth rs ≤ 58 ∨ (all-ones forcing on J)`.
   - Apply **`mixed_regime_card57_impossible`** (`[s7]`) to derive `False`.

## Audit Notes

- **Missing import caught:** `Minecraft.Computability.CircuitIR` (which defines `gf2InnerProduct`) is NOT in the immutable imports of `proof_scaffold.lean`. We define `gf2DotAux` and `gf2InnerProduct` directly in `-- [START_DEFINITIONS]` (identical definition to `CircuitIR.lean`).
- **Decidability verified:** `Cslib.Circuits.Wire` has `instDecidableEqWire`, and making `wireUsesObs` and `wireUsesGuess` `abbrev`s makes all `Finset.univ.filter` definitions (`G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`) fully computable with zero `Classical` or manual `Decidable` instances.
- **Boundary checks:** Verified `rs = []`, `1 ∈ rs`, `0 ∈ rs` (ruled out by `0 < rs.prod` from `R.witness 0`), `c.size ∈ {0, 1, 2, 3}`, `a, m < 4` vs `a, m ≥ 4`, and sample `seed64` values `r = 0, 1, 32, 33` matching `scratch/blueprint.md` bit-for-bit via Lean kernel `decide`.
- **Self-containment & parallelism:** All 7 subgoals are completely independent (no sibling-to-sibling dependencies) and genuinely separate mathematical results; every one of the 7 subgoals is directly consumed by `-- [START_PROOF]`.
