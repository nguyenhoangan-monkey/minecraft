# Task: Whitebox V₀-Differential 2-of-4 Unranker for `decorationSeed · 1 0`

## Conceptual Reset & Scope
- Leave `decoration_seed_odd_chunk_proof` (the 4096-gate `sorry`) untouched. Measured NAF circuit costs already established that `xSetSeed` alone is 14,503 gates (`mix64` = 7,145; `decorationSeed w 1 0` = 15,970), so do NOT chase 4096 gates or `prefix27` on full Xoroshiro128++ `decorationSeed`.
- Instead, prove a new whitebox theorem for chunk `(1, 0)` with an **explicit concrete gate budget** (around ~30k–33k gates, NO `∃ budget`, pinned to the exact compiled `affineLUTCost` once Stage 3 builds):
  - `high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 BUDGET`
  - `decoration_seed_1_0_v0 : NoV0Triple → DecorationSeedTheorem 1 0 (BUDGET + 2) ((2 : ℝ) ^ (58 : ℕ))`
  (Match the exact hypothesis name exported by `TwoOfFour.lean`, e.g. `NoV0Triple`.)
- Do NOT split `Reduction10` unless strictly required to break an import cycle.
- Every new/modified file must be pure Lean 4, zero `sorry`, zero warnings, verified with `lake build`.

## Parallel Agent & Execution Rules
- **Model pinning:** Use Opus 5.5 (`xhigh` effort) for the orchestrator and ALL spawned subagents/teammates. Never use Opus 5.6.
- **Maximize parallelism:** I have abundant credits. Spawn 4–8+ concurrent subagents/teammates across independent modules and independent proof goals right away.
- **Strict non-overlapping file ownership:** No two agents may edit the same `.lean` file simultaneously. Assign one module per worker:
  - **Agent A:** `Mix64Stages.lean` (stage defs + reusable `AgreeMask` / unsigned mask-decomposition helper lemmas)
  - **Agent B:** `V0SharingL.lean` (first `mix64` sharing across `δ ∈ {1, 2, 3}` for `L(δ)`)
  - **Agent C:** `V0SharingH.lean` (second `mix64` sharing across `δ ∈ {1, 2, 3}` for `H(δ)`)
  - **Agent D:** `WordCircuitCore.lean` (`Realizes`, wire plumbing, 5-gate full/ripple adders, equality checks, 2-of-4 mux + equivalence to `TwoOfFour.pick`)
  - **Agent E:** `WordCircuitMul.lean` (NAF 64-bit constant multiply + unsigned `2×6`, `6×33`, `6×36`, `6×6` constant multiplies + exact `affineLUTCost` bounds)
  - **Agent F:** `WordCircuitNext64.lean` (`next64`, `nextLongJ`, and reduced `(1, 0)` comparison circuits + `Realizes` proofs)
  - **Orchestrator (final integration):** `V0Unranker.lean` (wires Stages 1–3 together, measures exact `BUDGET`, closes `high59Unranker_1_0_v0` and `decoration_seed_1_0_v0`, updates imports).
- **Lake locking discipline:** Worker agents must NEVER run `lake build` concurrently. Workers verify their own file with `lake env lean <path/to/File.lean>` (after upstream dependencies exist). Only the orchestrator runs `lake build`.
- **No unnecessary pauses:** Proceed autonomously through Stage 2 and Stage 3 until the full `lake build` passes with zero `sorry`s.

## Stage 1 Status (Already Complete — Read First, Do Not Redo)
- `TwoOfFour.lean` is already implemented and builds cleanly with zero `sorry`s.
- Before spawning workers, read `TwoOfFour.lean` (and `Minecraft/Decoration/High59Lift.lean`, `Minecraft/Decoration/Reduction10.lean`, and the `LUTCircuit`/`affineLUTCost` definitions) so all workers target the exact existing definitions (`worldOf`, `pick`, `NoV0Triple`, `worldOf_getLsbD_low`, `worldOf_xor_kSilver_low5`, `rs = [2 ^ 57, 2]`).
- Keep `TwoOfFour.lean` as the source of truth; only add small bridge lemmas if Stage 3 needs them (e.g., showing the 2-branch `if/else` mux on `m₁, m₂, m₃` equals `pick` for `t ∈ {0, 1}`).

## Stage 2: Pure `BitVec 64` Algebraic Sharing (Zero `LUTCircuit` Plumbing)
Prove the exact algebraic sharing identities across the three evaluated coset points `δ ∈ {1, 2, 3}` (with `x₀[28..29] = 0` and `x(δ) = x₀ ^^^ (δ <<< 28) ^^^ (δ <<< 58)`):

1. **First `mix64` (`L(δ)` for `δ ∈ {1, 2, 3}`) — `V0SharingL.lean`:**
   - `a(δ)` agrees with `a(1)` outside bits `58..59`.
   - `b(δ)` agrees with `b(1)` outside bits `58..63`, computed from one shared `kMix1` multiply on `a(1) &&& mask_a` plus an unsigned `2×6` constant multiply by `kMix1` shifted left by 58.
   - `c(δ)` agrees with `c(1)` outside the disjoint 6-bit windows `31..36` and `58..63`.
   - Using unsigned mask decomposition:
     `c(δ) = (c(1) &&& mask_L) + ((c(δ).extractLsb' 31 6).setWidth 64 <<< 31) + ((c(δ).extractLsb' 58 6).setWidth 64 <<< 58)`
     prove `d(1), d(2), d(3)` share ONE full `kMix2` multiply on `c(1) &&& mask_L` plus unsigned `6×33` and `6×6` constant multiplies by `kMix2`, then `L(δ) = d(δ) ^^^ (d(δ) >>> 31)`.

2. **Second `mix64` (`H(δ)` for `δ ∈ {1, 2, 3}`) — `V0SharingH.lean`:**
   - Because `kGolden = 0x9e3779b97f4a7c15` has `kGolden[28..29] = 3` and `x₀[28..29] = 0`, prove `(δ + 3) * 2^28 ≥ 2^30` forces the carry into bit 30 of `x(δ) + kGolden` to be **identically `1`** for all `δ ∈ {1, 2, 3}` (zero `k₃₀` case split).
   - Deduce `X(1), X(2), X(3)` agree everywhere outside bits `28..29` and `58..63`.
   - Deduce `A(1), A(2), A(3)` agree everywhere outside the disjoint 6-bit windows `28..33` and `58..63`.
   - Using unsigned mask decomposition:
     `A(δ) = (A(1) &&& mask_H) + ((A(δ).extractLsb' 28 6).setWidth 64 <<< 28) + ((A(δ).extractLsb' 58 6).setWidth 64 <<< 58)`
     prove `B(1), B(2), B(3)` share ONE full `kMix1` multiply on `A(1) &&& mask_H` plus unsigned `6×36` and `6×6` constant multiplies by `kMix1`.
   - Note: `C(δ) = B(δ) ^^^ (B(δ) >>> 27)` diffuses across bits `1..63`, so do NOT try to share `D(δ) = C(δ) * kMix2` — compute the 3 `D(δ)` values with 3 standard NAF `kMix2` multiplies.

## Stage 3: Scoped `WordCircuit` Compilation & Final Theorems
Note: Agents D, E, and F can start building `WordCircuitCore.lean`, `WordCircuitMul.lean`, and `WordCircuitNext64.lean` in parallel with Stage 2 right after reading the repo's `LUTCircuit` / `affineLUTCost` definitions.

1. Keep `WordCircuit` strictly scoped to what Stages 1 and 2 require:
   - `Realizes` predicate + composition / CSE / constant-wire utilities.
   - 5-gate full-adder ripple adders, XOR/rotl/shift/extract wiring, 59-bit/64-bit equality checks.
   - NAF 64-bit constant multiply for `kMix1` and `kMix2`, plus unsigned `2×6`, `6×33`, `6×36`, `6×6` constant multiplies (exact `affineLUTCost` bounds).
   - `next64` / `nextLongJ` / reduced `(1, 0)` match predicate `m_δ` (checking the 59 high bits via `high59_eq_obs_xor_multAHi59` since bits `0..4` match automatically by `worldOf_getLsbD_low`).
   - 2-of-4 mux on `(m₁, m₂, m₃, t)` proved equal to `TwoOfFour.pick` on the high 59 bits.
2. Assemble the shared `V₀` circuit for `δ ∈ {1, 2, 3}` in `V0Unranker.lean`, prove it realizes the `TwoOfFour` unranker, and compute its exact concrete `affineLUTCost` bound `BUDGET` (expected ~30k–33k).
3. Prove and export:
   - `high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 BUDGET`
   - `decoration_seed_1_0_v0 : NoV0Triple → DecorationSeedTheorem 1 0 (BUDGET + 2) ((2 : ℝ) ^ (58 : ℕ))`
   (using `decoration_seed_of_high59_unranker_proof`).

## Definition of Done
- Zero `sorry` and zero `axiom` additions in all new/edited files.
- Full `lake build` succeeds with zero warnings.
- Report the exact final compiled `BUDGET` (with a per-stage gate breakdown: shared `L`, shared `H`, `3× nextLongJ`, mux/wiring) and list all added files/theorems.
