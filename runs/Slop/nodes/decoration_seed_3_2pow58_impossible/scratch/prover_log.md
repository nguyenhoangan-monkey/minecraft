# Prover Log: decoration_seed_3_2pow58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib & Cslib API discovery via batched Lean verifier probes
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decoration_seed_3_2pow58_impossible in phase formal
- [SEARCH] Probed scaffold imports: confirmed `Cslib.Circuits.{Program.wireSupport, Program.trace_congr, Program.wireSupport_input, Program.trace_input, Circuit.exists_simulationWithCost, Synthesis.*, instDecidableEqWire}`, `decorationSeed_xor_mask_setWidth`, `circuitDecoder_bitVec_iff`, `digitBits_cons_castAdd`, `digitBits_cons_natAdd`, `Gf2Fast` unfolding/construction all in scope.
- [AUDIT] Caught missing import: `Minecraft.Computability.CircuitIR` is NOT imported by the scaffold, so `gf2InnerProduct` is not in scope -> Fix: define `gf2DotAux` and `gf2InnerProduct` in `-- [START_DEFINITIONS]` identically to `CircuitIR.lean`.
- [AUDIT] Verified `seed64` at `r = 0, 1, 32, 33` matches blueprint Section 4.1 outputs bit-for-bit via kernel `decide`.
- [AUDIT] Checked all 7 subgoals on boundary cases (`rs = []`, `1 ∈ rs`, `0 ∈ rs`, `c.size ∈ {0,1,2,3}`, `a, m < 4` vs `a, m ≥ 4`), hypothesis completeness, strict typing, and mutual independence (all 7 are parallelizable, zero sibling chains, every subgoal genuinely cited in `-- [START_PROOF]`).
- [AUDIT] Added `2 ^ (S_guess c).card ≤ rs.prod` directly to `obsOnly_gate_bounds` (already proved in blueprint Step 5.2) to avoid duplicating `trace_congr` surjectivity in glue, and omitted unused internal subsets `S_obsIn/S_obsGate/S_guessIn/S_guessGate` from `-- [START_DEFINITIONS]`.
- [DECOMPOSE] Realizing blueprint's 7 independent `[LEMMA]` subgoals (`concreteUFast_to_gf2Fast`, `digitBits_pow_two_bijective`, `digitBits_allOnes_forcing`, `decorationSeed_empirical_props`, `obsOnly_gate_bounds`, `mixed_regime_card58_impossible`, `mixed_regime_card57_impossible`) with complete inline `[s8]` glue in `-- [START_PROOF]`.
- [ERROR] First compile of `proof_scaffold.lean`: 3 minor tactic issues (`subst hi` renamed `idx` to `i`, redundant `omega`, dependent `rw [hk] at hspec`) -> Fix: used `i.val`, removed redundant `omega`, used `hk.symm.trans hspec`, simplified unused simp args.
- [VERIFY] `lean_verifier_tool_bin` returned `is_valid: true` with axioms `[propext, sorryAx, Classical.choice, Quot.sound]` (`sorry` only in the 7 subgoal declarations; zero `sorry` and zero warnings in `-- [START_PROOF]`).
- [COMMIT] `state_manager_bin --action=submit` succeeded: recorded and verified formal decomposition sketch for `decoration_seed_3_2pow58_impossible`.
