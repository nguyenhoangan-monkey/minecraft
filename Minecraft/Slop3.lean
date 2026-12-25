import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

/-!
# Context & Guidance for Proving the Uniform 3-Gate Lower Bound

A complete proof for the fixed coordinate pair `(chunkX, chunkZ) = (1, 0)`
(`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`) establishes a clean architecture you can
reuse as a template:
- LUT-to-GF(2) simulation (`ConcreteUFast → Gf2Circuit` of size `≤ 3`),
- Syntactic wire-support partitioning (`Program.wireSupport` into const / obs / guess / mixed),
- Mixed-radix `digitBits` bijectivity (`rs.prod = 2 ^ M`) and all-ones capacity forcing
  (`rs.prod ≤ 2 ^ (M + 1)`),
- An abstract observation interface (`DecObsProps obs`) that decouples the cryptographic
  properties of `decorationSeed` from the circuit lower bound.

When moving from `(1, 0)` to general `(chunkX, chunkZ)` with `NotEvenChunkCoords`,
keep three structural differences in mind:
1. **Keep the `DecObsProps` separation.** Cleanly separate the circuit + mixed-radix
   lower bound from the arithmetic/cryptographic properties of `decorationSeed · chunkX chunkZ`.
2. **Both-odd `(chunkX, chunkZ)` gives 5 free obs bits (`o_0..o_4 = w_0..w_4`).**
   Unlike `(1, 0)` (where `o_4 = !w_4` costs 2 gates), when both coordinates are odd
   `16 * (chunkX + chunkZ)` has bit 4 = `0`, leaving all 3 gates free for obs-only and
   mixed combinations — so the circuit case analysis and mixed-radix forcing bounds must
   be strengthened beyond `(1, 0)` (including general 3-gate obs-only formulas and the
   `|S_guess| = 56` regime).
3. **Do NOT try to copy-paste the finite 64-seed `decide` trick to universal `(chunkX, chunkZ)`.**
   Evaluating `decorationSeed` on 64 concrete seeds via `decide` only certifies a *fixed*
   `(chunkX, chunkZ)`. Proving the observation properties uniformly over `WorldBorder`
   (or unrestricted `u64 × u64`) requires a fundamentally different uniform argument over
   `(16 * chunkX * a(w) + 16 * chunkZ * b(w)) ^^^ w`. If you hit a genuine mathematical
   barrier on uniform certification, report it clearly rather than spinning on naive
   `decide` / `bv_decide` attempts.
-/

/-- Stepping Stone 2 (isolates uniform quantification over `chunkX, chunkZ`):
Strips away all circuit and mixed-radix machinery and asks for the simplest
uniform bit-nondegeneracy property of `decorationSeed` across all non-even
world-border chunk coordinates: no single output bit `i` can identically equal
any world-seed bit `k ≥ 5`. (This is the exact arithmetic core of the 0-gate
theorem `¬ DecorationSeedTheorem chunkX chunkZ 0 (2 ^ 58)`.) -/
theorem decoration_seed_no_single_bit_match
    (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (hodd : NotEvenChunkCoords chunkX chunkZ)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, (decorationSeed w chunkX chunkZ).getLsbD i.val ≠ w.getLsbD k.val := by
  sorry
