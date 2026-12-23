# Blueprint: decoration_seed_whitebox_proof
Revision: 3

## 1. Statement
For all `chunkX chunkZ : u64`, `DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ))`. Unfolded: there is an `N ≤ 2^58` with `0 < N`, a `GuessInversion (decorationObs chunkX chunkZ) (Fin N)`, and a circuit of cost `≤ 65536` evaluating its `reconstruct`. In words, `decorationSeed · chunkX chunkZ` can be inverted with at most `2^58` guesses, each checked by a circuit of at most 65,536 gates. This is the formal signature unchanged.

Calibration: this is a real theorem. The constructive half (bit recovery, circuits, a pigeonhole argument) is routine but long. The odd-coordinate case needs a fiber bound for SplitMix64 composed with Xoroshiro128++, which is research-level and has no comparable known result. Expect three children: two constructive, and one crux.

## 2. Strategy
Split on coordinate parity. 2-adic linearization (`SeedSpace`) reads the low bits of `w` directly off `decorationSeed w`: 6 bits when both coordinates are even, 5 otherwise. With 6 bits, 58 guessed bits suffice. With 5, the remaining 59 bits are covered by 4-element cosets of a 2-dimensional subspace. Two forward evaluations per guess pick out the seed, as long as no coset holds three seeds with the same output. A pigeonhole over the `2^114` choices of subspace reduces the existence of such a subspace to a third-moment bound on fiber sizes. That bound, `[s5]`, is the crux.

## 3. Proof

Objects, with explicit formulas (for `-- [START_DEFINITIONS]`):
- `bvUniv n = (Finset.univ : Finset (Fin (2^n))).image BitVec.ofFin`, the finset of all `n`-bit words. It comes with `mem_bvUniv` and `card_bvUniv n = 2^n`. `Fintype (BitVec n)` is not available from `Minecraft.Decoration.Definition`.
- `rrefD1 u1 = (ofNat 64 (1 + 4·u1)) <<< 5` and `rrefD2 u2 = (ofNat 64 (2 + 4·u2)) <<< 5`. Bits 0–4 are 0, bits 5–6 are `10` and `01`, and bits 7–63 are `u1` and `u2`.
- `rrefCoset a u1 u2 = {a, a ^^^ D1, a ^^^ D2, a ^^^ (D1 ^^^ D2)}`.
- `mask = 16·chunkX + 16·chunkZ`.

1. [s1] [ELEM] If `chunkX.getLsbD 0 = chunkZ.getLsbD 0 = false`, then `DecorationSeedTheorem chunkX chunkZ 65536 (2^58)`.

   Both coordinates are divisible by 2, so `decorationSeed_xor_mask_toNat_mod` at `k = 1` gives `(decorationSeed w ^^^ mask) % 64 = w % 64`. Write `chunkX = 2x` and `chunkZ = 2z`; then `mask % 64 = 32·((x + z) % 2)`. So for `j < 6`, `mask.getLsbD j = (j = 5 ∧ chunkX[1] ^^ chunkZ[1])`. Let `cand6 o g = ((o ^^^ mask) &&& 63) ||| (ofNat 64 g <<< 6)`. Then `cand6 (decorationSeed w) (w / 64) = w`, and bit `j` of `cand6 o g` is `o[j]` (flipped at `j = 5` when `chunkX[1] ^^ chunkZ[1]`) for `j < 6`, and `g.testBit (j − 6)` otherwise. With `rs = [2^58]`, this is wiring plus at most one constant XOR at bit 5, which is at most 2 gates.

2. [s2] [LEMMA] decorationSeed_forward_circuit : for all `chunkX chunkZ`, some `c : LUTCircuit 64 64` of cost `≤ 31000` satisfies `bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = decorationSeed w chunkX chunkZ` for every `w`.

   Proof sketch: ripple-carry adders (`5w − 6` gates) and radix-8 constant multipliers, built in `Cslib.Circuits.Synthesis gf2Interp` and lifted to `LUTCircuit`, give about 29,800 gates. Shifts and rotations are free wiring. This is strictly easier than the parent: a single deterministic function with no inversion.

3. [s3] [LEMMA] johnSeedTheorem_of_low5_forward_coset : for any `f : u64 → u64` and `flip4 : Bool`, the following three hypotheses give `JohnSeedTheorem u64 u64 f DecorationCostClass 65536 (2^58)`:
   - `hf_low`: bits 0–4 of `w` equal bits 0–4 of `f w`, with bit 4 flipped by `flip4`;
   - `hc`: a forward circuit for `f` of cost `≤ 31000`;
   - `hu`: some `u1 u2` such that every coset has at most two elements with the same image.

   Proof sketch: guess 1 selector bit and 57 coset bits. Evaluate `f` on two candidates and return the first match, or else a fixed third. Bits 5–6 give the four coset elements distinct tags, so with at most two matches one selector value always reaches `w`. The cost is two forward circuits plus a few hundred gates of preparation and selection, about 62,700 in total. This is strictly easier than the parent: `f` is abstract, and the hypotheses state everything about it that is used.

4. [s4] [ELEM] For any `f`, if `∑ o ∈ bvUniv 64, ((bvUniv 64).filter (f · = o)).card.choose 3 < 2^114`, then some `(u1, u2)` has `((rrefCoset a u1 u2).filter (f · = o)).card ≤ 2` for all `a, o`.

   Let `U = bvUniv 57 ×ˢ bvUniv 57`, so `|U| = 2^114`. Let `T` be the set of 3-element subsets of fibers. By `Finset.card_biUnion_le` and `Finset.card_powersetCard`, `|T| ≤ ∑ o, (fiber o).card.choose 3 < 2^114`. Call `p` bad if some coset of `p` has 3 elements with a common image, and choose such a triple `t(p) ∈ T`. Let `tag x = (x[5], x[6])`. On `0, D1, D2, D1 ^^^ D2` the tag takes the four distinct values `00, 10, 01, 11`, and the XOR of two coset elements lies in that span.
   - A 3-subset of `{e0, e1, e2, e3}` contains `{e0, e1}` or `{e2, e3}`, so it has a pair whose XOR has tag `10`. That XOR must equal `D1`.
   - Likewise, it contains `{e0, e2}` or `{e1, e3}`, so it has a pair whose XOR has tag `01`, which must equal `D2`.
   - `rrefD1` and `rrefD2` are injective (bits 7–63 are `u1`, `u2`). So `t(p)` determines `p`, and `p ↦ t(p)` is injective on the bad pairs.

   Hence `|bad| ≤ |T| < |U|`, and `Finset.exists_mem_notMem_of_card_lt_card` gives a good pair.

5. [s5] [LEMMA] [CRUX] decorationSeed_triple_collision_bound : for `chunkX chunkZ` with `chunkX.getLsbD 0 ∨ chunkZ.getLsbD 0`, `∑ o ∈ bvUniv 64, ((bvUniv 64).filter (decorationSeed · chunkX chunkZ = o)).card.choose 3 < 2^114`.

   This is where the difficulty lives. The argument is not known. Under a random-map model the sum is about `2^64 / 6 ≈ 2^61.42`, 52.6 bits below the bound. A proof needs concrete arithmetic of `mix64` and the PRNG rounds that bounds fibers far below the trivial `2^179.42`. The statement is a finite inequality about one explicit function, with no circuits, decoders or real numbers. It is strictly smaller than the parent, but it is not easy.

6. [s6] [ELEM] Combine. If both coordinates are even, use `[s1]`. Otherwise:
   - `decorationSeed_xor_mask_toNat_mod` at `k = 0` gives `hf_low` for `f = (decorationSeed · chunkX chunkZ)`, with `flip4 = chunkX[0] ^^ chunkZ[0]`, since bits 0–3 of `mask` are 0 and bit 4 is that XOR;
   - `[s2]` gives `hc`;
   - `[s5]` and `[s4]` give `hu`;
   - `[s3]` closes the goal.

## 4. Supporting Evidence & Positive Test Cases
- **`[s1]`:** `mask` bits 0–5 for even coordinates are `(0, 0, 0, 0, 0, chunkX[1] ^^ chunkZ[1])`. The 64-bit `cand6` round-trip is the exact analogue of `decorationCandidate_world` in `Naive.lean`.
- **`[s3]`:** `scratch/toy_verification.py` checks the 2-evaluation coset decoder at reduced widths `n = 4, 5, 6, 7` (10 trials each), and a 64-bit decoder model recovers 30/30 random seeds.
- **`[s2]` and `[s3]` budgets:** `scratch/verify_simple_circuit.py` and `scratch/verify_no_option_circuit.py` model one forward circuit at 20,988–28,306 gates on sampled coordinates, below an analytic bound of 29,381. The full 2-evaluation decoder model has an analytic bound of 59,387 ≤ 65,536.
- **`[s5]`:** a scaled-down 16-bit stand-in (`nodes/decorationSeed_triple_collision_bound/scratch/explore.py`) has triple counts 10,623–11,138 against 10,922.7 for a random map. This is random-model evidence only.

## 5. Adversarial Refutation & Falsification Attempts
- **One even coordinate is not enough for `[s1]`:** with `chunkZ` odd, bit 5 of `16·chunkZ·b` depends on `b mod 4`, which comes from the PRNG. So the 2-adic argument recovers only 5 bits. Hence `[s1]` requires both coordinates even, and `[s5]` takes the complementary hypothesis.
- **Degenerate subspaces:** `u1 = u2 = 0` still gives `D1 = 32`, `D2 = 64` and four distinct tags. No `(u1, u2)` makes the coset collapse.
- **Necessity of `hu` in `[s3]`:** with three coset elements sharing an image, the decoder reaches only two of them. So the bound in `[s4]` must exclude 3-element collisions, not just 4-element ones.
- **`[s4]` case analysis:** every 3-subset of a 4-element coset is covered by the two pair conditions; checked by listing all four 3-subsets.
- No counterexample found.

## 6. Freshness & Anti-Recycling Audit
This is the first decomposition of the root. `[s2]`, `[s3]` and `[s5]` are fresh, and no step cites an unproved sibling. `[s3]` takes the forward circuit and the good subspace as hypotheses, and `[s6]` consumes `[s2]` and `[s5]` as `[LEMMA]` steps of this plan.

## 7. Open Risks
- `[s5]` has no known proof path. It asks for a global third-moment bound, while `[s3]` needs only one good `(u1, u2)`. If `[s5]` stays open, the cheapest change is to replace `[s4]` and `[s5]` with a direct existence claim for a good subspace, or with a fiber bound over a structured family of cosets. Either keeps `[s2]` and `[s3]`.
- `[s2]`'s construction must stay within 31,000 gates. Two forward circuits at that bound leave `[s3]` only about 2,100 of the 65,536 gates for preparation and selection, so a larger forward circuit forces both interfaces to change.

## Out-of-band notes (not written by a LEAP agent)
- Rewritten by hand on 2026-12-23 into the LEAP blueprint format. The original Revision 1 is lost, and the hand-written Revision 2 was a research orientation, not a plan. This revision is reconstructed from `scratch/prover_notes.md` (the proof worker's notes), the root scaffold and the scripts. The notes name `[s1]`, `[s2]`, `[s3]` and `[s5]`; the ids `[s4]` (pigeonhole) and `[s6]` (combine) are inferred.
- `[s1]` and `[s4]` were proved inline in `proof_scaffold.lean`. `[s2]`, `[s3]` and `[s5]` became the three children, all approved.
- Since then, `[s5]`'s informal prover recorded `failed` (see its `findings.md`). `[s2]` was planned at 29,932 gates and `[s3]` at 63,400 ≤ 65,536.
- The scaffold was edited by hand: it imports `Minecraft.Decoration.SeedSpace` and adds `rrefTag`, `cand6`, `recoverLow5`, `cosetBase` and `cosetDecode`. None of this is in the graph. The old Revision 2 is in the session scratchpad, which may be cleared: `/private/tmp/claude-501/s/282653578574/scratchpad/blueprints_before_rewrite/`.
