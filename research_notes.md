# Research notes: reversing `decorationSeed`

These are informal observations made while working on this repository, written down so the
reasoning behind each change of target is not lost. Nothing here is a proved result unless it
names a Lean declaration that builds without `sorry`. Gate counts are measurements, not
theorems.

## Goal

Recover the world seed from `decorationSeed` with a guess list shorter than the 2^59 candidates
for the high 59 bits, using a small decoder circuit, and prove it with an argument that depends
on how `decorationSeed` actually works.

## How cost is measured

`DecorationSeedTheorem chunkX chunkZ maxGates B` (in `Minecraft/Decoration/Definition.lean`)
asks for a list of at most `B` guesses and a decoder circuit of at most `maxGates` affine-LUT
gates. The decoder reads the observation and one guess and outputs a world seed. For every
world, at least one guess must produce it. The decoder never has to check its answer, so it only
runs `decorationSeed` forward if that helps it decide what to output.

`High59Unranker chunkX chunkZ budget` is the same idea for the high 59 bits alone, with the list
capped at 2^58. `decoration_seed_of_high59_unranker_proof` turns one into the other for 2 extra
gates when bit 4 of the chunk mask is set, as it is for chunk `(1, 0)`.

So the two numbers trade off: a shorter list costs decoder gates. The results so far, all
stated in `Minecraft/Decoration/Statements.lean`:

| Theorem | List size | Gates | Condition | Status |
| --- | --- | --- | --- | --- |
| `decoration_seed_2adic_proof` | 2^59 | 2 | none | proved |
| `decoration_seed_minus_1_proof` | 2^(59 − ε) = 2^59 − 1 | 317 | none | proved |
| `decoration_seed_even_even_proof` | 2^58 | 4,096 | both chunk coordinates even | proved |
| `decoration_seed_odd_chunk_proof` | 2^58 | 4,096 | none | `sorry` |
| `decoration_seed_1_0_v0` | 2^58 | 42,002 | chunk `(1, 0)` and `NoV0Triple` | proved (`Minecraft/Decoration/V0Unranker.lean`) |

## What counts as whitebox

A proof is whitebox only if it uses something specific to `decorationSeed`. These attempts
produced two tests for that:

- **Generality test.** If the same argument works for a whole family of PRNGs, it cannot be
  using what makes `decorationSeed` special, so it is blackbox (Attempt 1). A small gate count
  does not change this.
- **Budget test.** If the budget leaves room to evaluate `decorationSeed` as an opaque function
  on every candidate the decoder has to compare, a blackbox proof fits, and meeting the budget
  says nothing about the internals (Attempt 3). For the current target, three separate forward
  passes cost about 47,910 gates, so a budget of 42,000 passes this test.

## Attempt 1: 2^59 − 1

- Theorem: `decoration_seed_minus_1_proof`. In plain terms: one guess fewer than brute force.
  The statement writes the list size 2^59 − 1 as 2^(59 − ε), with ε = 59 − log₂(2^59 − 1),
  about 2.5 × 10^-18.
- Decoder: `decorationAlmostInversion` in `Minecraft/Decoration/Naive.lean`. It is one layer of
  64 lookup tables with 7 inputs each, and costs at most 317 gates
  (`decorationAlmostInversion_concreteUFast`). The 317 is the worst case over the chunk
  coordinates modulo 4.
- How it works: for each observation, one high guess is provably impossible
  (`high_ne_missing`). The table `hTab` names, for each value of the low 5 bits, two neighbouring
  world seeds whose multipliers agree modulo 4. Their outputs then differ in bit 5, so bit 5 of
  the observation rules one of them out, and the list leaves that value out.
- Why it turned out to be blackbox: I expected the argument to depend on the structure of
  `decorationSeed`, but it applies to a whole family of PRNGs. It only uses the shape
  `decorationSeed = (16 · chunkX · a + 16 · chunkZ · b) ^^^ world` with odd multipliers `a` and
  `b`, plus a 32-entry table checked by `decide`.
- Lesson: a cheap circuit is not the same as a whitebox proof. What matters is whether the
  argument uses the internals.

## Attempt 2: unconditional 2^58 at 4,096 gates

- Target: `decoration_seed_odd_chunk_proof`, a list of 2^58 and a decoder of at most 4,096
  gates for every chunk. It is still `sorry`, and is deliberately left that way.
- The special case where both chunk coordinates are even is proved
  (`decoration_seed_even_even_proof`).
- Measured costs (NAF constant multiplies, affine-LUT gate count):

  | Component | Gates |
  | --- | --- |
  | `mix64` | 7,145 |
  | `xSetSeed` | 14,503 |
  | `decorationSeed w 1 0` (full forward pass) | 15,970 |

- Why I moved on: `xSetSeed` alone is more than three times the 4,096 budget, so no decoder that
  evaluates the full Xoroshiro128++ seeding can meet it. Reaching 4,096 would need a completely
  different idea, not a cheaper implementation of the forward pass.

## Attempt 3: conditional 2^58

- Target: the same 2^58 list size, but only for worlds satisfying a hypothesis.
- Observation: this version turned out to be trivial.
- Why it was trivial: it is essentially a blackbox decomposition. The decoder can treat
  `decorationSeed` as an opaque function, evaluating it on candidates and comparing the
  results, so the proof never needs to understand how the function works inside.
- Why I moved on: a blackbox result says nothing about the structure of `decorationSeed`. The
  next target had to be one that cannot be met without understanding it.

## Attempt 4 (current): whitebox V₀ 2-of-4 unranker for chunk `(1, 0)`

- Target: `high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 B` with an explicit budget
  `B`, followed by `decoration_seed_1_0_v0 : NoV0Triple → DecorationSeedTheorem 1 0 (B + 2)
  (2 ^ 58)` through `decoration_seed_of_high59_unranker_proof`.
- The candidate list is grouped into cosets of size 4 (the four values `δ ∈ {0, 1, 2, 3}`). A
  guess picks a coset and one of two choices `t`, so the list has 2^57 · 2 = 2^58 entries.
  `NoV0Triple` says no coset has three consistent members, so two choices are enough to cover
  every consistent one.
- Stage 1 is done: `Minecraft/Decoration/TwoOfFour.lean` builds with zero `sorry` and defines
  `worldOf`, `pick` and `NoV0Triple`.

### Structure that makes sharing possible

With `x₀[28..29] = 0` and `x(δ) = x₀ ^^^ (δ <<< 28) ^^^ (δ <<< 58)`:

- First `mix64`: the intermediate values for `δ = 1, 2, 3` differ only in fixed windows (bits
  58–59, then 58–63, then the 6-bit windows 31–36 and 58–63). So all three can share one full
  `kMix2` multiply plus small `6 × 33` and `6 × 6` multiplies.
- Second `mix64`: `kGolden = 0x9e3779b97f4a7c15` has bits 28–29 equal to 3. Since
  `(δ + 3) · 2^28 ≥ 2^30` for every `δ ≥ 1`, the carry into bit 30 of `x(δ) + kGolden` is always
  1, with no case split. The values then differ only in the windows 28–33 and 58–63, so the
  three evaluations share one full `kMix1` multiply plus `6 × 36` and `6 × 6` multiplies.
- The last multiply cannot be shared: `C(δ) = B(δ) ^^^ (B(δ) >>> 27)` spreads the difference
  across bits 1–63, so the three `D(δ) = C(δ) * kMix2` are computed separately.

### Which parts are whitebox

The theorem combines a combinatorial step with a circuit, and only the circuit uses the
internals of `decorationSeed`.

- **Whitebox (the circuit size).** Evaluating `decorationSeed` at the three coset points
  `δ = 1, 2, 3` costs at most 41,332 gates (stated bounds; about 35,457 in gate-level
  simulation). This uses:
  - The choice of V₀ itself. It flips world bits 28, 29, 58 and 59, and `mix64` starts with
    `a = y ^^^ (y >>> 30)`, which moves the flips at 58–59 onto 28–29, where they cancel. So
    after the first xorshift only the top 6 bits depend on `δ`. V₀ was picked to fit
    `mix64`'s shift.
  - Bits 28–29 of `kGolden` being exactly 3, which makes the carry into bit 30 always 1 for
    `δ ∈ {1, 2, 3}`.
  - The specific constants `kMix1` and `kMix2` (in NAF form) and Xoroshiro's `next64` output
    formula in the match test.
  - The proof unfolds the real definitions in `Reference.lean` (`decorationSeed`, `xSetSeed`,
    `mix64`, `nextLongJ`), not an abstraction of them.
- **Not whitebox (the list size).** Halving the list from 2^59 to 2^58 is combinatorics: if no
  coset has three consistent members, two guesses per coset cover every consistent one. That
  argument works for any function satisfying `NoV0Triple`, so by the generality test it is
  blackbox.
- **`NoV0Triple` is assumed, not proved.** It is a statement about collisions of
  `decorationSeed`. Heuristically it is almost certainly true (for a random-looking function,
  three of a coset's four worlds colliding is extremely unlikely across all cosets), but if it
  were false the theorem would be vacuous.
- **The budget does not prove that whitebox is necessary.** Whitebox is a property of a proof,
  not of a statement. With this run's gadgets, three independent evaluations cost about 46,643
  gates, only about 11% over 42,000. A cheaper blackbox implementation of the forward pass (for
  example better constant multipliers) might fit under 42,000. No lower bound is proved.

### Gate tally by stage

From the root blueprint of the 42,000 run. "Stated" is the bound each lemma proves; the slack
between the columns is where a tighter statement could come from without a new circuit idea.

| Stage | Design or simulated gates | Stated bound |
| --- | --- | --- |
| Constants | 2 | 2 |
| `X0` (XOR with constant) | 34 simulated | 64 |
| Shared first `mix64` (`synth_lo3`) | 10,902 simulated, 11,141 design | 12,600 |
| Shared second `mix64` (`synth_hi3`) | 18,980 simulated, about 18,957 design | 21,900 |
| Targets `T`, `Tδ` | 67 simulated | 236 |
| Match tests (3 × `synth_matchBit`) | 3 × 1,816 simulated, 3 × 1,817 design | 3 × 2,150 |
| 2-of-4 output (`synth_pickOut`) | 52 proved | 80 |
| **Total** | **about 35,457** | **41,332** |

### Budget history

| Budget | What happened |
| --- | --- |
| ~30k–33k | First estimate, written in `task_v0.md`. |
| 36,000 | First LEMMA run. Abandoned and deleted. |
| 42,000 | Current LEMMA run (`problems/high59Unranker_1_0_v0_42000.lean`), raised for margin over a revised realistic estimate of ~35k. |

### Where 42,000 sits

- To choose its output, the decoder has to tell which members of a coset are consistent with
  the observation. That means evaluating `decorationSeed` at the three points `δ = 1, 2, 3` and
  comparing.
- Three separate forward passes cost about 3 · 15,970 = 47,910 gates. 42,000 is below that, so
  the theorem cannot be proved by evaluating the coset points independently, and the V₀ sharing
  is required. This is the line between a blackbox proof (Attempt 3) and a whitebox one: 42,000
  is generous compared with the ~35k estimate, but it is still below the blackbox cost. To fit,
  a proof has to understand abstractly how `decorationSeed` works, meaning which bits each coset
  difference can reach and where the carries go.
- Compared with the table above, it reaches the same list size as the 4,096-gate target with
  about ten times the gates, for one chunk and under `NoV0Triple`.

### Thresholds to beat

Measured in forward passes: F ≈ 16k gates is one evaluation of `decorationSeed w 1 0`
(15,970 measured).

| Threshold | Gates | What beating it means | Status |
| --- | --- | --- | --- |
| 3F | ≈ 48–51k | Cheaper than a blackbox decoder under the same hypothesis. Under `NoV0Triple` a blackbox decoder has to evaluate 3 coset points. | Beaten: about 35.5k design, 41,332 stated |
| 2F | ≈ 32k | Three coset points for the price of two separate evaluations | Open, needs about 3.5k more savings |
| 1F | ≈ 16k | Matches the cheapest blackbox way to reach a 2^58 list | Open, needs new sharing ideas |
| 4,096 | 4,096 | The original target. Below even `xSetSeed` (14.5k), so it cannot run the forward pass at all | Open, needs a different idea |

Why 1F is the meaningful bar: a blackbox decoder reaches 2^58 with one forward pass by letting
each guess name a pair of worlds, evaluating the first, and outputting it if it matches and
the second otherwise. That needs the hypothesis that no pair collides, which is almost
certainly false: the 2^64 worlds form 2^63 pairs, each colliding with probability about
2^-59, so about 16 collisions are expected. `NoV0Triple` has 2^62 cosets with about
4 · 2^-118 chance of a triple each, about 2^-54 expected. So the V₀ construction trades gates
for a hypothesis that is actually plausible, and a V₀ circuit at or below about 16k would be
cheaper than the pair method while resting on a hypothesis that is almost certainly true
instead of almost certainly false.

Caveats:

- The collision estimates treat outputs as random. V₀ was built to make outputs inside a coset
  correlated through `mix64`, so a structural reason for extra collisions inside a coset cannot
  be ruled out without checking.
- 3F and 1F use the measured forward-pass cost and this run's gadgets. A cheaper forward-pass
  circuit would lower every threshold.
- Going from about 35.5k to 2F means sharing work that is currently done three times. The main
  candidates are the three final `kMix2` multiplies (about 3 · 3,449 gates), which the `hi3`
  plan says cannot be shared directly, and the three match tests (about 3 · 1,817).

## Open questions

- The current claim is the whitebox one: a proof that fits the budget must use the internal
  structure of `decorationSeed`. The 4,096-gate target for every chunk
  (`decoration_seed_odd_chunk_proof`) remains open and needs a new idea.
- Is there more sharing to find, for example in the three `kMix2` multiplies at the end or in
  the `nextLongJ` comparisons, that would bring the budget down?
- What does recovering a seed actually cost in practice? The theorem does not charge for
  testing each candidate, so it says nothing directly about that.
