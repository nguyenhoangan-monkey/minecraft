# Observation bits 9–63 for a general chunk: is there a parametric argument?

**Short answer: no.** I found no argument that covers bits 9–63 for every chunk using only what
we can prove about the multipliers. Step 6's method extends to about bit 12. The partial-collision
lemma already in `DontHave3Gates.lean` could reach about bit 43 with heavy offline search. Bits
from about 44 to 63 have no known route. The reasons and measurements follow.

## What an observation bit is

`decorationSeed w X Z = (16·X·a + 16·Z·b) ^^^ w`, where `(a, b) = seedMultipliers w` are odd.
So for `i ≥ 4`:

> obs bit `i` = bit `i − 4` of `X·a(w) + Z·b(w)`, XOR seed bit `i`.

Bit `j = i − 4` depends on `X, Z, a, b` only modulo `2^(j+1)`
(`decorationObs_getLsbD_add4_mod`). The multipliers `a(w), b(w)` come out of `mix64` and two
`xoroshiro128++` `nextLongJ` calls. The only facts proved about them are injectivity and concrete
values at particular seeds. Nothing relates `a(w)` to `a(w')` for different seeds.

Step 7 needs statements such as `HighBitObsProps.highBits_zero_obs_true`: for every observation
bit `i : Fin 64` and every small set `S` of high seed bits, some seed with `S` pinned makes obs
bit `i` take a given value. For the general theorem this has to hold for every chunk in
`WorldBorder` with `NotEvenChunkCoords`, which is about 2^43 pairs `(X, Z)`.

## Route 1: Step 6's method (pin every high bit, enumerate residues) stops around bit 12

Step 6 uses the 32 seeds whose bits 5..63 are all `hiVal`. Such seeds satisfy every pin set
`S` at once. It then checks with `tripleCoverCheck` that, for every non-even `(x, z) mod 2^(m+1)`,
bit `m` of `x·a + z·b` takes both values across three of those seeds.

**Kernel cost grows as `4^(m+1) · k`.** `greedy.c` finds the smallest cover family from the
`hiVal = 0` slice for each bit:

| obs bit | seeds needed | residue checks |
|---|---|---|
| 8 (done today) | 3 | 3.1 × 10³ |
| 9 | 8 | 3.3 × 10⁴ |
| 10 | 9 | 1.5 × 10⁵ |
| 11 | 12 | 7.9 × 10⁵ |
| 12 | 13 | 3.4 × 10⁶ |
| 13 | 15 | 1.6 × 10⁷ |
| 14 | 18 | 7.6 × 10⁷ |

Today's bit-8 checks take under 130 ms each, so bit 12 is about 1,000 times that, roughly two
minutes per lemma. That is about the practical limit. The current lemma
`decorationObs_bit_add4_of_triple_cover` is fixed at three seeds and would need generalizing to a
list of seeds.

**The method also fails outright from about bit 20, even for chunks inside the world border.**
With 32 seeds, a random chunk makes all 32 bits agree with probability about 2⁻³¹ per bit. There
are about 2⁴³ chunks and 55 bits, so failures are certain. `slice.c` samples chunks inside
`WorldBorder` and finds them in seconds. These are real counterexamples, rechecked straight from
the `decorationSeed` formula:

- Chunk `(228403, −381131)`: obs bit 57 is `0` for all 32 seeds with bits 5..63 = 1.
- Chunk `(93831, 1771547)`: obs bit 38 is `1` for all 32 seeds with bits 5..63 = 0.

These don't contradict the ObsProps themselves, which pin only `|S| ≤ 2..9` bits and leave 2⁵⁵
or more seeds. They do show that any proof for high bits has to choose its seeds depending on
`S`. Pinning every high bit at once leaves too few seeds.

## Route 2: multiplier partial collisions remove the chunk, but cost about 2^(i−4)

`decorationObs_xor_setWidth_of_mult_mod_eq` is the one lemma in the file that is independent of
the chunk. If `a(w₁) ≡ a(w₂)` and `b(w₁) ≡ b(w₂) (mod 2^m)`, then for **every** chunk the low
`m + 4` bits of `obs(w₁) ^^^ obs(w₂)` equal the low `m + 4` bits of `w₁ ^^^ w₂`. A pair that
agrees on `S` and differs at bit `i < m + 4` therefore proves that obs bit `i` takes both values
with `S` pinned, for all chunks at once. The kernel only has to evaluate two `seedMultipliers`
values, about 50 ms each.

The catch is finding such pairs. The condition fixes 2(m − 1) bits, because the multipliers are
odd, so a pair needs a birthday search of about 2^(m − 1/2) seeds. `collisions.c` confirms this
for m = 12, 16, 20 and 24: with 2^(m+1) seeds it found 8–12 collisions where about 8 were
predicted.

| target obs bit `i` | needs `m` | seeds to search | one laptop core (about 2²⁵ seeds/s) |
|---|---|---|---|
| 20 | 17 | 2^16.5 | instant |
| 36 | 33 | 2^32.5 | about 3 min |
| 43 | 40 | 2^39.5 | about 6.5 h |
| 63 | 60 | 2^59.5 | about 750 years |

A distinguished-point search, a memory-light way to run the birthday search, keeps memory small.
So bits up to the low 40s are reachable with enough cores, and bit 63 is not.

There are two further costs:

- A pair only gives relative information. Fields like `hiBits_zero_obs_and` (obs bit `i` and
  obs bit `j` both `true`) or `highBits_zero_obs_true_false` need all four patterns. That calls
  for 4-way multicollisions, which are much more expensive than pairs.
- Each pair must agree on `S` and differ at `i`. Covering every `S` with `|S| ≤ 9` needs many
  pairs with spread-out supports `w₁ ^^^ w₂`.

## Why no cheaper relation exists

A chunk-uniform witness for bit `j` needs one of two things:

1. **Control over `(X, Z) mod 2^(j+1)`.** That is enumeration (route 1, cost `4^(j+1)`). The
   world border doesn't help below bit 21, because chunks below 2^21 hit every residue.
2. **A relation between the multipliers of different seeds that holds for every `(X, Z)`.** Such
   a relation must be linear modulo `2^(j+1)`, for example `a' ≡ a`, `a' ≡ −a` or `a' ≡ λ·a`.
   Each of these fixes about 2j bits of a pseudo-random pair, so finding one costs at least the
   birthday bound (route 2).

Inverting the PRNG doesn't help. `mix64` is bijective, so the first state word `lo` can be any
value. But the second word is `mix64(unmix64(lo) + kGolden)`, and `a, b` depend on both words
through `rotl`/add/xorshift. That gives no handle on `a mod 2^(j+1)`.

## What this means for Step 7

- **Bits 9–12:** feasible now. Generalize `decorationObs_bit_add4_of_triple_cover` from three
  seeds to a list, then use the cover families from `greedy.c` (8–13 seeds each).
- **Bits 13 to about 43:** possible in principle through partial collisions. This needs an
  offline collision search and multicollisions for the conjunction fields, so it is a large
  computation-backed project.
- **Bits about 44–63:** no route found. Closing the general theorem
  (`decoration_seed_3_2pow58_impossible`) would need one of the following:
  - a real equidistribution theorem about `mix64`-seeded `xoroshiro128++`, which isn't known;
  - a decoder argument that never needs per-bit facts about high observation bits;
  - or a weaker statement, for example restricted to observation bits the decoder could
    plausibly use, or proved per chunk in batches.

## Can the circuit classification avoid facts about high observation bits?

No. In `classify_circuit_odd` and `classify_circuit_even`, each gate input is either a seed
bit, a constant, or an observation bit `p : Fin 64`, and `p` is arbitrary. A decoder is free
to wire observation bit 63 into a gate. To show that gate gives the wrong seed bit, the proof
must exhibit a seed where it does, and that is a fact about observation bit 63. So any proof of
the general statement needs some fact about every observation bit. What could change is which
facts: the current `OddParityObsProps` and `EvenParityObsProps` ask for pinned forms (up to 9
high seed bits fixed at once, or two observation bits true together). Weakening those to
single-bit forms would mean reworking the case analysis, and it would still leave bits 36–63
with no proof for a general chunk.

Since this note was written, the file has gained two things:
- `decorationObs_highSlice_covers_le12`: the pinned high-slice facts for observation bits up to
  12, for every chunk with an odd coordinate. This is the 32-seed residue checker from Route 1.
- `decorationObs_bits_5_35_both` and `decorationObs_seedBit_ne_obs_5_35_of_ne`: unpinned
  single-bit facts for bits 5–35, from pairs whose multipliers agree modulo `2^32` (Route 2).
  A collision pair is two random seeds, so it can't be made to satisfy a set of pinned high
  bits. The pinned forms above 12 still need multicollisions inside a subcube.

## Files

The C programs are in `scratch/high_obs_bits/`. Each checks its PRNG model against
`seedMultipliers 0 = (0x2a2ca487ccbc22d7, 0x404e64b81dfbe5a9)`.

- `slice.c`: samples chunks inside the world border to find where the all-high-bits slice fails.
- `greedy.c`: finds the smallest residue-cover family for each bit.
- `collisions.c`: checks residue covers up to bit 16 and the birthday scaling of multiplier
  collisions.
