# Blueprint: `decorationSeed_empirical_props`

## Test seeds

`seed64 r` is `r` for `r < 32` and `allOnes ⊕ (r - 32)` for `r ≥ 32`. On these
64 seeds, bits `≥ 5` record whether the seed is in the upper half.

## `DecObsProps`

The structure records ten facts about an observation map `obs`:

- bits `< 4` of `obs w` equal the corresponding bits of `w`
- bit 4 of `obs w` is the negation of bit 4 of `w`
- no nonzero combination of at most 6 of the 66 columns
  `obs_0, …, obs_63, 1, v_hi` vanishes on the 64 test seeds
- every observation bit is set on some seed in `{0, …, 15}`
- every observation bit is clear on some seed in the high-ones family
- every observation bit is clear on some seed in `{16, …, 31}`
- no observation bit equals bit 4 on all of `{0, …, 31}`
- for every pair of bits, some test seed has `o_l ⊕ v_hi` set and `o_i` clear
- the same with `o_l ⊕ w_4`
- every pair of observation bits is simultaneously set on some seed in `{0, …, 31}`

## Certificate

`obsTable[r] = decorationObs 1 0 (seed64 r)` is checked in four 16-seed batches.
Low-bit identities follow from the 2-adic form of `decorationSeed` at chunk
`(1, 0)`: the low five bits of the observation equal the low five bits of the
seed, except that bit 4 is flipped.

Linear independence uses the dual rows. For each column index `j`, `dualRows[j]`
selects a combination of the 64 observation rows that isolates a pivot, with
correction masks `u62Cert` and `u65Cert`. A vanishing combination of weight at
most 6 forces the low 62 mask bits, bit 63, and the constant coefficient to
vanish. The three remaining nonzero cases each produce a weight-7 witness on
the low 62 bits, contradicting the weight bound.

The remaining table facts are Boolean all-ones checks over the relevant seed
blocks, lifted from the table to `decorationObs 1 0` by `obsTable_eq`.
