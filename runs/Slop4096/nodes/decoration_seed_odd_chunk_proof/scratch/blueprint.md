# Blueprint: decoration_seed_odd_chunk_proof
Revision: 2

## 1. Statement
Prove `DecorationSeedTheorem chunkX chunkZ 4096 (2^58)` for every `chunkX, chunkZ : u64`.

## 2. Status
The parent reductions are already in `proof_scaffold.lean`:
- mask bits `0..3` are zero and bit 4 is the parity XOR of the two coordinates;
- a 59-bit high unranker lifts to the 64-bit theorem, with a 2-gate flip of bit 4 on mixed parity;
- even-even is closed by a 2-gate circuit.

The remaining crux is the two children below. Do not reopen `s1`–`s3`.

## 3. Remaining children
```lean
lemma mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094

lemma odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

On mixed parity, bit 5 of the observation mixes with `a[1]` or `b[1]`. On odd-odd it mixes with `a[1] ⊕ b[1]`. A proof must exhibit `rs` and a 59-output circuit of the stated budget that recovers `world[5..63]` for every world seed.

`(1, 0)` is the diagnostic case for the odd-even half of mixed parity: `chunkZ = 0` drops `b`.

## 4. Combination
Split on the two low bits of `(chunkX, chunkZ)`:
- `(even, even)`: even-even unranker, budget 4096, no bit-4 flip;
- mixed parity: `mixed_parity_high59_unranker`, budget 4094, bit-4 flip;
- `(odd, odd)`: `odd_odd_high59_unranker`, budget 4096, no bit-4 flip.

Then apply the lifting lemma already proved in the scaffold.
