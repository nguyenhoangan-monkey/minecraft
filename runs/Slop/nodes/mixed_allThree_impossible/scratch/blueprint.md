# Blueprint: `mixed_allThree_impossible`

`|S_mix| = 3` and size at most 3 force size 3, three mixed gates, and no
guess-only gate. Every mixed output is at least 4, because `S_obs` is exactly
the low four bits. Gates 0 and 1 are mixed outputs of distinct high bits `a`
and `b`.

Every guess-input index that appears as an output equals some high seed bit
other than `a` and `b`. Gate 0 therefore needs an extra guess wire `α₀` outside
`J = guessInIndices c`, equal to `w_a ⊕ o_{i0}` (`gate0_extra_wire`). Gate 1
needs an extra guess wire `α₁ ∉ J`, equal to `w_b ⊕ o_{i1}` or `w_b ⊕ w_a`
(`gate1_extra_wire`). Injectivity and the absence of guess-only gates give
`|J| = |S_guess|`.

Apply `digitBits_allOnes_forcing` with `M = |S_guess|` and this `J`.

- If `digitWidth rs ≤ |S_guess| + 1`, the two extra wires lie outside a set of
  size `|S_guess|` in a space of size at most `|S_guess| + 1`, so they coincide.
  One wire cannot realize both extra-wire identities
  (`obs_extra_wire_pair_impossible`).
- Otherwise, all-ones forcing says that any guess setting every bit of `J`
  clears every bit outside `J`. Take a high-ones seed that clears `o_{i0}`.
  Every covered guess digit is then set, so the extra wire `α₀` is clear. But
  `α₀ = w_a ⊕ o_{i0}` is set on that seed, a contradiction.
