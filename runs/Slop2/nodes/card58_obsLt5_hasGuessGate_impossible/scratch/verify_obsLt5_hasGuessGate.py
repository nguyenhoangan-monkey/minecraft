#!/usr/bin/env python3
"""Verify bit-level witness constructions and case exhaustion for card58_obsLt5_hasGuessGate_impossible."""

ALL_ONES_64 = (1 << 64) - 1

def get_lsb(w: int, k: int) -> bool:
    return bool((w >> k) & 1)

# 1. Verify bit properties of 2^a for a in 5..63
for a in range(5, 64):
    w = 1 << a
    assert get_lsb(w, a) is True
    for k in range(64):
        if k != a:
            assert get_lsb(w, k) is False

# 2. Verify bit properties of ofNat 64 r for r in 0..31
for r in range(32):
    w = r
    for k in range(5, 64):
        assert get_lsb(w, k) is False

# 3. Verify bit properties of allOnes ^^^ ofNat 64 r for r in 0..31
for r in range(32):
    w = ALL_ONES_64 ^ r
    for k in range(5, 64):
        assert get_lsb(w, k) is True

# 4. Verify gate-class cardinality forcing:
# |G_const| + |G_obs| + |G_guess| + |G_mix| = size <= 3, |G_mix| >= 2, |G_guess| >= 1
solutions = []
for size in range(4):
    for gc in range(size + 1):
        for go in range(size + 1):
            for gg in range(1, size + 1):
                for gm in range(2, size + 1):
                    if gc + go + gg + gm == size:
                        solutions.append((size, gc, go, gg, gm))
assert solutions == [(3, 0, 0, 1, 2)], f"Unexpected solutions: {solutions}"

# 5. Verify all 3 possible orderings of the 3 gates (G_guess = {gamma}, G_mix = {r0, r1} with r0 < r1):
orderings = [
    (0, 1, 2), # gamma=0, r0=1, r1=2
    (1, 0, 2), # r0=0, gamma=1, r1=2
    (2, 0, 1), # r0=0, r1=1, gamma=2
]
for gamma, r0, r1 in orderings:
    assert r0 < r1
    # Gates < r0 can only be gamma (if gamma < r0), never r0 or r1 (both in G_mix)
    earlier_r0 = [g for g in range(r0)]
    assert all(g == gamma for g in earlier_r0)
    # Gates < r1 can only be r0 or gamma
    earlier_r1 = [g for g in range(r1)]
    assert all(g in (r0, gamma) for g in earlier_r1)

print("All bit-level, cardinality, and gate-ordering checks passed!")
