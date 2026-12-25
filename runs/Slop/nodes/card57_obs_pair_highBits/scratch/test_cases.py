"""Sanity checks for the blueprint of card57_obs_pair_highBits.

Everything here is a finite check of the bit facts and Boolean identities the
proof uses; the lemma itself is a pure consequence of DecObsProps fields.
"""
M = (1 << 64) - 1


def bit(x, k):
    return (x >> k) & 1


def seed64(r):
    return r if r < 32 else M ^ (r - 32)


# BF5: bits >= 5 of seed64 r all equal [r >= 32].
assert all(bit(seed64(r), k) == (1 if r >= 32 else 0)
           for r in range(64) for k in range(5, 64))
# Bit 4 of seed64 r is NOT constant (so a = 4 is genuinely a separate case).
print("bit4 of seed64:", [bit(seed64(r), 4) for r in range(64)])

# BF4: twoPow a has bit k iff a == k.
assert all(bit(1 << a, k) == (1 if a == k else 0) for a in range(64) for k in range(64))


def dot(u, v):
    return bin(u & v).count("1") & 1


# IP1 / IP2 on random vectors.
import random
random.seed(0)
for _ in range(2000):
    u, w, v = (random.getrandbits(64) for _ in range(3))
    assert dot(u ^ w, v) == dot(u, v) ^ dot(w, v)
    i = random.randrange(64)
    assert dot(1 << i, v) == bit(v, i)

# Case a = 4 Boolean identity: given h : x0 ^ x1 = (!o4) ^ d,
# the lin_indep relation (x0 ^ x1 ^ o4) ^ 1 ^ (1 & d) is 0.
for x0 in (0, 1):
    for x1 in (0, 1):
        for o4 in (0, 1):
            for d in (0, 1):
                if x0 ^ x1 == (1 - o4) ^ d:
                    assert ((x0 ^ x1 ^ o4) ^ 1 ^ (1 & d)) == 0
# Case a, b >= 5: given x0 ^ x1 = d ^ d, relation (x0^x1) ^ 0 ^ (0 & d) = 0.
for x0 in (0, 1):
    for x1 in (0, 1):
        for d in (0, 1):
            if x0 ^ x1 == d ^ d:
                assert ((x0 ^ x1) ^ 0 ^ (0 & d)) == 0

# Weight of mask = e_i0 ^ e_i1 ^ e_4 is <= 3 for all i0, i1 (it may be 1 when 4 in {i0,i1}).
assert all(bin((1 << i0) ^ (1 << i1) ^ (1 << 4)).count("1") <= 3
           for i0 in range(64) for i1 in range(64))
# mask e_i0 ^ e_i1 is nonzero iff i0 != i1.
assert all(((1 << i0) ^ (1 << i1)) != 0 for i0 in range(64) for i1 in range(64) if i0 != i1)

# Necessity of 4 <= a, b: with low_lt4 (o_j = w_j for j < 4) the identity holds for a,b < 4.
# (o_a ^ o_b = w_a ^ w_b trivially.)  So the bound in the statement is needed.
print("all checks passed")
