from itertools import product
# s3 Bool identities
for x, y, z, t in product([0, 1], repeat=4):
    if x ^ y == z ^ t:           # w_a ^ O0 = w_b ^ O1
        assert (y ^ t) == (x ^ z)  # O0 ^ O1 = w_a ^ w_b
for x, y, z in product([0, 1], repeat=3):
    if x ^ y == z ^ x:           # w_a ^ O0 = w_b ^ w_a
        assert y == z            # O0 = w_b
# s5: high bits of allOnes ^ r for r<16
M = (1 << 64) - 1
for r in range(16):
    w = M ^ r
    assert all((w >> p) & 1 for p in range(4, 64))
    # and low bits are complement of r
    assert all(((w >> p) & 1) == 1 - ((r >> p) & 1) for p in range(4))
# s6: w_a = 1 and U(alpha0)=0 forces O_i0 = 1
for o in [0, 1]:
    if (1 ^ o) == 0:
        assert o == 1
print("all checks passed")
