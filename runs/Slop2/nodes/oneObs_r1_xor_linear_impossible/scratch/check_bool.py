"""Exhaustive truth-table checks for the Boolean identities used in the blueprint."""
from itertools import product

B = (False, True)
x = lambda a, b: a != b

fails = 0
# (K1) seed relation: v = X ^ ((e1 & v) ^ (e2 & v))  ->  (X ^ False) ^ ((not (e1 ^ e2)) & v) == False
for X, v, e1, e2 in product(B, repeat=4):
    if v == x(X, x(e1 and v, e2 and v)):
        if x(x(X, False), (not x(e1, e2)) and v) != False:
            fails += 1; print("K1 fail", X, v, e1, e2)
# (K2) combine: (A1 ^ y1) ^ (A2 ^ y2) == (A1 ^ A2) ^ (y1 ^ y2)
for A1, A2, y1, y2 in product(B, repeat=4):
    if x(x(A1, y1), x(A2, y2)) != x(x(A1, A2), x(y1, y2)):
        fails += 1; print("K2 fail")
# (K3) normal forms: each branch value equals G ^ (e & wm)
for oi, op, oq, wm, wa in product(B, repeat=5):
    # o_i : M = 2^i, e = false
    assert oi == x(oi, False and wa)
    # o_p ^ o_q : M = 2^p ^ 2^q, e = false
    assert x(op, oq) == x(x(op, oq), False and wa)
    # w_m : M = 0, e = true
    assert wm == x(False, True and wm)
    # w_a ^ o_i0 : M = 2^i0, e = true, m = a
    assert x(wa, oi) == x(oi, True and wa)
    # w_a ^ (o_p ^ o_q) : M = 2^p ^ 2^q, e = true, m = a
    assert x(wa, x(op, oq)) == x(x(op, oq), True and wa)
# (K4) at w = 2^b: true = gf2(0) ^ ((e1 & false) ^ (e2 & false)) is false
for e1, e2 in product(B, repeat=2):
    assert x(False, x(e1 and False, e2 and False)) == False

# (K5) weight bound: bits of M1 xor M2 set only where M1 or M2 set (random 64-bit test)
import random
for _ in range(10000):
    M1 = random.getrandbits(64); M2 = random.getrandbits(64)
    assert bin(M1 ^ M2).count("1") <= bin(M1).count("1") + bin(M2).count("1")
# weight of 2^p xor 2^q
for p in range(64):
    for q in range(64):
        assert bin((1 << p) ^ (1 << q)).count("1") <= 2

# (K6) seed64 high bits: bit k>=5 of seed64 r == (r >= 32)
def seed64(r):
    return r if r < 32 else ((1 << 64) - 1) ^ (r - 32)
for r in range(64):
    for k in range(5, 64):
        assert ((seed64(r) >> k) & 1 == 1) == (r >= 32)

print("all checks passed, K1 failures:", fails)
