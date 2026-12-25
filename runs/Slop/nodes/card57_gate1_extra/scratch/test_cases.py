# Check the Boolean facts used in the blueprint.
# Probe word w0 = twoPow 64 b : bit b = 1, every other bit = 0.
from itertools import product

# (A) AND with an operand equal to w_a: at w0, w_b = 1, w_a = 0 -> RHS = 0 != 1.
for X in (False, True):
    wb, wa = True, False
    assert wb != (wa and X) and wb != (X and wa)
# (B) XOR none,none: RHS = wa ^ wa = 0 != 1.
assert True != (False ^ False)
# (C) XOR none, guess j in J with U_j = w_m, m != b (m may equal a): at w0 RHS = 0 ^ 0.
assert True != (False ^ False)
# XOR rearrangements: b = x ^ y  <=>  y = b ^ x  <=>  x = b ^ y  (all rows)
for b, x, y in product((False, True), repeat=3):
    if b == (x ^ y):
        assert y == (b ^ x) and x == (b ^ y) and y == (x ^ b)
# Obs+guess-in-J: O = b ^ m pattern; obs+none XOR: O = a ^ b.
for wb, x, u in product((False, True), repeat=3):
    if wb == (x ^ u):
        assert x == (wb ^ u)
print("all assertions passed")
