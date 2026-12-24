"""Check the full-adder gate identities and the ripple-carry invariant for small widths."""
import itertools

def atLeastTwo(a, b, c):
    return (a and b) or (a and c) or (b and c)

# Boolean identities used by synth_fullAdder
for a, b, c in itertools.product([False, True], repeat=3):
    g1 = b ^ c
    s = a ^ g1
    u = b and c
    v = a and g1
    maj = u ^ v
    assert s == (a ^ (b ^ c))
    assert maj == atLeastTwo(a, b, c), (a, b, c)
print("full adder identities: 8/8 ok")

def carry(i, x, y, c):
    # Lean: decide (x % 2^i + y % 2^i + c.toNat >= 2^i)
    return (x % 2**i + y % 2**i + int(c)) >= 2**i

def bit(v, i):
    return (v >> i) & 1 == 1

total = 0
for w in range(0, 6):
    for x in range(2**w):
        for y in range(2**w):
            for c in (False, True):
                target = (x + y + (int(c) % (2**w) if w > 0 else 0)) % (2**w) if w > 0 else 0
                # setWidth w (ofBool c): ofBool c is a 1-bit vector; setWidth w truncates/zero-extends
                cw = (int(c) % (2**w)) if w > 0 else 0
                target = (x + y + cw) % (2**w) if w > 0 else 0
                # ripple carry simulation, counting gates
                cur = c
                gates = 0
                for k in range(w):
                    # invariant: cur == carry k x y c
                    assert cur == carry(k, x, y, c), (w, x, y, c, k)
                    a, b = bit(x, k), bit(y, k)
                    g1 = b ^ cur; s = a ^ g1; u = b and cur; v = a and g1; nxt = u ^ v
                    gates += 5
                    # getLsbD_add_add_bool
                    assert s == bit(target, k), (w, x, y, c, k)
                    # carry_succ
                    assert nxt == carry(k + 1, x, y, c)
                    assert nxt == atLeastTwo(a, b, cur)
                    cur = nxt
                assert gates == 5 * w
                total += 1
print(f"ripple-carry invariant: {total} cases (w = 0..5, both carry-ins) ok")
