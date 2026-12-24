"""Gate-level check of the synth_matchBit circuit.

Every wire is a Python bool; only XOR/AND gates are counted. Free operations (rotations,
shifts, extracts, appends, constant inputs) only re-index existing wires.
"""
import random

M64 = (1 << 64) - 1
GATES = 0


def xor(a, b):
    global GATES
    GATES += 1
    return a ^ b


def band(a, b):
    global GATES
    GATES += 1
    return a & b


def bits(v, w):
    return [bool((v >> i) & 1) for i in range(w)]


def val(bs):
    return sum(int(b) << i for i, b in enumerate(bs))


def rotl(v, r):
    return ((v << r) | (v >> (64 - r))) & M64


def rotl_bits(bs, r):
    # bit i of rotl v r is v[i - r] for i >= r and v[i + 64 - r] for i < r
    return [bs[i - r] if i >= r else bs[i + 64 - r] for i in range(64)]


def shl_bits(bs, k):
    return [False if i < k else bs[i - k] for i in range(len(bs))]


def adc(A, B, cin):
    # 5 gates per bit: t = a^b, s = t^c, u = a&b, v = t&c, c' = u^v
    c = cin
    out = []
    for a, b in zip(A, B):
        t = xor(a, b)
        out.append(xor(t, c))
        u = band(a, b)
        v = band(t, c)
        c = xor(u, v)
    return out


def xorword(A, B):
    return [xor(a, b) for a, b in zip(A, B)]


def notword(A):
    # XOR with the constant-true wire (synth_xorConstWord with allOnes): w gates
    return [xor(a, True) for a in A]


def sub(A, B):
    # A - B = A + ~B + 1 : w + 5w gates
    return adc(A, notword(B), True)


def eqword(A, B):
    # e_i = (a_i ^ b_i) ^ true, then AND chain: 2w + (w - 1) gates
    es = [xor(xor(a, b), True) for a, b in zip(A, B)]
    acc = es[0]
    for e in es[1:]:
        acc = band(acc, e)
    return acc


def xoro_out(lo, hi):
    return (rotl((lo + hi) & M64, 17) + lo) & M64


def multHi59(lo, hi):
    r1 = xoro_out(lo, hi)
    h = hi ^ lo
    r2 = xoro_out(rotl(lo, 49) ^ h ^ ((h << 21) & M64), rotl(h, 28))
    top = (((r1 >> 32) & ((1 << 28) - 1)) - ((r2 >> 63) & 1)) % (1 << 28)
    low = (r2 >> 33) & ((1 << 31) - 1)
    return (top << 31) | low


def circuit(lo, hi, T):
    global GATES
    GATES = 0
    costs = {}
    LO, HI, TT = bits(lo, 64), bits(hi, 64), bits(T, 59)
    F = False

    def step(name, f):
        before = GATES
        r = f()
        costs[name] = GATES - before
        return r

    s1 = step("s1 = LO + HI", lambda: adc(LO, HI, F))
    r1 = step("r1 = rotl s1 17 + LO", lambda: adc(rotl_bits(s1, 17), LO, F))
    h = step("h = HI ^ LO", lambda: xorword(HI, LO))
    e = step("e = rotl LO 49 ^ h", lambda: xorword(rotl_bits(LO, 49), h))
    lo2 = step("lo' = e ^ (h << 21)", lambda: xorword(e, shl_bits(h, 21)))
    s2 = step("s2 = lo' + rotl h 28", lambda: adc(lo2, rotl_bits(h, 28), F))
    r2 = step("r2 = rotl s2 17 + lo'", lambda: adc(rotl_bits(s2, 17), lo2, F))
    sub_b = [r2[63]] + [False] * 27
    hiAdj = step("hiAdj = r1[32..59] - r2[63]", lambda: sub(r1[32:60], sub_b))
    out = r2[33:64] + hiAdj  # little-endian: low 31 bits then hiAdj
    eq = step("eq(out, T)", lambda: eqword(out, TT))
    return eq, val(out), costs


random.seed(1)
bad = 0
for k in range(3000):
    lo, hi = random.getrandbits(64), random.getrandbits(64)
    ref = multHi59(lo, hi)
    T = ref if k % 2 == 0 else random.getrandbits(59)
    if k % 6 == 1:
        T = ref ^ (1 << random.randrange(59))  # one-bit miss
    eq, outv, costs = circuit(lo, hi, T)
    assert outv == ref, (lo, hi)
    if eq != (ref == T):
        bad += 1
print("mismatches:", bad)
for kname, v in costs.items():
    print(f"  {kname:32s} {v}")
print("total gates:", sum(costs.values()), "budget 2150")

# rotl bit formula check
for r in (17, 28, 49):
    for _ in range(200):
        v = random.getrandbits(64)
        assert val(rotl_bits(bits(v, 64), r)) == rotl(v, r)
print("rotl index formula OK for r = 17, 28, 49")

# subtraction identity at small widths, including w = 0 handled separately
for w in range(1, 12):
    for _ in range(200):
        a, b = random.getrandbits(w), random.getrandbits(w)
        assert (a + ((~b) & ((1 << w) - 1)) + 1) % (1 << w) == (a - b) % (1 << w)
print("A - B = A + ~B + 1 OK, widths 1..11")
