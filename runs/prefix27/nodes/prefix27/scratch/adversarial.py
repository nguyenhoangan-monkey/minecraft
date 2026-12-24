# Adversarial probes for the prefix27 blueprint.
import random
MASK = (1 << 64) - 1
S, G = 0x6A09E667F3BCC909, 0x9E3779B97F4A7C15
M27 = (1 << 27) - 1
Gl, Gh = G & M27, (G >> 30) & M27
def bit(v, i): return (v >> i) & 1
def carry(i, x, y, c): return int((x % (1 << i)) + (y % (1 << i)) + c >= (1 << i))
def prefixMap(xl, xh, c): return (xl ^ xh, ((xl + Gl) & M27) ^ ((xh + Gh + c) & M27))
P4 = [(0, 0), (0, 1), (1, 0), (1, 1)]
def carryOut(x, g, k): return (x & g) | (x & k) | (g & k)
def trans(i, k, xb):
    gl, gh = bit(G, i), bit(G, i + 30)
    return ((xb[0] ^ xb[1], (xb[0] ^ gl ^ k[0]) ^ (xb[1] ^ gh ^ k[1])),
            (carryOut(xb[0], gl, k[0]), carryOut(xb[1], gh, k[1])))
def step(i, K, aA): return frozenset(trans(i, k, xb)[1] for k in K for xb in P4 if trans(i, k, xb)[0] == aA)
def runFrom(K0, a, A, n):
    K = frozenset(K0)
    for i in range(n): K = step(i, K, (bit(a, i), bit(A, i)))
    return K
random.seed(5)
# 1. A pair accepted by the paper automaton but not occurring (the overcount mechanism).
found = None
for _ in range(200000):
    xl, xh = random.getrandbits(27), random.getrandbits(27)
    if carry(27, xl, Gl, 0) != 1: continue
    a, A = prefixMap(xl, xh, 0)          # k30 = 0 contradicts k27 = 1
    Rf, Rt = runFrom({(0, 0)}, a, A, 27), runFrom({(0, 1)}, a, A, 27)
    if not Rt and all(t[0] == 1 for t in Rf):
        found = (a, A, sorted(Rf)); break
print("paper-accepted but non-occurring pair (a, A, R_false):", None if found is None else (hex(found[0]), hex(found[1]), found[2]))
if found:
    a, A, _ = found
    # brute-force confirm on the 27-bit model: no valid (xl, xh, c) maps to (a, A)
    # For fixed a and c, xh = a ^ xl, so we scan all 2^27 xl for c in {0,1}... too slow in pure python; scan 2^20 sample only
    print("  (exhaustive confirmation is the content of s5/s11; skipped here)")
# 2. ExampleLowBitsPinned bound is attained: kernel vector with projection (1, 1).
LO_MASK, HI_MASK = 0x07FD000003FE0001, 0xFEBFE03FFC7FD01F
def rotl(x, r): return ((x << r) | (x >> (64 - r))) & MASK
def J(z): return z ^ (z >> 31)
def obs(d, D):
    lo, hi = J(d), J(D); h = hi ^ lo
    return ((rotl(lo, 49) ^ h ^ ((h << 21) & MASK)) & LO_MASK, rotl(h, 28) & HI_MASK)
units = [(1 << k, 0) for k in range(64)] + [(0, 1 << k) for k in range(64)]
rows = []
for bitpos in range(128):
    r = 0
    for j, (d, D) in enumerate(units):
        o = obs(d, D)
        v = o[0] if bitpos < 64 else o[1]
        if v >> (bitpos % 64) & 1: r |= 1 << j
    if r: rows.append(r)
piv = {}
for r in rows:
    for p_, pr in piv.items():
        if r >> p_ & 1: r ^= pr
    if r:
        p_ = r.bit_length() - 1
        for q in list(piv):
            if piv[q] >> p_ & 1: piv[q] ^= r
        piv[p_] = r
free = [j for j in range(128) if j not in piv]
kv = None
for fr in free:
    vec = 1 << fr
    for p_, pr in piv.items():
        if pr >> fr & 1: vec |= 1 << p_
    if (vec & 0x3FF, (vec >> 64) & 0x3FF) == (1, 1): kv = vec; break
kd, kD = kv & MASK, kv >> 64
d, D = random.getrandbits(64), random.getrandbits(64)
print("kernel vector with low projection (1,1) found:", kv is not None,
      "; obs equal:", obs(d, D) == obs(d ^ kd, D ^ kD),
      "; low 10-bit pairs:", (hex(d & 0x3FF), hex(D & 0x3FF)), (hex((d ^ kd) & 0x3FF), hex((D ^ kD) & 0x3FF)))
# 3. Edge cases of LowBitPropagation: r = 0 and r = 37 and the xorShift lemma for r > 37.
def xs(k, z): return z ^ (z >> k)
bad = 0
for _ in range(20000):
    r = random.choice([38, 40, 50, 64, 90])
    b = random.getrandbits(64)
    b2 = b ^ (random.getrandbits(64) & ~M27 & MASK)
    if (xs(27, b) & ((1 << r) - 1)) == (xs(27, b2) & ((1 << r) - 1)) and b != b2: bad += 1
    # also the trivially-agreeing case
print("xorShift27 propagation for r > 37 (full injectivity) counterexamples:", bad)
# 4. U1 at n = 0 and the bit-27 compatibility fact.
print("G bits 27..29 =", bin((G >> 27) & 7), "; G mod 2^30 == G mod 2^27 + 7*2^27:", G % (1 << 30) == G % (1 << 27) + 7 * (1 << 27))
# 5. carry30 = c || carry27 for the constructed x in E1 (superset direction), all four (c, carry27) combos.
for c in (0, 1):
    for want27 in (0, 1):
        for _ in range(1000):
            xl = random.getrandbits(27)
            if carry(27, xl, Gl, 0) == want27: break
        x = xl + (c << 27) + (random.getrandbits(27) << 30)
        print("  c=%d carry27=%d -> carry30=%d (valid=%s)" % (c, want27, carry(30, x, G, 0), c == 1 or want27 == 0))
