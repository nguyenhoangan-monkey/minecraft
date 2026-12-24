# Numerical verification of every claim in the prefix27 blueprint.
import random
MASK = (1 << 64) - 1
S, G = 0x6A09E667F3BCC909, 0x9E3779B97F4A7C15
M1, M2 = 0xBF58476D1CE4E5B9, 0x94D049BB133111EB
M27 = (1 << 27) - 1
def bit(v, i): return (v >> i) & 1
def xs(k, z): return z ^ (z >> k)
def aLo(s): return xs(30, s ^ S)
def aHi(s): return xs(30, ((s ^ S) + G) & MASK)
def mixTail(a): return (xs(27, (a * M1) & MASK) * M2) & MASK
random.seed(2026)

# ---- s1: inverses of the odd multipliers -------------------------------------------------
I1, I2 = pow(M1, -1, 1 << 64), pow(M2, -1, 1 << 64)
assert (M1 * I1) & MASK == 1 and (M2 * I2) & MASK == 1
print("kMix1 inverse = 0x%016X, kMix2 inverse = 0x%016X" % (I1, I2))

# ---- s1/s2/s3: LowBitPropagation ---------------------------------------------------------
bad = 0
for _ in range(20000):
    r = random.randint(0, 37)
    a = random.getrandbits(64)
    # a' agrees with a on low 27 bits; randomly also on more bits
    a2 = (a & M27) | (random.getrandbits(64) & ~M27 & MASK)
    if random.random() < 0.5:
        keep = random.randint(27, 64)
        a2 = (a & ((1 << keep) - 1)) | (a2 & ~((1 << keep) - 1) & MASK)
    m = (1 << r) - 1
    if (mixTail(a) & m) == (mixTail(a2) & m):
        mm = (1 << (27 + r)) - 1
        if (a & mm) != (a2 & mm): bad += 1
print("LowBitPropagation part 1 counterexamples:", bad)
# xorShift-27 propagation directly (s2)
bad = 0
for _ in range(20000):
    r = random.randint(0, 37)
    b = random.getrandbits(64)
    b2 = (b & ((1 << random.randint(27, 64)) - 1)) | (random.getrandbits(64) & ~((1 << 27) - 1)) if False else None
    b2 = b ^ (random.getrandbits(64) & ~M27 & MASK)
    if random.random() < 0.7:
        keep = random.randint(27, 64); b2 = (b & ((1 << keep) - 1)) | (b2 & ~((1 << keep) - 1) & MASK)
    m = (1 << r) - 1
    if (xs(27, b) & m) == (xs(27, b2) & m) and (b & ((1 << (27 + r)) - 1)) != (b2 & ((1 << (27 + r)) - 1)):
        bad += 1
print("xorShift27 propagation counterexamples:", bad)
# part 2 including r > 64
bad = 0
for _ in range(20000):
    r = random.choice([0, 1, 5, 10, 37, 63, 64, 65, 100])
    c = random.getrandbits(64); c2 = c ^ (random.getrandbits(64) << random.randint(0, 64)) & MASK
    m = (1 << r) - 1
    lhs = (c & m) == (c2 & m); rhs = ((c * M2) & MASK & m) == ((c2 * M2) & MASK & m)
    if lhs != rhs: bad += 1
print("LowBitPropagation part 2 iff failures:", bad)

# ---- s4: E1 (seed image = prefixMap image over valid triples) ----------------------------
Gl, Gh = G & M27, (G >> 30) & M27
def carry(i, x, y, c):  # BitVec.carry i x y c
    return int((x % (1 << i)) + (y % (1 << i)) + c >= (1 << i))
def prefixMap(xl, xh, c):
    return (xl ^ xh, ((xl + Gl) & M27) ^ ((xh + Gh + c) & M27))
assert (G >> 27) & 7 == 7
bad = 0
for _ in range(50000):
    s = random.getrandbits(64)
    x = s ^ S
    xl, xh, c = x & M27, (x >> 30) & M27, carry(30, x, G, 0)
    valid = c == 1 or carry(27, xl, Gl, 0) == 0
    if not valid or prefixMap(xl, xh, c) != (aLo(s) & M27, aHi(s) & M27): bad += 1
print("E1 (subset) failures on random seeds:", bad)
bad = 0
for _ in range(50000):
    xl, xh, c = random.getrandbits(27), random.getrandbits(27), random.getrandbits(1)
    if not (c == 1 or carry(27, xl, Gl, 0) == 0): continue
    x = xl + (c << 27) + (xh << 30)
    s = x ^ S
    if (aLo(s) & M27, aHi(s) & M27) != prefixMap(xl, xh, c): bad += 1
    if carry(30, x, G, 0) != c: bad += 1
print("E1 (superset, constructed seed x = xl + 2^27 c + 2^30 xh) failures:", bad)

# ---- s5: U1 (carryRunFrom semantics) ----------------------------------------------------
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
bad = 0
for _ in range(3000):
    xl, xh, g = random.getrandbits(27), random.getrandbits(27), random.getrandbits(1)
    a, A = prefixMap(xl, xh, g)
    for n in (0, 1, 13, 27):
        t = (carry(n, xl, Gl, 0), carry(n, xh, Gh, g))
        if t not in runFrom({(0, g)}, a, A, n): bad += 1
print("U1 (<-) completeness failures:", bad)
# (->): extract witnesses exactly as in the proof (bit replacement at position n).
def witness(g, a, A, n, t):
    """Return (xl, xh) with prefixMap agreeing below n and carries at n equal to t, or None."""
    if n == 0:
        return (0, 0) if t == (0, g) else None
    K = runFrom({(0, g)}, a, A, n - 1)
    for k in K:
        for xb in P4:
            em, nx = trans(n - 1, k, xb)
            if em == (bit(a, n - 1), bit(A, n - 1)) and nx == t:
                w = witness(g, a, A, n - 1, k)
                xl, xh = w
                xl = (xl & ~(1 << (n - 1))) | (xb[0] << (n - 1))
                xh = (xh & ~(1 << (n - 1))) | (xb[1] << (n - 1))
                return (xl, xh)
    return None
bad = 0; tested = 0
for _ in range(400):
    a, A, g = random.getrandbits(27), random.getrandbits(27), random.getrandbits(1)
    R = runFrom({(0, g)}, a, A, 27)
    for t in R:
        tested += 1
        xl, xh = witness(g, a, A, 27, t)
        if prefixMap(xl, xh, g) != (a, A) or (carry(27, xl, Gl, 0), carry(27, xh, Gh, g)) != t: bad += 1
print("U1 (->) soundness: tested", tested, "accepted (pair, carry) instances; failures:", bad)

# ---- s7: carryRun = union -------------------------------------------------------------
bad = 0
for _ in range(3000):
    a, A, n = random.getrandbits(27), random.getrandbits(27), random.randint(0, 27)
    if runFrom({(0, 0), (0, 1)}, a, A, n) != runFrom({(0, 0)}, a, A, n) | runFrom({(0, 1)}, a, A, n): bad += 1
print("carryRun union failures:", bad)

# ---- s8: generic DP lemma on random small automata (brute force) -----------------------
def autRun(delta, s0, a, A, n):
    s = s0
    for i in range(n): s = delta(i, s, (bit(a, i), bit(A, i)))
    return s
def addEntry(s, c, L):
    for idx, (s2, c2) in enumerate(L):
        if s2 == s: return L[:idx] + [(s2, c2 + c)] + L[idx + 1:]
    return L + [(s, c)]
def dpStep(delta, n, L):
    out = []
    for (s, c) in reversed(L):
        for sig in reversed(P4):
            out = addEntry(delta(n, s, sig), c, out)
    return out
def dpTable(delta, s0, N):
    L = [(s0, 1)]
    for n in range(N): L = dpStep(delta, n, L)
    return L
def wcount(P, L): return sum(c for s, c in L if P(s))
bad = 0
for trial in range(200):
    nst = random.randint(1, 5); N = random.randint(0, 5)
    tbl = {(i, s, sig): random.randrange(nst) for i in range(N) for s in range(nst) for sig in P4}
    delta = lambda i, s, sig: tbl[(i, s, sig)]
    Pset = set(random.sample(range(nst), random.randint(0, nst)))
    P = lambda s: s in Pset
    brute = sum(1 for a in range(1 << N) for A in range(1 << N) if P(autRun(delta, 0, a, A, N)))
    if brute != wcount(P, dpTable(delta, 0, N)): bad += 1
print("generic DP lemma failures on 200 random automata:", bad)

# ---- s9: the two DP values ---------------------------------------------------------------
pairStep = lambda i, s, aA: (step(i, s[0], aA), step(i, s[1], aA))
T = dpTable(pairStep, (frozenset({(0, 0)}), frozenset({(0, 1)})), 27)
paperB = lambda s: bool(s[0] | s[1])
exactB = lambda s: bool(s[1]) or any(t[0] == 0 for t in s[0])
print("dpTable length at 27:", len(T), " max entries over levels computed below")
print("wcount paperB =", wcount(paperB, T), wcount(paperB, T) == 42235816407968)
print("wcount exactB =", wcount(exactB, T), wcount(exactB, T) == 32093389114384)
L = [((frozenset({(0, 0)}), frozenset({(0, 1)})), 1)]; mx = 1
for n in range(27): L = dpStep(pairStep, n, L); mx = max(mx, len(L))
print("max dpTable length over levels:", mx)

# ---- s5 (->) again, on pairs that are actually accepted ---------------------------------
bad = 0; tested = 0
for _ in range(1500):
    xl0, xh0, g0 = random.getrandbits(27), random.getrandbits(27), random.getrandbits(1)
    a, A = prefixMap(xl0, xh0, g0)
    for g in (0, 1):
        for n in (0, 5, 27):
            for t in runFrom({(0, g)}, a, A, n):
                tested += 1
                xl, xh = witness(g, a, A, n, t)
                pa, pA = prefixMap(xl, xh, g)
                m = (1 << n) - 1
                if (pa & m, pA & m) != (a & m, A & m) or (carry(n, xl, Gl, 0), carry(n, xh, Gh, g)) != t: bad += 1
print("U1 (->) soundness on accepted pairs: tested", tested, "instances; failures:", bad)
# exact acceptance vs E1 validity on these pairs
bad = 0
for _ in range(1500):
    xl0, xh0, g0 = random.getrandbits(27), random.getrandbits(27), random.getrandbits(1)
    if not (g0 == 1 or carry(27, xl0, Gl, 0) == 0): continue
    a, A = prefixMap(xl0, xh0, g0)
    ex = bool(runFrom({(0, 1)}, a, A, 27)) or any(t[0] == 0 for t in runFrom({(0, 0)}, a, A, 27))
    if not ex: bad += 1
print("valid triples whose prefix pair fails exact acceptance:", bad)
