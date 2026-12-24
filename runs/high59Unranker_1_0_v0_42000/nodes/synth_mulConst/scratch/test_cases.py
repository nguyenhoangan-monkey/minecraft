import random, itertools

def shl(x, p, w):
    return (x << p) % (1 << w) if w > 0 else 0

def shiftSum(X, p0, ps, w):
    acc = shl(X, p0, w)
    for p in ps:
        acc = (acc + shl(X, p, w)) % (1 << w)
    return acc

def shiftSumCost(w, ps):
    return sum(5 * max(w - p, 0) for p in ps)

def bit(v, i):
    return (v >> i) & 1

def extract(v, s, m):
    return (v >> s) % (1 << m)

# 1. algebra: shiftSum X p0 ps = X * shiftSum 1 p0 ps, and X*K identity
bad = 0; cnt = 0
for _ in range(20000):
    w = random.randint(0, 10)
    M = 1 << w
    X = random.randrange(M)
    p0 = random.randint(0, 12); q0 = random.randint(0, 12)
    ps = [random.randint(0, 12) for _ in range(random.randint(0, 4))]
    qs = [random.randint(0, 12) for _ in range(random.randint(0, 4))]
    K = (shiftSum(1, p0, ps, w) - shiftSum(1, q0, qs, w)) % M
    if shiftSum(X, p0, ps, w) != (X * shiftSum(1, p0, ps, w)) % M: bad += 1
    if (X * K) % M != (shiftSum(X, p0, ps, w) - shiftSum(X, q0, qs, w)) % M: bad += 1
    cnt += 1
print("algebra cases", cnt, "bad", bad)

# 2. bit identity getLsbD_add_shiftLeft, exhaustive w <= 6
bad = 0; cnt = 0
for w in range(0, 7):
    M = 1 << w
    for p in range(0, w + 1):
        m = w - p
        for A in range(M):
            for X in range(M):
                S = (A + shl(X, p, w)) % M
                R = (extract(A, p, m) + (X % (1 << m))) % (1 << m)
                for i in range(w):
                    lhs = bit(S, i)
                    rhs = bit(A, i) if i < p else bit(R, i - p)
                    cnt += 1
                    if lhs != rhs: bad += 1
print("bit identity cases", cnt, "bad", bad)

# 2b. without p <= w hypothesis: does the identity still hold (with w - p truncated to 0)?
bad = 0
for w in range(0, 5):
    M = 1 << w
    for p in range(w + 1, w + 4):
        for A in range(M):
            for X in range(M):
                S = (A + shl(X, p, w)) % M
                for i in range(w):
                    # i < p always, rhs = A bit i
                    if bit(S, i) != bit(A, i): bad += 1
print("p > w: bits equal A's:", bad == 0)

# 3. gate-level simulation of the planned circuit, counting gates
class Ctr:
    def __init__(self): self.g = 0
    def xor(self, a, b): self.g += 1; return a ^ b
    def and_(self, a, b): self.g += 1; return a & b

def adc(C, a_bits, b_bits, cin):
    # 5 gates per bit; carries computed for every bit (as in synth_adc)
    out = []; c = cin
    for a, b in zip(a_bits, b_bits):
        g1 = C.xor(b, c); s = C.xor(a, g1)
        u = C.and_(b, c); v = C.and_(a, g1); c = C.xor(u, v)
        out.append(s)
    return out

def bits(v, w): return [bit(v, i) for i in range(w)]
def val(bs): return sum(b << i for i, b in enumerate(bs))

def addShift(C, A_bits, X_bits, p, w):
    if p >= w:
        return A_bits[:]
    m = w - p
    hi = adc(C, A_bits[p:], X_bits[:m], 0)
    return A_bits[:p] + hi

def chain(C, X_bits, p0, ps, w):
    acc = [0] * min(p0, w) + X_bits[:max(w - p0, 0)]  # free seed
    for p in ps:
        acc = addShift(C, acc, X_bits, p, w)
    return acc

def sub(C, A_bits, B_bits):
    nb = [C.xor(b, 1) for b in B_bits]
    return adc(C, A_bits, nb, 1)

def mulConst(X, w, p0, ps, q0, qs):
    C = Ctr()
    Xb = bits(X, w)
    P = chain(C, Xb, p0, ps, w)
    Q = chain(C, Xb, q0, qs, w)
    R = sub(C, P, Q)
    return val(R), C.g

bad = 0; cnt = 0; overbudget = 0
for _ in range(20000):
    w = random.randint(0, 10)
    M = 1 << w
    X = random.randrange(M)
    p0 = random.randint(0, 12); q0 = random.randint(0, 12)
    ps = [random.randint(0, 12) for _ in range(random.randint(0, 4))]
    qs = [random.randint(0, 12) for _ in range(random.randint(0, 4))]
    K = (shiftSum(1, p0, ps, w) - shiftSum(1, q0, qs, w)) % M
    r, g = mulConst(X, w, p0, ps, q0, qs)
    cnt += 1
    if r != (X * K) % M: bad += 1
    if g > shiftSumCost(w, ps) + shiftSumCost(w, qs) + 6 * w: overbudget += 1
print("circuit cases", cnt, "bad", bad, "overbudget", overbudget)

# 4. the concrete instances used by callers
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb
inst = [
    ("kMix1", 64, 0, [11,16,18,24,29,32,43,46], 3, [6,9,13,21,26,34,36,39,51,53,55,62], kMix1),
    ("kMix2", 64, 9, [12,16,22,26,28,41,43,46,52,56,58,60,63], 0, [2,4,20,24,32,34,38,54], kMix2),
    ("kMix2/33", 33, 9, [12,16,22,26,28,32], 0, [2,4,20,24], kMix2 % (1 << 33)),
    ("kMix1/36", 36, 0, [11,16,18,24,29,32], 3, [6,9,13,21,26,34], kMix1 % (1 << 36)),
    ("kMix1/6", 6, 0, [], 3, [], kMix1 % 64),
]
for name, w, p0, ps, q0, qs, K in inst:
    M = 1 << w
    ok = (shiftSum(1, p0, ps, w) - shiftSum(1, q0, qs, w)) % M == K
    budget = shiftSumCost(w, ps) + shiftSumCost(w, qs) + 6 * w
    allok = True; gmax = 0
    for _ in range(300):
        X = random.randrange(M)
        r, g = mulConst(X, w, p0, ps, q0, qs)
        gmax = max(gmax, g)
        if r != (X * K) % M: allok = False
    print(name, "hK", ok, "budget", budget, "gates", gmax, "correct", allok)
