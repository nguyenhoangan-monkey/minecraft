import random, itertools

def bit(v, i): return (v >> i) & 1

def cosetRep(c):
    lo = c & ((1 << 23) - 1)
    hi = (c >> 23) & ((1 << 59) - 1)
    return (lo | (3 << 23) | (hi << 25)) & ((1 << 59) - 1)

def v0Target(d):
    return ((d << 23) | (d << 53)) & ((1 << 59) - 1)

def candidate(c, d): return cosetRep(c) ^ v0Target(d)

def pick3(m1, m2, m3, t):
    p = {1: m1, 2: m2, 3: m3}
    L = [d for d in [1, 2, 3] if p[d]] + [0]
    k = int(t)
    return L[k] if k < len(L) else 0

# candidate bit formula
def cand_formula(c, d, i):
    if i < 23: return bit(c, i)
    if i == 23: return 1 ^ bit(d, 0)
    if i == 24: return 1 ^ bit(d, 1)
    if i == 53: return bit(c, 51) ^ bit(d, 0)
    if i == 54: return bit(c, 52) ^ bit(d, 1)
    return bit(c, i - 2)

random.seed(1)
bad = 0
cnt = 0
for _ in range(20000):
    c = random.getrandbits(57)
    for d in range(4):
        v = candidate(c, d)
        for i in range(59):
            cnt += 1
            if bit(v, i) != cand_formula(c, d, i): bad += 1
for c in [0, (1 << 57) - 1]:
    for d in range(4):
        for i in range(59):
            cnt += 1
            if bit(candidate(c, d), i) != cand_formula(c, d, i): bad += 1
print("candidate formula mismatches:", bad, "of", cnt)

T = 1
def D0(m1, m2, m3, t):
    f1 = m3 & (m1 ^ m2)
    f0 = m1 ^ ((m1 ^ T) & ((m2 ^ T) & m3))
    return (t & f1) ^ ((t ^ T) & f0)

def D1(m1, m2, m3, t):
    f1 = (m1 & m2) ^ (m3 & (m1 ^ m2))
    f0 = (m1 ^ T) & ((m2 ^ m3) ^ (m2 & m3))
    return (t & f1) ^ ((t ^ T) & f0)

print("m1 m2 m3 t | pick3 | b0 b1 | D0 D1")
ok = True
for m1, m2, m3, t in itertools.product([0, 1], repeat=4):
    d = pick3(m1, m2, m3, t)
    r = (bit(d, 0), bit(d, 1), D0(m1, m2, m3, t), D1(m1, m2, m3, t))
    print(m1, m2, m3, t, "|", d, "|", r[0], r[1], "|", r[2], r[3])
    ok &= (r[0] == r[2] and r[1] == r[3])
print("pick3 formulas all 16 OK:", ok)
