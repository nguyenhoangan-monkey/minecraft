import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    return mix64(s), mix64((s + kGolden) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)
    hi2 = rotl(h, 28)
    return res, lo2, hi2

def sign_extend_32(x):
    x &= MASK32
    if x & (1 << 31):
        return x | (MASK32 << 32)
    return x

def nextLongJ(lo, hi):
    r1, lo, hi = next64(lo, hi)
    r2, lo, hi = next64(lo, hi)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    res = (((sign_extend_32(hi32) << 32) & MASK64) + sign_extend_32(lo32)) & MASK64
    return res, lo, hi

def decorationMultipliers(w):
    lo, hi = xSetSeed(w)
    a0, lo, hi = nextLongJ(lo, hi)
    b0, lo, hi = nextLongJ(lo, hi)
    return (a0 | 1), (b0 | 1)

rng = random.Random(999)
N = 50000

# 1. Check inner products popcount(w & D) % 2, popcount(w_hi & D_hi) % 2, popcount(w_hi & a_hi) % 2,
#    and shifted inner products popcount((w >> s) & D) % 2
ip_cnts = {}
for s in range(-8, 9):
    ip_cnts[s] = 0
# 2. Check correlation cov(carry_gold[i], a[j]) = P(c=1,a=1) - P(c=1)P(a=1)
c_marg = [0]*64
a_marg = [0]*64
ca_11  = [[0]*64 for _ in range(64)]

for _ in range(N):
    w = rng.getrandbits(64)
    s0 = w ^ kSilver
    c_gold = s0 ^ kGolden ^ ((s0 + kGolden) & MASK64)
    a, b = decorationMultipliers(w)
    D = (((16 * a) & MASK64) ^ w) & MASK64
    w_hi = w >> 5
    D_hi = D >> 5
    for sh in range(-8, 9):
        if sh >= 0:
            v = ((w_hi >> sh) & D_hi)
        else:
            v = (w_hi & (D_hi >> (-sh)))
        ip_cnts[sh] += bin(v).count('1') & 1
    for i in range(64):
        if (c_gold >> i) & 1:
            c_marg[i] += 1
        if (a >> i) & 1:
            a_marg[i] += 1
    # Sample covariance on subset i,j (fast)
    for i in [5, 10, 20, 30, 40, 50, 60]:
        ci = (c_gold >> i) & 1
        if ci:
            for j in range(1, 64):
                if (a >> j) & 1:
                    ca_11[i][j] += 1

print("1. Shifted GF(2) inner product bias |(w_hi >> sh) . D_hi - 0.5| (N=50000, sigma=0.0022):")
for sh in range(-8, 9):
    print(f"  sh={sh:+2d}: freq={ip_cnts[sh]/N:.5f} (dev={abs(ip_cnts[sh]/N - 0.5):.5f})")

max_cov = 0.0
for i in [5, 10, 20, 30, 40, 50, 60]:
    pc = c_marg[i] / N
    for j in range(1, 64):
        pa = a_marg[j] / N
        p11 = ca_11[i][j] / N
        cov = abs(p11 - pc * pa)
        if cov > max_cov:
            max_cov = cov
print(f"\n2. Max covariance |P(c_gold[i]=1, a[j]=1) - P(c_gold[i]=1)P(a[j]=1)|: {max_cov:.5f} (expected random ~0.004)")

# 3. Also check even-odd case (0, 1) where b(w) is used instead of a(w), on L30^-1(1<<59)
delta59 = (1 << 59) | (1 << 29)
b_same = [0]*64
N3 = 10000
for _ in range(N3):
    w = rng.getrandbits(64)
    _, b1 = decorationMultipliers(w)
    _, b2 = decorationMultipliers(w ^ delta59)
    db = b1 ^ b2
    for j in range(1, 64):
        if not ((db >> j) & 1): b_same[j] += 1
max_b = max(abs(c/N3 - 0.5) for c in b_same[1:])
best_bj = max(range(1, 64), key=lambda j: abs(b_same[j]/N3 - 0.5))
print(f"\n3. Even-odd (0,1) L30^-1(1<<59) max diff bias on b[1..63]: b[{best_bj}] dev={max_b:.5f} (noise floor ~0.015)")
