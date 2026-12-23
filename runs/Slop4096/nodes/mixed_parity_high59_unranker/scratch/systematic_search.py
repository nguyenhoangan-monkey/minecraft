import random
from collections import Counter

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
    return res, lo, hi, r1, r2

def decorationMultipliers(w):
    lo, hi = xSetSeed(w)
    a0, lo, hi, r1, r2 = nextLongJ(lo, hi)
    b0, lo, hi, r3, r4 = nextLongJ(lo, hi)
    return (a0 | 1), (b0 | 1), (lo, hi, r1, r2, r3, r4)

rng = random.Random(2026)
N = 50000

# 1. Check mod-3 relation for r1 + hi (sanity check of our derivation!) and for a, b, D
r1_hi_mod3 = Counter()
a_hi_mod3 = Counter()
a_w_mod3 = Counter()
D_w_mod3 = Counter()
for _ in range(N):
    w = rng.getrandbits(64)
    lo, hi = xSetSeed(w)
    a, b, (_, _, r1, r2, _, _) = decorationMultipliers(w)
    D = (((16 * a) & MASK64) ^ w) & MASK64
    r1_hi_mod3[(r1 + hi) % 3] += 1
    a_hi_mod3[(a + hi) % 3] += 1
    a_w_mod3[(a % 3, w % 3)] += 1
    D_w_mod3[(D % 3, w % 3)] += 1

print("1. Mod-3 checks:")
print("  (r1 + hi) % 3:", {k: round(v/N, 4) for k, v in sorted(r1_hi_mod3.items())})
print("  (a  + hi) % 3:", {k: round(v/N, 4) for k, v in sorted(a_hi_mod3.items())})
print("  (D%3, w%3) min/max freq:", round(min(D_w_mod3.values())/N, 4), round(max(D_w_mod3.values())/N, 4), "(expected 0.1111)")

# 2. Check ALL pairwise 2-bit patterns (bit i of w, bit j of D) AND (bit i of w, bit j of a) for (1,0)
# For 59*59 = 3481 pairs, check if any 2-bit pattern (00, 01, 10, 11) deviates from 0.25!
cnt_wa = [[[0]*4 for _ in range(64)] for _ in range(64)]
cnt_wD = [[[0]*4 for _ in range(64)] for _ in range(64)]
# Also check carry bits of (s + kGolden) vs a!
cnt_ca = [[[0]*4 for _ in range(64)] for _ in range(64)]
N2 = 20000
for _ in range(N2):
    w = rng.getrandbits(64)
    s = w ^ kSilver
    c_gold = (s ^ kGolden ^ ((s + kGolden) & MASK64)) # carry-in at each bit of s + kGolden
    a, b, _ = decorationMultipliers(w)
    D = (((16 * a) & MASK64) ^ w) & MASK64
    for i in range(5, 64):
        wi = (w >> i) & 1
        ci = (c_gold >> i) & 1
        for j in range(1, 64):
            aj = (a >> j) & 1
            cnt_wa[i][j][(wi << 1) | aj] += 1
            cnt_ca[i][j][(ci << 1) | aj] += 1
        for j in range(5, 64):
            Dj = (D >> j) & 1
            cnt_wD[i][j][(wi << 1) | Dj] += 1

max_dev_wa = max(abs(cnt_wa[i][j][b]/N2 - 0.25) for i in range(5,64) for j in range(1,64) for b in range(4))
max_dev_wD = max(abs(cnt_wD[i][j][b]/N2 - 0.25) for i in range(5,64) for j in range(5,64) for b in range(4))
max_dev_ca = max(abs(cnt_ca[i][j][b]/N2 - 0.25) for i in range(5,64) for j in range(1,64) for b in range(4))
min_wa = min(cnt_wa[i][j][b] for i in range(5,64) for j in range(1,64) for b in range(4))
min_wD = min(cnt_wD[i][j][b] for i in range(5,64) for j in range(5,64) for b in range(4))
print(f"\n2. Exhaustive all-pairs (59x63) 2-bit pattern scan (N={N2}, expected 5000 +- 61):")
print(f"  (w[i], a[j]): max dev={max_dev_wa:.5f}, min count={min_wa}")
print(f"  (w[i], D[j]): max dev={max_dev_wD:.5f}, min count={min_wD}")
print(f"  (carry_gold[i], a[j]): max dev={max_dev_ca:.5f}")

# 3. Check fiber distribution of D(w, 1, 0) truncated to 16 bits on coset L=0 (2^16 seeds -> 2^16 outputs)
fibers = Counter()
for x in range(1 << 16):
    w = 32 * x
    a, b, _ = decorationMultipliers(w)
    D = (((16 * a) & MASK64) ^ w) & MASK64
    y16 = (D >> 5) & 0xFFFF
    fibers[y16] += 1
hist = Counter(fibers.values())
hist[0] = (1 << 16) - len(fibers)
print("\n3. 16-bit truncated fiber distribution on coset L=0 (2^16 seeds, expected Poisson(1)):")
for k in sorted(hist):
    print(f"  fiber size {k}: {hist[k]} (frac={hist[k]/65536:.5f})")
print(f"  max fiber size: {max(fibers.values())}, total collisions C(|f|,2)={sum(v*(v-1)//2 for v in fibers.values())} (expected 32768)")

# 4. Check ALL 64 single-bit shifts delta = (1 << k) for k=5..63 on (1,0)
print("\n4. Checking all single-bit flips w -> w ^ (1 << k) for k=5..63 (N=4000):")
best_single = (0, 0, 0)
s4 = [rng.getrandbits(64) for _ in range(4000)]
for k in range(5, 64):
    delta = 1 << k
    same = [0]*64
    for w in s4:
        a1, _, _ = decorationMultipliers(w)
        a2, _, _ = decorationMultipliers(w ^ delta)
        da = a1 ^ a2
        for j in range(1, 64):
            if not ((da >> j) & 1): same[j] += 1
    for j in range(1, 64):
        dev = abs(same[j]/4000 - 0.5)
        if dev > best_single[0]:
            best_single = (dev, k, j)
print(f"  Max bias over all 59*63 single-bit diffs (w^(1<<k) -> a[j]): {best_single[0]:.5f} at k={best_single[1]}, j={best_single[2]} (expected random max ~0.032)")
