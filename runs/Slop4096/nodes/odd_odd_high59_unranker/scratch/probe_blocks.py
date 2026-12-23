import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return res, (new_lo, new_hi)

def sign_extend32(x):
    x &= MASK32
    return (x | (MASK64 ^ MASK32)) if (x & (1 << 31)) else x

def ab_and_D11(w):
    s = (w ^ K_SILVER) & MASK64
    st = (mix64(s), mix64((s + K_GOLDEN) & MASK64))
    r0, st = next64(*st)
    r1, st = next64(*st)
    r2, st = next64(*st)
    r3, st = next64(*st)
    a = ((((sign_extend32(r0 >> 32) << 32) & MASK64) + sign_extend32(r1 >> 32)) & MASK64) | 1
    b = ((((sign_extend32(r2 >> 32) << 32) & MASK64) + sign_extend32(r3 >> 32)) & MASK64) | 1
    d11 = (((16 * (a + b)) & MASK64) ^ w) & MASK64
    return a, b, d11

def L30_inv(y):
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

rng = random.Random(314159)

# Test 1: 256-seed blocks w_j = w0 ^ L30_inv(j << 52) for j in 0..255 (all in same 5-bit coset!)
# Check: (a) distinct D11[5..12] (8-bit prefix) vs random birthday expectation (~162.0/256)
#        (b) any bit of D11 constant across a 256-seed block, or biased in 4-seed block j in 0..3 at << 58
distinct_8bit = []
distinct_ab_mod16 = []
for _ in range(50):
    w0 = rng.getrandbits(64)
    seen8 = set()
    seen_ab = set()
    for j in range(256):
        w = w0 ^ L30_inv(j << 52)
        a, b, d = ab_and_D11(w)
        seen8.add((d >> 5) & 0xff)
        seen_ab.add(((a + b) >> 1) & 0x7)
    distinct_8bit.append(len(seen8))
    distinct_ab_mod16.append(len(seen_ab))

print(f"256-seed L30_inv(j<<52) blocks (50 trials):")
print(f"  Avg distinct D11[5..12] (8 bits): {sum(distinct_8bit)/len(distinct_8bit):.2f} (random exp = {256*(1-(255/256)**256):.2f})")
print(f"  Min/Max distinct (a+b)[1..3] (3 bits): {min(distinct_ab_mod16)}/{max(distinct_ab_mod16)} out of 8")

# Test 2: All 3 nonzero combinations of {L30_inv(1<<58), L30_inv(1<<59)} on D11[5..63]
for mask in [1, 2, 3]:
    delta = L30_inv(mask << 58)
    same = [0]*64
    N = 10000
    for _ in range(N):
        w = rng.getrandbits(64)
        _, _, d0 = ab_and_D11(w)
        _, _, d1 = ab_and_D11(w ^ delta)
        dd = d0 ^ d1
        for bit in range(5, 64):
            if not ((dd >> bit) & 1):
                same[bit] += 1
    max_dev, best_bit, best_p = max((abs(same[b]/N - 0.5), b, same[b]/N) for b in range(5, 64))
    print(f"L30_inv({mask}<<58): max D11[5..63] dev = {max_dev:.4f} at bit {best_bit} (p={best_p:.4f}, noise~0.017)")

# Test 3: Check D(w, 1, 1)[5] distribution on fixed low-5 cosets L = 0..31 (is any coset biased?)
max_coset_dev = 0
for L in range(32):
    ones = 0
    M = 2000
    for _ in range(M):
        w = L | (rng.getrandbits(59) << 5)
        _, _, d = ab_and_D11(w)
        if (d >> 5) & 1:
            ones += 1
    dev = abs(ones/M - 0.5)
    if dev > max_coset_dev:
        max_coset_dev = dev
print(f"Max coset bias on D(w,1,1)[5] over L=0..31 (M=2000 each): {max_coset_dev:.4f} (noise~0.035)")
