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

def decorationSeed(w, cx, cz):
    s = (w ^ K_SILVER) & MASK64
    st = (mix64(s), mix64((s + K_GOLDEN) & MASK64))
    r0, st = next64(*st)
    r1, st = next64(*st)
    r2, st = next64(*st)
    r3, st = next64(*st)
    a = ((((sign_extend32(r0 >> 32) << 32) & MASK64) + sign_extend32(r1 >> 32)) & MASK64) | 1
    b = ((((sign_extend32(r2 >> 32) << 32) & MASK64) + sign_extend32(r3 >> 32)) & MASK64) | 1
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

def L30_inv(y):
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

rng = random.Random(2026)
vecs = [L30_inv(1 << (48 + i)) for i in range(12)]
bit61_ones = 0
trials = 100
for _ in range(trials):
    base = rng.getrandbits(64)
    xor_sum = 0
    for mask in range(1 << 12):
        w = base
        for i in range(12):
            if (mask >> i) & 1:
                w ^= vecs[i]
        xor_sum ^= decorationSeed(w, 1, 1)
    if (xor_sum >> 61) & 1:
        bit61_ones += 1
print(f"Cube L30_inv(48..59) bit 61 ones: {bit61_ones}/{trials}")
