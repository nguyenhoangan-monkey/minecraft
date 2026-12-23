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

def xSetSeed(s):
    s = (s ^ K_SILVER) & MASK64
    lo = mix64(s)
    hi = mix64((s + K_GOLDEN) & MASK64)
    return lo, hi

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return res, (new_lo, new_hi)

def sign_extend32(x):
    x &= MASK32
    if x & (1 << 31):
        return x | (MASK64 ^ MASK32)
    return x

def nextLongJ(state):
    r1, state = next64(*state)
    r2, state = next64(*state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((sign_extend32(hi32) << 32) & MASK64) + sign_extend32(lo32)) & MASK64
    return val, state

def decorationMultipliers(w):
    st = xSetSeed(w)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    return a | 1, b | 1

def decorationSeed(w, cx, cz):
    a, b = decorationMultipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# 1. Verify against hTab in Minecraft/Decoration/Naive.lean
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
        28, 0, 2, 0, 0, 2]
for i, h in enumerate(hTab):
    a0, b0 = decorationMultipliers(i + 32 * h)
    a1, b1 = decorationMultipliers(i + 32 * (h + 1))
    assert (a0 % 4 == a1 % 4) and (b0 % 4 == b1 % 4), f"Mismatch at i={i}"
print("hTab verification PASSED (32/32 exact match with Naive.lean)!")

# 2. Check L30^{-1} differential on lo, hi, r0, r1, r2, r3, a, b, D(w, 1, 1)
def L30_inv(y):
    # y = x ^ (x >> 30) => x = y ^ (y >> 30) ^ (y >> 60)
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

print("\nTesting L30^{-1}(1 << k) differentials for k = 50..63:")
rng = random.Random(42)
N = 5000
for k in range(50, 64):
    delta = L30_inv(1 << k)
    lo_same_bits = [0]*64
    hi_same_bits = [0]*64
    a_same_bits = [0]*64
    b_same_bits = [0]*64
    D11_same_bits = [0]*64
    ab1_same = 0
    for _ in range(N):
        w = rng.getrandbits(64)
        w2 = w ^ delta
        lo0, hi0 = xSetSeed(w)
        lo1, hi1 = xSetSeed(w2)
        a0, b0 = decorationMultipliers(w)
        a1, b1 = decorationMultipliers(w2)
        d0 = (((16 * a0 + 16 * b0) & MASK64) ^ w)
        d1 = (((16 * a1 + 16 * b1) & MASK64) ^ w2)
        if (((a0 ^ b0) >> 1) & 1) == (((a1 ^ b1) >> 1) & 1):
            ab1_same += 1
        dlo = lo0 ^ lo1
        dhi = hi0 ^ hi1
        da = a0 ^ a1
        db = b0 ^ b1
        dd = d0 ^ d1
        for bit in range(64):
            if not ((dlo >> bit) & 1): lo_same_bits[bit] += 1
            if not ((dhi >> bit) & 1): hi_same_bits[bit] += 1
            if not ((da >> bit) & 1): a_same_bits[bit] += 1
            if not ((db >> bit) & 1): b_same_bits[bit] += 1
            if not ((dd >> bit) & 1): D11_same_bits[bit] += 1
    max_lo = max((abs(c/N - 0.5), bit, c/N) for bit, c in enumerate(lo_same_bits))
    max_a = max((abs(c/N - 0.5), bit, c/N) for bit, c in enumerate(a_same_bits) if bit >= 1)
    max_b = max((abs(c/N - 0.5), bit, c/N) for bit, c in enumerate(b_same_bits) if bit >= 1)
    max_D = max((abs(c/N - 0.5), bit, c/N) for bit, c in enumerate(D11_same_bits) if bit >= 5)
    print(f"k={k:2d} delta=0x{delta:016x} (low5={delta&31:2d}): "
          f"lo_max_bias=bit{max_lo[1]}({max_lo[2]:.3f}), "
          f"a_max=bit{max_a[1]}({max_a[2]:.3f}), "
          f"b_max=bit{max_b[1]}({max_b[2]:.3f}), "
          f"D11_max=bit{max_D[1]}({max_D[2]:.3f}), "
          f"ab1_same={ab1_same/N:.3f}")
