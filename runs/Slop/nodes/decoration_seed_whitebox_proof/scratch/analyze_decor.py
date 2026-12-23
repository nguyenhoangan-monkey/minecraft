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
    s = s ^ kSilver
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return (lo, hi)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return res, (lo2, hi2)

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

def rngPair(w):
    st = xSetSeed(w)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    return (a | 1), (b | 1)

def decorationSeed(w, cx, cz):
    a, b = rngPair(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w)

# Verify against hTab in Epsilon.lean!
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
        28, 0, 2, 0, 0, 2]
ok = True
for i, h in enumerate(hTab):
    a0, b0 = rngPair(i + 32 * h)
    a1, b1 = rngPair(i + 32 * (h + 1))
    if (a0 % 4 != a1 % 4) or (b0 % 4 != b1 % 4):
        print(f"MISMATCH at i={i}")
        ok = False
print("hTab verification:", ok)

# Exact gate count estimator for GF(2) circuit of decorationSeed
def csd_digits(c, bits=64):
    # Non-adjacent form (NAF)
    digits = []
    n = c & ((1 << bits) - 1)
    i = 0
    while n > 0 and i < bits:
        if n & 1:
            d = 2 - (n & 3) # +1 or -1
            n -= d
            digits.append((i, d))
        n >>= 1
        i += 1
    return digits

print("kMix1 popcount:", bin(kMix1).count("1"), "NAF terms:", len(csd_digits(kMix1)))
print("kMix2 popcount:", bin(kMix2).count("1"), "NAF terms:", len(csd_digits(kMix2)))

def const_mul_partial_bits(c, width=64):
    # Using unsigned popcount: sum of (width - k) for each set bit k
    total_bits = sum(width - k for k in range(width) if (c >> k) & 1)
    # Using NAF: sum of (width - k) for each nonzero NAF digit (plus negations)
    naf = csd_digits(c, width)
    naf_bits = sum(width - k for k, d in naf)
    return total_bits, naf_bits, len(naf)

print("kMix1 bits (unsigned, NAF, len):", const_mul_partial_bits(kMix1))
print("kMix2 bits (unsigned, NAF, len):", const_mul_partial_bits(kMix2))
print("Worst-case 60-bit const bits (unsigned, NAF):",
      const_mul_partial_bits((1<<60)-1, 60),
      const_mul_partial_bits(0x555555555555555, 60))

# Count gates of 2-bit-at-a-time (radix-4) constant multiplication for arbitrary 60-bit constant:
# Precompute 3*x = x + (x << 1) : 60-bit adder = ~300 gates.
# Then 30 pairs of bits -> at most 30 terms to add!
# Sum_{j=0}^{29} (60 - 2*j) = 30 * 31 = 930 bits!
# Wait: with radix-8 (precompute 3x, 5x, 7x = 3 adders = 900 gates), 20 terms!
# Sum_{j=0}^{19} (60 - 3*j) = 20 * 31.5 = 630 bits! 630 * 5 = 3150 + 900 = 4050 gates!
# With radix-16 (precompute 3x,5x,7x,9x,11x,13x,15x = 7 adders = 2100 gates), 15 terms!
# Sum_{j=0}^{14} (60 - 4*j) = 15 * 32 = 480 bits -> 480 * 5 = 2400 + 2100 = 4500 gates!
print("Radix-8 worst-case 60-bit const mul estimate:", 3 * 300 + (630 - 60) * 5)
print("Radix-8 kMix1 estimate:", 3 * 320 + (sum(64 - 3*j for j in range(22) if (kMix1 >> (3*j)) & 7) - 64) * 5)
print("Radix-8 kMix2 estimate:", 3 * 320 + (sum(64 - 3*j for j in range(22) if (kMix2 >> (3*j)) & 7) - 64) * 5)
