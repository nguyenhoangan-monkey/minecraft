import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64_steps(x):
    s1 = (x ^ (x >> 30)) & MASK64
    t1 = (s1 * K_MIX1) & MASK64
    u1 = (t1 ^ (t1 >> 27)) & MASK64
    t2 = (u1 * K_MIX2) & MASK64
    y  = (t2 ^ (t2 >> 31)) & MASK64
    return s1, t1, u1, t2, y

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

def trace_full(w):
    s = (w ^ K_SILVER) & MASK64
    sg = (s + K_GOLDEN) & MASK64
    lo_st = mix64_steps(s)
    hi_st = mix64_steps(sg)
    lo0, hi0 = lo_st[-1], hi_st[-1]
    r0, st1 = next64(lo0, hi0)
    r1, st2 = next64(*st1)
    r2, st3 = next64(*st2)
    r3, st4 = next64(*st3)
    a = ((((sign_extend32(r0 >> 32) << 32) & MASK64) + sign_extend32(r1 >> 32)) & MASK64) | 1
    b = ((((sign_extend32(r2 >> 32) << 32) & MASK64) + sign_extend32(r3 >> 32)) & MASK64) | 1
    return lo_st, hi_st, r0, r1, r2, r3, a, b

def L30_inv(y):
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

rng = random.Random(7)

print("=== 1. Why did r0[57] have bias at k=58? Check exact Δlo0, Δhi0, Δ(lo0+hi0), Δr0 ===")
delta58 = L30_inv(1 << 58)
# Condition on s1[58] != sg1[58] (so opposite sign ±2^58 * K_MIX1 in lo vs hi!)
same_sign_r0_57 = [0, 0]
opp_sign_r0_57 = [0, 0]
opp_sum_zero = 0
opp_total = 0
opp_diff_bits = [0]*64
opp_r0_same = [0]*64
opp_r1_same = [0]*64
opp_r2_same = [0]*64
opp_r3_same = [0]*64
opp_a_same = [0]*64
opp_b_same = [0]*64
opp_apb_same = [0]*64

for _ in range(30000):
    w = rng.getrandbits(64)
    loA, hiA, r0A, r1A, r2A, r3A, aA, bA = trace_full(w)
    loB, hiB, r0B, r1B, r2B, r3B, aB, bB = trace_full(w ^ delta58)
    # Check if sg ^ sg' == delta58
    sA = (w ^ K_SILVER) & MASK64
    sB = ((w ^ delta58) ^ K_SILVER) & MASK64
    if (((sA + K_GOLDEN) ^ (sB + K_GOLDEN)) & MASK64) != delta58:
        continue
    # Compare signs of s1[58] and sg1[58]
    sign_lo = (loA[0] >> 58) & 1
    sign_hi = (hiA[0] >> 58) & 1
    same57 = 1 if (((r0A ^ r0B) >> 57) & 1) == 0 else 0
    if sign_lo == sign_hi:
        same_sign_r0_57[same57] += 1
    else:
        opp_sign_r0_57[same57] += 1
        opp_total += 1
        sumA = (loA[-1] + hiA[-1]) & MASK64
        sumB = (loB[-1] + hiB[-1]) & MASK64
        if sumA == sumB:
            opp_sum_zero += 1
        dsum = sumA ^ sumB
        for bit in range(64):
            if not ((dsum >> bit) & 1): opp_diff_bits[bit] += 1
            if not (((r0A ^ r0B) >> bit) & 1): opp_r0_same[bit] += 1
            if not (((r1A ^ r1B) >> bit) & 1): opp_r1_same[bit] += 1
            if not (((r2A ^ r2B) >> bit) & 1): opp_r2_same[bit] += 1
            if not (((r3A ^ r3B) >> bit) & 1): opp_r3_same[bit] += 1
            if not (((aA ^ aB) >> bit) & 1): opp_a_same[bit] += 1
            if not (((bA ^ bB) >> bit) & 1): opp_b_same[bit] += 1
            if not ((((aA + bA) ^ (aB + bB)) >> bit) & 1): opp_apb_same[bit] += 1

print(f"same_sign r0[57] same_frac = {same_sign_r0_57[1]/max(1,sum(same_sign_r0_57)):.4f} (n={sum(same_sign_r0_57)})")
print(f"opp_sign  r0[57] same_frac = {opp_sign_r0_57[1]/max(1,sum(opp_sign_r0_57)):.4f} (n={sum(opp_sign_r0_57)})")
if opp_total > 0:
    print(f"opp_sign  sumA==sumB: {opp_sum_zero}/{opp_total}")
    print("opp_sign  sumA^sumB top biases:", [(b, round(opp_diff_bits[b]/opp_total, 3)) for b in range(64) if abs(opp_diff_bits[b]/opp_total - 0.5) > 0.08][:15])
    print("opp_sign  r0 top biases (32..63):", [(b, round(opp_r0_same[b]/opp_total, 3)) for b in range(32, 64) if abs(opp_r0_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  r1 top biases (32..63):", [(b, round(opp_r1_same[b]/opp_total, 3)) for b in range(32, 64) if abs(opp_r1_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  r2 top biases (32..63):", [(b, round(opp_r2_same[b]/opp_total, 3)) for b in range(32, 64) if abs(opp_r2_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  r3 top biases (32..63):", [(b, round(opp_r3_same[b]/opp_total, 3)) for b in range(32, 64) if abs(opp_r3_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  a top biases (1..63):", [(b, round(opp_a_same[b]/opp_total, 3)) for b in range(1, 64) if abs(opp_a_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  b top biases (1..63):", [(b, round(opp_b_same[b]/opp_total, 3)) for b in range(1, 64) if abs(opp_b_same[b]/opp_total - 0.5) > 0.05])
    print("opp_sign  (a+b) top biases:", [(b, round(opp_apb_same[b]/opp_total, 3)) for b in range(1, 64) if abs(opp_apb_same[b]/opp_total - 0.5) > 0.05])

print("\n=== 2. Check ALL 1-bit & 2-bit & additive differentials on w (delta & 31 == 0) for D(w,1,1) ===")
# Check single bit flips 1<<b for b=5..63, and additive +2^b for b=5..63
for mode in ["xor", "add"]:
    best = (0, None, None, None)
    for b in range(5, 64):
        delta = 1 << b
        cnt_bits = [0]*64
        M = 2000
        for _ in range(M):
            w = rng.getrandbits(64)
            w2 = (w ^ delta) if mode == "xor" else ((w + delta) & MASK64)
            _, _, _, _, _, _, a0, b0 = trace_full(w)
            _, _, _, _, _, _, a1, b1 = trace_full(w2)
            d0 = (((16 * (a0 + b0)) & MASK64) ^ w)
            d1 = (((16 * (a1 + b1)) & MASK64) ^ w2)
            dd = d0 ^ d1
            for j in range(5, 64):
                if not ((dd >> j) & 1):
                    cnt_bits[j] += 1
        for j in range(5, 64):
            dev = abs(cnt_bits[j]/M - 0.5)
            if dev > best[0]:
                best = (dev, b, j, cnt_bits[j]/M)
    print(f"Best {mode} 1-bit diff on D(w,1,1)[5..63]: dev={best[0]:.4f} at delta=2^{best[1]}, out_bit={best[2]}, p_same={best[3]:.4f} (noise~0.045)")

print("\n=== 3. Check if L30^{-1}(1<<59) + C1..C5 gives ANY bias in r0[32..63], r1, r2, r3, a, b ===")
# What if BOTH u1_lo and u1_hi have the exact minimal change at bit 32?
delta59 = L30_inv(1 << 59)
cnt_exact = 0
r0_same_ex = [0]*64
r1_same_ex = [0]*64
a_same_ex = [0]*64
b_same_ex = [0]*64
for _ in range(100000):
    w = rng.getrandbits(64)
    loA, hiA, r0A, r1A, r2A, r3A, aA, bA = trace_full(w)
    loB, hiB, r0B, r1B, r2B, r3B, aB, bB = trace_full(w ^ delta59)
    # Strongest possible condition: BOTH u1_lo and u1_hi change ONLY at bit 32 (and top 5 bits) with exact known diff!
    du_lo = (loA[2] ^ loB[2]) & ((1 << 59) - 1)
    du_hi = (hiA[2] ^ hiB[2]) & ((1 << 59) - 1)
    if du_lo != (1 << 32) or du_hi != (1 << 32):
        continue
    # Also condition on opposite signs in lo0+hi0!
    dlo = (loB[-1] - loA[-1]) & MASK64
    dhi = (hiB[-1] - hiA[-1]) & MASK64
    if ((dlo + dhi) & ((1 << 32) - 1)) != 0:
        continue
    cnt_exact += 1
    for j in range(64):
        if not (((r0A ^ r0B) >> j) & 1): r0_same_ex[j] += 1
        if not (((r1A ^ r1B) >> j) & 1): r1_same_ex[j] += 1
        if not (((aA ^ aB) >> j) & 1): a_same_ex[j] += 1
        if not (((bA ^ bB) >> j) & 1): b_same_ex[j] += 1

print(f"Super-conditioned k=59 count: {cnt_exact}/100000")
if cnt_exact > 0:
    print("  r0 biases (32..63):", [(j, round(r0_same_ex[j]/cnt_exact, 3)) for j in range(32, 64) if abs(r0_same_ex[j]/cnt_exact - 0.5) > 0.1])
    print("  r1 biases (32..63):", [(j, round(r1_same_ex[j]/cnt_exact, 3)) for j in range(32, 64) if abs(r1_same_ex[j]/cnt_exact - 0.5) > 0.1])
    print("  a biases (1..63):", [(j, round(a_same_ex[j]/cnt_exact, 3)) for j in range(1, 64) if abs(a_same_ex[j]/cnt_exact - 0.5) > 0.1])
    print("  b biases (1..63):", [(j, round(b_same_ex[j]/cnt_exact, 3)) for j in range(1, 64) if abs(b_same_ex[j]/cnt_exact - 0.5) > 0.1])
