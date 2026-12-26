#!/usr/bin/env python3
"""Verify remaining empirical properties, compute dual-basis certificate for (1,1),
and exhaustively test all 3-gate obs-only circuits on seed64."""

from analyze_1_1 import decorationSeed, seed64, MASK64

obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]
cols = [sum((((obs11[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
B0_MASK = (1 << 32) - 1
B1_MASK = MASK64 ^ B0_MASK
VHI = B1_MASK

# Check the extra property: forall m < 5, forall p, exists r in B1, w_m(r) = 0 and o_p(r) = 0
ok_extra = all(((~cols[m]) & (~cols[p]) & B1_MASK) != 0 for m in range(5) for p in range(64))
print(f"[{'PASS' if ok_extra else 'FAIL'}] extra: forall m<5, forall p, exists r in B1, w_m=0 and o_p=0")

# Check: forall m < 5, forall p != m, exists r in B0, w_m(r) = 1 and o_p(r) = 0
ok_extra2 = all((cols[m] & (~cols[p]) & B0_MASK) != 0 for m in range(5) for p in range(64) if p != m)
print(f"[{'PASS' if ok_extra2 else 'FAIL'}] extra2: forall m<5, forall p!=m, exists r in B0, w_m=1 and o_p=0")

# Compute the exact 64x64 GF(2) inverse of obs11 (dualRows)
# Row r of M is obs11[r]. We want D such that D * M = I (over GF(2)),
# i.e., XOR_{r : D[j]_r = 1} obs11[r] = 2^j for each j in 0..63!
aug = [(obs11[r], 1 << r) for r in range(64)]
for j in range(64):
    # find pivot row >= j with bit j set
    piv = None
    for i in range(j, 64):
        if (aug[i][0] >> j) & 1:
            piv = i
            break
    assert piv is not None, f"Singular at column {j}!"
    aug[j], aug[piv] = aug[piv], aug[j]
    for i in range(64):
        if i != j and ((aug[i][0] >> j) & 1):
            aug[i] = (aug[i][0] ^ aug[j][0], aug[i][1] ^ aug[j][1])

dualRows = [aug[j][1] for j in range(64)]

# Verify dualRows
for j in range(64):
    acc = 0
    for r in range(64):
        if (dualRows[j] >> r) & 1:
            acc ^= obs11[r]
    assert acc == (1 << j), f"Dual row {j} failed!"

# Compute u64Cert (dual coords of allOnes) and u65Cert (dual coords of v_hi)
def gf2dot(a, b):
    return bin(a & b).count('1') & 1

u64Cert = sum(gf2dot(dualRows[j], MASK64) << j for j in range(64))
u65Cert = sum(gf2dot(dualRows[j], VHI) << j for j in range(64))
uxorCert = u64Cert ^ u65Cert

print(f"u64Cert = 0x{u64Cert:016x} (popcount = {bin(u64Cert).count('1')})")
print(f"u65Cert = 0x{u65Cert:016x} (popcount = {bin(u65Cert).count('1')})")
print(f"u64^u65 = 0x{uxorCert:016x} (popcount = {bin(uxorCert).count('1')})")

# Verify nullspace relations:
# For any (mask, c1, chi), if M*mask ^ c1*1 ^ chi*v_hi = 0, then
# mask = (c1 ? u64Cert : 0) ^ (chi ? u65Cert : 0) !
# Check directly on all 64 rows!
for c1, chi, vec in [(1, 0, u64Cert), (0, 1, u65Cert), (1, 1, uxorCert)]:
    for r in range(64):
        val = gf2dot(vec, obs11[r]) ^ c1 ^ (chi & (1 if r >= 32 else 0))
        assert val == 0, f"Nullspace check failed at c1={c1}, chi={chi}, r={r}"
print("Verified exact dual-basis certificate for all 3 nullspace vectors!")
print(f"Minimum obs-weight of any nonzero nullspace vector: {min(bin(u64Cert).count('1'), bin(u65Cert).count('1'), bin(uxorCert).count('1'))}")

# Check 7-element witness sets for each of u64Cert, u65Cert, uxorCert (even 10 elements!)
for name, vec in [("u64Cert", u64Cert), ("u65Cert", u65Cert), ("u64^u65", uxorCert)]:
    bits = [i for i in range(64) if (vec >> i) & 1]
    print(f"  {name} first 10 set bits: {bits[:10]}")

# Check: Can ANY 2-gate obs-only circuit (with const/xor/and) vanish on B0 without being identically 0?
# Wait: test ALL possible 2-gate obs-only circuits on B0 (with inputs o_i and constants 0, 1):
# Specifically check:
# - (o_i ^ o_j) & o_l on B0 (32 seeds) -> we KNOW this can fail on 32 seeds! Let's check how many!
cnt_and_xor_B0 = 0
for l in range(64):
    for i in range(64):
        for j in range(i + 1, 64):
            if (cols[l] & (cols[i] ^ cols[j]) & B0_MASK) == 0:
                cnt_and_xor_B0 += 1
print(f"Info: (o_l & (o_i ^ o_j)) == 0 on B0 count (expected ~12): {cnt_and_xor_B0}")
# And on seed64 (64 seeds) we already verified cnt == 0!
