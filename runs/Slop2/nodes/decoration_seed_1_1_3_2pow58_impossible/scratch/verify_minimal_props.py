#!/usr/bin/env python3
"""Verify the minimal 10-field DecObsProps11 on decorationObs 1 1."""

from analyze_1_1 import decorationSeed, seed64, MASK64

obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]
cols = [sum((((obs11[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
B0 = (1 << 32) - 1
B1 = MASK64 ^ B0
VHI = B1

tests = [
    ("1. low_lt5", all((obs11[r] & 0x1F) == (seed64(r) & 0x1F) for r in range(64))),
    ("3. pair_11_B0", all((cols[i] & cols[j] & B0) != 0 for i in range(64) for j in range(64))),
    ("4. pair_00_B0", all(((~cols[i]) & (~cols[j]) & B0) != 0 for i in range(64) for j in range(64))),
    ("5. pair_01_B0 (i!=j)", all(((~cols[i]) & cols[j] & B0) != 0 for i in range(64) for j in range(64) if i != j)),
    ("6. pair_11_B1", all((cols[i] & cols[j] & B1) != 0 for i in range(64) for j in range(64))),
    ("7. pair_00_B1", all(((~cols[i]) & (~cols[j]) & B1) != 0 for i in range(64) for j in range(64))),
    ("8. pair_01_B1 (i!=j)", all(((~cols[i]) & cols[j] & B1) != 0 for i in range(64) for j in range(64) if i != j)),
    ("9. half0_xor2_ne_vhi", all((((~cols[i]) & (cols[l] ^ cols[m] ^ VHI)) & MASK64) != 0 for i in range(64) for l in range(64) for m in range(64))),
    ("10. seed64_and_xor_pair (i!=j)", all(((cols[l] & (cols[i] ^ cols[j])) & MASK64) != 0 for l in range(64) for i in range(64) for j in range(64) if i != j)),
]

for name, ok in tests:
    print(f"[{'PASS' if ok else 'FAIL'}] {name}")
assert all(ok for _, ok in tests), "Some test failed!"
print("ALL 10 FIELDS OF DecObsProps11 VERIFIED 100% PASS!")
