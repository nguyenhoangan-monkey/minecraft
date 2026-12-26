#!/usr/bin/env python3
"""Check not_one_B0 and test every empirical property needed by the blueprint."""

from analyze_1_1 import decorationSeed, seed64, MASK64

obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]
cols = [sum((((obs11[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
B0_MASK = (1 << 32) - 1
B1_MASK = MASK64 ^ B0_MASK

ok_not_one_B0 = all(((~cols[i]) & B0_MASK) != 0 for i in range(64))
print(f"[{'PASS' if ok_not_one_B0 else 'FAIL'}] not_one_B0 (forall i, exists r < 32, o_i(r) = 0)")

# Also check if all 64 seeds of obs11 have exact hex table we can inspect
print("First 4 entries of obs11:", [hex(x) for x in obs11[:4]])
print("Last 4 entries of obs11:", [hex(x) for x in obs11[-4:]])
