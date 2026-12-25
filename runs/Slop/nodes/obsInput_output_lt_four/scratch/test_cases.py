# Check the only arithmetic fact the plan uses:
# for r < 16 and 4 <= k < 64, bit k of BitVec.ofNat 64 r is false,
# while bits 0..3 can be true (so the bound k >= 4 is sharp for this witness family).
bad = [(r, k) for r in range(16) for k in range(4, 64) if (r >> k) & 1]
print("violations k>=4:", bad)
low_true = sorted({k for r in range(16) for k in range(4) if (r >> k) & 1})
print("low bits hit by some r<16:", low_true)
assert not bad and low_true == [0, 1, 2, 3]
print("OK")
