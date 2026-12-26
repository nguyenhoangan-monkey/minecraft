M = (1 << 64) - 1
bit = lambda x, j: (x >> j) & 1

# B1 points: allOnes ^ r, r < 32, have every bit j >= 5 set.
fails = sum(1 for r in range(32) for j in range(5, 64) if bit(M ^ r, j) != 1)
print("B1 high-bit failures:", fails)

# twoPow b: bit j set iff j == b.
fails = sum(1 for b in range(64) for j in range(64) if bit(1 << b, j) != (1 if j == b else 0))
print("twoPow failures:", fails)

# boolBin isXor false false = false for both ops; boolBin on (false,true) xor = true; (true,true) and = true
boolBin = lambda isx, x, y: (x ^ y) if isx else (x & y)
print("boolBin(.,0,0):", [boolBin(i, 0, 0) for i in (0, 1)])
print("xor(0,1):", boolBin(1, 0, 1), " and(1,1):", boolBin(0, 1, 1))

# Case 4 logic: at a B1 point, w_a = 1, w_b = 1 => f = 1 => 1 ^ Y0 = 1 => Y0 = 0.
for Y0 in (0, 1):
    f = 1 ^ Y0
    print("Y0", Y0, "f", f, "consistent with f=1:", f == 1)
