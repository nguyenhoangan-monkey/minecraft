# Exhaustive check of A - B == A + (B xor allOnes) + setWidth_w(ofBool true) mod 2^w, w = 0..8
bad = 0; total = 0
for w in range(0, 9):
    M = 1 << w
    allones = M - 1
    one_w = 1 % M          # (ofBool true).setWidth w : toNat = 1 % 2^w
    for a in range(M):
        for b in range(M):
            total += 1
            lhs = (a - b) % M
            rhs = (a + (b ^ allones) + one_w) % M
            if lhs != rhs: bad += 1
print("cases", total, "mismatches", bad)
# gate count of a ripple design: w XOR-with-1 (NOT) + 5 per full-adder bit
for w in [0,1,2,28,59,64]:
    print(w, "budget 6w =", 6*w, " xorConst w + adc 5w =", w + 5*w)
