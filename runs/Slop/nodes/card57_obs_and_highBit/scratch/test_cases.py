M = (1 << 64) - 1
bad = [(r, x) for r in range(16) for x in range(4, 64) if not ((M ^ r) >> x) & 1]
print("BF3 failures:", bad)
# low bits are not forced: show x<4 genuinely varies (why 4 <= x is needed)
print("x<4 bits of allOnes^r over r<16:", [[((M ^ r) >> x) & 1 for r in range(16)] for x in range(4)])
print("2^4 <= 2^x for 4<=x<64:", all(16 <= 2**x for x in range(4, 64)))
