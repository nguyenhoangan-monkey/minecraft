# Exhaustively confirm that the paper-accepted pair (a, A) = (0x6f09523, 0x6af2251) does not occur:
# no (xl, c) with xh = a ^ xl satisfies A = (xl + Gl) ^ (xh + Gh + c) mod 2^27 together with validity,
# while an invalid witness (c = 0 with carry27 = 1) does exist.
import numpy as np
G = 0x9E3779B97F4A7C15
M27 = (1 << 27) - 1
Gl, Gh = G & M27, (G >> 30) & M27
a, A = 0x6f09523, 0x6af2251
valid_hits = 0; invalid_hits = 0
CH = 1 << 24
for start in range(0, 1 << 27, CH):
    xl = np.arange(start, start + CH, dtype=np.uint64)
    xh = xl ^ np.uint64(a)
    lo = xl + np.uint64(Gl)
    k27 = lo >> np.uint64(27)
    for c in (0, 1):
        val = ((lo & np.uint64(M27)) ^ ((xh + np.uint64(Gh + c)) & np.uint64(M27))) == np.uint64(A)
        if c == 1:
            valid_hits += int(val.sum())
        else:
            valid_hits += int((val & (k27 == 0)).sum())
            invalid_hits += int((val & (k27 == 1)).sum())
print("valid preimages:", valid_hits, " invalid (k30=0, k27=1) preimages:", invalid_hits)
