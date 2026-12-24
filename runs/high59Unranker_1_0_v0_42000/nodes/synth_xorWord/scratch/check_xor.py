# Model check: wordBits as list of bit-functions; one xor gate per bit; count gates.
import itertools
def bits(v, w): return [(v >> i) & 1 for i in range(w)]
for w in range(0, 5):
    for n in range(0, 3):
        # random-ish A, B: maps from inputs (n bits) to w-bit words
        inputs = list(itertools.product([0,1], repeat=n))
        A = {x: (sum(x)*3 + 5) % (1 << w) if w else 0 for x in inputs}
        B = {x: (sum(b<<i for i,b in enumerate(x))*7 + 1) % (1 << w) if w else 0 for x in inputs}
        gates = 0
        for i in range(w):
            gates += 1
            for x in inputs:
                assert bits(A[x],w)[i] ^ bits(B[x],w)[i] == bits(A[x]^B[x],w)[i]
        assert gates == w
print("ok: per-bit xor identity and gate count = w for w in 0..4")
