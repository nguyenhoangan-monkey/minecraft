r"""Exploratory checks for card58_oneGuessGate_impossible.

(1) Exhaustive check of the Boolean lemma s5 (card58_guessGate_bool) in a scaled model:
    words are n-bit integers (n = 3), D in {1, 2, 3}.  U w j = bit m(j) of w for j != j0
    (m(j) in S \ {k0}, repeats allowed), U w j0 = an arbitrary function f of w.
    Hypothesis hgamma: for all w, bit k0 of w = op(U w p, U w q).
    Claim: for all w with all S-bits zero, f(w) = 0.
    Also record which (isXor, p, q) shapes are consistent at all (should be exactly
    'and, p=q=j0' and 'xor, exactly one of p,q = j0').

(2) Necessity probes: drop k0 in S, drop m(j) != k0, drop m(j) in S: find counterexamples.

(3) Real-table check of the DecObsProps field used by s7 (not_zero_B0_16) is done by the
    parent; here we re-check the bit facts BF0, BF1 used by s7 in 64-bit arithmetic.
"""
import itertools

def bit(w, k):
    return (w >> k) & 1

def check_bool_lemma(n, D, require_k0_in_S=True, require_m_ne_k0=True, require_m_in_S=True):
    words = range(1 << n)
    pos = range(n)
    counterexamples = []
    consistent_shapes = set()
    configs = 0
    for Smask in range(1 << n):
        S = [k for k in pos if (Smask >> k) & 1]
        for k0 in pos:
            if require_k0_in_S and k0 not in S:
                continue
            for j0 in range(D):
                others = [j for j in range(D) if j != j0]
                mcands = [m for m in pos
                          if (not require_m_in_S or m in S) and (not require_m_ne_k0 or m != k0)]
                for mvals in itertools.product(mcands, repeat=len(others)):
                    m = dict(zip(others, mvals))
                    for isXor in (0, 1):
                        for p in range(D):
                            for q in range(D):
                                for fbits in range(1 << (1 << n)):
                                    configs += 1
                                    def U(w, j):
                                        if j == j0:
                                            return (fbits >> w) & 1
                                        return bit(w, m[j])
                                    ok = True
                                    for w in words:
                                        a, b = U(w, p), U(w, q)
                                        val = (a ^ b) if isXor else (a & b)
                                        if bit(w, k0) != val:
                                            ok = False
                                            break
                                    if not ok:
                                        continue
                                    shape = ('xor' if isXor else 'and',
                                             'p=j0' if p == j0 else 'p!=j0',
                                             'q=j0' if q == j0 else 'q!=j0',
                                             'p=q' if p == q else 'p!=q')
                                    consistent_shapes.add(shape)
                                    for w in words:
                                        if all(bit(w, k) == 0 for k in S):
                                            if U(w, j0) != 0:
                                                counterexamples.append(
                                                    (S, k0, j0, m, isXor, p, q, fbits, w))
                                                break
    return configs, consistent_shapes, counterexamples

if __name__ == '__main__':
    n = 3
    for D in (1, 2, 3):
        configs, shapes, cex = check_bool_lemma(n, D)
        print(f"s5 n={n} D={D}: configs={configs}, counterexamples={len(cex)}, "
              f"consistent shapes={sorted(shapes)}")
    # necessity probes
    for label, kw in [("drop k0 in S", dict(require_k0_in_S=False)),
                      ("drop m != k0", dict(require_m_ne_k0=False)),
                      ("drop m in S", dict(require_m_in_S=False))]:
        configs, shapes, cex = check_bool_lemma(n, 2, **kw)
        print(f"necessity [{label}] D=2: counterexamples={len(cex)}; first={cex[0] if cex else None}")

    # BF0 / BF1 in 64-bit arithmetic
    bf0 = all(bit(1 << a, k) == (1 if a == k else 0) for a in range(64) for k in range(64))
    bf1 = all(bit(r, k) == 0 for r in range(16) for k in range(4, 64))
    print(f"BF0={bf0} BF1={bf1}")
