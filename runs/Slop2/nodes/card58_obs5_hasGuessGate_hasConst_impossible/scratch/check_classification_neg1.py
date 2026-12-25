"""Brute-force check of the semantic lemma `guessOnly_value_classification`
in a small model: words have n bits, S is a set of bit positions, covered digits
are bit projections w -> w_k, the (at most one) uncovered digit j* is an ARBITRARY
Boolean function f of the word (all 2^(2^n) of them are enumerated).

Conclusion checked for every admissible U:
   V(U)  := for all w with w_k = 0 for all k in S, U(w) = 0
   or  exists m in S with U(w) = not w_m for all w.

Also checks that the hypotheses are not vacuous (counts surviving configs).
"""
import itertools

n = 3
W = list(range(2 ** n))
bit = lambda w, k: (w >> k) & 1


def boolBin(isX, x, y):
    return x ^ y if isX else x & y


def V(U, S):
    return all(U[w] == 0 for w in W if all(bit(w, k) == 0 for k in S))


def NEG(U, S):
    return any(all(U[w] == 1 - bit(w, m) for w in W) for m in S)


def ok(U, S):
    return V(U, S) or NEG(U, S)


proj = {k: tuple(bit(w, k) for w in W) for k in range(n)}
allf = list(itertools.product([0, 1], repeat=len(W)))

fail = 0
survive2A = survive2B = 0
for r in range(1, n + 1):
    for S in itertools.combinations(range(n), r):
        # ---------- case 2A: every digit is covered by some k in S
        digits = [proj[k] for k in S]
        for b0 in (0, 1):
            const = tuple([b0] * len(W))
            args = [("d", d) for d in digits] + [("c", const)]
            for isX in (0, 1):
                for (t1, A1), (t2, A2) in itertools.product(args, repeat=2):
                    if t1 == "c" and t2 == "c":
                        pass  # hAdig DROPPED
                    gam = tuple(boolBin(isX, A1[w], A2[w]) for w in W)
                    survive2A += 1
                    for U in [gam] + digits:
                        if not ok(U, S):
                            fail += 1
                            print("FAIL 2A", S, b0, isX, A1, A2, U)
        # ---------- case 2B: gamma = w_{k0}, k0 in S; digits != j* covered by k in S\{k0};
        # j* arbitrary function f
        for k0 in S:
            cov = [proj[k] for k in S if k != k0]
            for f in allf:
                for b0 in (0, 1):
                    const = tuple([b0] * len(W))
                    args = [("d", d) for d in cov] + [("d", f), ("c", const)]
                    for isX in (0, 1):
                        for (t1, A1), (t2, A2) in itertools.product(args, repeat=2):
                            if t1 == "c" and t2 == "c":
                                continue
                            gam = tuple(boolBin(isX, A1[w], A2[w]) for w in W)
                            if gam != proj[k0]:
                                continue  # hcov(2B): gamma(w) = w_{k0}
                            survive2B += 1
                            for U in [gam] + cov + [f]:
                                if not ok(U, S):
                                    fail += 1
                                    print("FAIL 2B", S, k0, f, b0, isX, A1, A2, U)

print("n =", n, "surviving 2A configs:", survive2A, "surviving 2B configs:", survive2B,
      "failures:", fail)
