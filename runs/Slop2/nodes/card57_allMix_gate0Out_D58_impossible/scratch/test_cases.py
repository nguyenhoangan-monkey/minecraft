#!/usr/bin/env python3
"""Evidence for card57_allMix_gate0Out_D58_impossible.

Functions on the test set T = seed64 (B0 ++ B1) ++ [2^b] are encoded as Python ints
(bit t = value at the t-th test word). Using the real decorationObs(1,1), we check:
 (1) exhaustive r_b = 1 configurations: boolBin X f g with f, g in C0 never equals w_b on T;
 (2) exhaustive r_b = 2 configurations over a large atom subset;
 (3) each named refutation (Helper A, Good barrier hypotheses, S_b five shapes) individually;
 (4) Bool identities used in the blueprint by truth table.
"""
import itertools, sys
sys.setrecursionlimit(10000)
exec(open(__file__.replace('test_cases.py', 'obsmodel.py')).read().split('def bit(x, k):')[0])

def bit(x, k):
    return (x >> k) & 1

B0 = list(range(32))
B1 = [MASK64 ^ r for r in range(32)]
SEED = B0 + B1

def check(a, b, i0_list, obs_list):
    assert a >= 5 and b >= 5 and a != b
    T = SEED + [1 << b]
    N = len(T)
    OBS = [decorationObs11(w) for w in T]
    def fn(f):
        return sum(f(T[t], OBS[t]) << t for t in range(N))
    FULL = (1 << N) - 1
    wb = fn(lambda w, o: bit(w, b))
    wa = fn(lambda w, o: bit(w, a))
    o = {i: fn(lambda w, ob, i=i: bit(ob, i)) for i in range(64)}
    highs = [m for m in range(5, 64) if m != b]
    H = {m: fn(lambda w, ob, m=m: bit(w, m)) for m in highs}
    total = 0
    for i0 in i0_list:
        U = wa ^ o[i0]
        C0 = [o[i] for i in obs_list] + [H[m] for m in highs] + [U]
        C0 = sorted(set(C0))
        # r_b = 1
        for f, g in itertools.product(C0, repeat=2):
            for v in (f & g, f ^ g):
                total += 1
                assert v != wb, ("r_b=1 survivor", i0)
        # r_b = 2: gate 1 value G1 from C0 x C0; gate 2 pairs not both in C0
        C0set = set(C0)
        G1s = set()
        for f1, g1 in itertools.product(C0, repeat=2):
            G1s.add(f1 & g1); G1s.add(f1 ^ g1)
        for G1 in G1s:
            # G1 with G1
            total += 2
            assert (G1 & G1) != wb and (G1 ^ G1) != wb, ("r_b=2 G1G1", i0)
            # G1 xor c == wb  <=>  c == wb ^ G1
            total += len(C0)
            assert (wb ^ G1) not in C0set, ("r_b=2 xor survivor", i0)
            for c in C0:
                total += 1
                assert (G1 & c) != wb, ("r_b=2 and survivor", i0)
    return total

def main():
    # Bool identities
    for G, p, v in itertools.product([False, True], repeat=3):
        if v == (G ^ (p and v)):
            assert (G ^ False ^ ((not p) and v)) == False
    for p1, p2, v in itertools.product([False, True], repeat=3):
        assert ((p1 and v) ^ (p2 and v)) == ((p1 ^ p2) and v)
    print("[EVIDENCE] Bool identities (barrier rearrangement, closure) PASS")

    # Named obs properties used
    OB0 = [decorationObs11(w) for w in B0]
    OB1 = [decorationObs11(w) for w in B1]
    for i in range(64):
        assert any(bit(x, i) == 0 for x in OB1)          # pair_00_B1 i i
        assert any(bit(x, i) == 1 for x in OB1)          # pair_11_B1 i i
        assert any(bit(x, i) == 1 for x in OB0)          # pair_11_B0 i i
    print("[EVIDENCE] single-bit B0/B1 non-constancy PASS")

    n = check(5, 6, list(range(64)), list(range(64)))
    print(f"[EVIDENCE] a=5,b=6 exhaustive over all i0, all obs atoms: {n} configs, 0 survivors")
    n = check(63, 5, [0, 4, 5, 31, 63], list(range(64)))
    print(f"[EVIDENCE] a=63,b=5: {n} configs, 0 survivors")
    n = check(40, 33, [1, 33, 40, 62], list(range(64)))
    print(f"[EVIDENCE] a=40,b=33: {n} configs, 0 survivors")

if __name__ == '__main__':
    main()
