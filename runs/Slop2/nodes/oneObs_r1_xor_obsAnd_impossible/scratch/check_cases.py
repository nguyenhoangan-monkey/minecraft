"""Sanity checks for oneObs_r1_xor_obsAnd_impossible.

(1) Boolean identities used in the 3x3 case table (truth tables).
(2) Randomised model check: a random obs on the test set B0 ∪ {2^b} that satisfies
    pair_11_B0 / pair_01_B0 (restricted to a small index universe) admits NO pair
    (f, g) of collapsed forms with f ⊕ g = w_b on the test set.
(3) Positive control: drop pair_01_B0 and check that a model DOES exist
    (shows the hypotheses are actually used).
"""
import itertools, random

# (1) identities
for x in (False, True):
    assert (x ^ x) is False or (x ^ x) == False
    assert ((x and x) ^ x) == False           # p = q = l case
for xp, xq, xl in itertools.product((False, True), repeat=3):
    if not xp and xl:
        assert ((xp and xq) ^ xl) == True      # p != l, pair_01_B0 p l
    if not xq and xl:
        assert ((xp and xq) ^ xl) == True      # q != l, pair_01_B0 q l
print("identities ok")

IDX = 3          # obs coordinates 0..IDX-1 (enough to realise all equality patterns)
NB0 = 6          # size of the abstract B0 sample (stands for the 32 seeds)

def forms():
    yield ("Z",)
    for i in range(IDX):
        yield ("O", i)
    for p in range(IDX):
        for q in range(IDX):
            yield ("A", p, q)

def ev(form, o):
    if form[0] == "Z":
        return False
    if form[0] == "O":
        return o[form[1]]
    return o[form[1]] and o[form[2]]

def pair_ok(B0, need01=True):
    for i in range(IDX):
        for j in range(IDX):
            if not any(o[i] and o[j] for o in B0):
                return False
            if need01 and i != j and not any((not o[i]) and o[j] for o in B0):
                return False
    return True

def search(trials, need01, rng):
    found = 0
    for _ in range(trials):
        B0 = [[rng.random() < 0.5 for _ in range(IDX)] for _ in range(NB0)]
        top = [rng.random() < 0.5 for _ in range(IDX)]  # obs(2^b)
        if not pair_ok(B0, need01):
            continue
        # A-forms in one run share a single (p,q) — enforce that.
        for p, q in itertools.product(range(IDX), repeat=2):
            fs = [("Z",)] + [("O", i) for i in range(IDX)] + [("A", p, q)]
            for f, g in itertools.product(fs, repeat=2):
                if all((ev(f, o) ^ ev(g, o)) == False for o in B0) and \
                        (ev(f, top) ^ ev(g, top)) == True:
                    found += 1
    return found

rng = random.Random(1)
print("models with pair_11_B0 + pair_01_B0 :", search(20000, True, rng))
print("models with pair_11_B0 only (control):", search(20000, False, rng))
