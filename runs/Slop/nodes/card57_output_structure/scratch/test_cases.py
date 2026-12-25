"""Scaled-down model check of card57_output_structure.

Model: N output bits, D guess inputs, inputs 0..N-1 are obs, N..N+D-1 guess.
s gates, each with an arbitrary support (subset of inputs).  Wire = ('in', i) or ('g', r).
Hypotheses (scaled): outputs injective, S_obs = {0..T-1}, |S_guess| = N-T-s, |S_mix| = s,
G_guess = {}.  Conclusions: (1) every gate r is output of some x >= T and is mixed;
(2) every j in guessIn has an output m >= T equal to input N+j; (3) |guessIn| >= N-T-s.
Exhaustive over small parameters (random sampling of supports/outputs biased to satisfy hyps).
"""
import itertools, random

def check(N, D, T, s, trials):
    inputs = list(range(N + D))
    wires = [('in', i) for i in inputs] + [('g', r) for r in range(s)]
    sat = 0
    for _ in range(trials):
        supp = {}
        for r in range(s):
            k = random.randint(0, 3)
            supp[r] = set(random.sample(inputs, k))
        def sup(w):
            return {w[1]} if w[0] == 'in' else supp[w[1]]
        uo = lambda w: any(i < N for i in sup(w))
        ug = lambda w: any(i >= N for i in sup(w))
        outs = random.sample(wires, N)  # injective
        S_obs = {k for k in range(N) if uo(outs[k]) and not ug(outs[k])}
        S_guess = {k for k in range(N) if not uo(outs[k]) and ug(outs[k])}
        S_mix = {k for k in range(N) if uo(outs[k]) and ug(outs[k])}
        G_guess = {r for r in range(s) if not uo(('g', r)) and ug(('g', r))}
        if S_obs != set(range(T)) or len(S_guess) != N - T - s or len(S_mix) != s or G_guess:
            continue
        sat += 1
        guessIn = {j for j in range(D) if ('in', N + j) in outs}
        for r in range(s):
            assert any(x >= T and outs[x] == ('g', r) and uo(('g', r)) and ug(('g', r))
                       for x in range(N)), (outs, supp)
        for j in guessIn:
            assert any(m >= T and outs[m] == ('in', N + j) for m in range(N))
        assert len(guessIn) >= N - T - s
    return sat

random.seed(1)
for (N, D, T, s) in [(5, 3, 1, 2), (6, 4, 2, 2), (6, 3, 1, 3), (7, 5, 2, 3), (4, 2, 1, 1)]:
    print((N, D, T, s), "satisfying instances checked:", check(N, D, T, s, 400000))
