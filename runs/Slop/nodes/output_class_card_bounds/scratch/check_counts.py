"""Random model check of output_class_card_bounds.

Model: inputs 0..63 are obs inputs, 64..64+D-1 guess inputs. Gates: const (no args) or
binary (two earlier wires). Support of a wire = union of argument supports (syntactic).
Outputs: injective map Fin 64 -> wires, conditioned on hne (nonempty support) and hlow
(an output equal to an obs input i<64 sits at bit k<4). Check the six conjuncts.
"""
import random

def run(trials=20000, seed=1):
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        D = rng.randint(55, 64)
        n = 64 + D
        size = rng.randint(0, 6)
        supp_gate = []
        for r in range(size):
            if rng.random() < 0.25:
                supp_gate.append(frozenset())
            else:
                args = []
                for _a in range(2):
                    if r > 0 and rng.random() < 0.4:
                        args.append(('g', rng.randrange(r)))
                    else:
                        args.append(('i', rng.choice([rng.randrange(64), 64 + rng.randrange(D)] if D else [rng.randrange(64)])))
                s = set()
                for (t, x) in args:
                    s |= ({x} if t == 'i' else supp_gate[x])
                supp_gate.append(frozenset(s))
        wires = [('i', i) for i in range(n)] + [('g', r) for r in range(size)]
        def supp(w):
            return frozenset({w[1]}) if w[0] == 'i' else supp_gate[w[1]]
        # outputs: injective, nonempty support, hlow
        outs = [None] * 64
        used = set()
        ok = True
        # bias: put gate wires at random bits
        order = list(range(64)); rng.shuffle(order)
        for k in order:
            cands = [w for w in wires if w not in used and supp(w)
                     and not (w[0] == 'i' and w[1] < 64 and k >= 4)]
            gate_c = [w for w in cands if w[0] == 'g']
            if gate_c and rng.random() < 0.15:
                w = rng.choice(gate_c)
            else:
                if not cands:
                    ok = False; break
                w = rng.choice(cands)
            outs[k] = w; used.add(w)
        if not ok:
            continue
        O = lambda w: any(i < 64 for i in supp(w))
        G = lambda w: any(i >= 64 for i in supp(w))
        S_obs = [k for k in range(64) if O(outs[k]) and not G(outs[k])]
        S_guess = [k for k in range(64) if not O(outs[k]) and G(outs[k])]
        S_mix = [k for k in range(64) if O(outs[k]) and G(outs[k])]
        Gw = lambda r: ('g', r)
        G_const = [r for r in range(size) if not O(Gw(r)) and not G(Gw(r))]
        G_obs = [r for r in range(size) if O(Gw(r)) and not G(Gw(r))]
        G_guess = [r for r in range(size) if not O(Gw(r)) and G(Gw(r))]
        G_mix = [r for r in range(size) if O(Gw(r)) and G(Gw(r))]
        T = [k for k in S_obs if k >= 4]
        assert len(S_obs) + len(S_guess) + len(S_mix) == 64
        assert len(S_mix) <= len(G_mix)
        assert len(T) <= len(G_obs)
        assert len(S_obs) <= 4 + len(T)
        assert all(outs[k][0] == 'g' and outs[k][1] in G_obs for k in T)
        assert len(G_const) + len(G_obs) + len(G_guess) + len(G_mix) == size
        checked += 1
    return checked

if __name__ == "__main__":
    c = run()
    print("checked", c, "random circuits: ALL SIX CONJUNCTS HOLD")
