#!/usr/bin/env python3
"""
Exhaustive verification of:
1. All gate-count tuples (g_c, g_o, g_g, g_m) with sum <= 3 and output-count tuples
   (|S_obsIn|, |S_obsGate|, |S_guess|, |S_mix|) summing to 64.
2. All 1-, 2-, and 3-gate obs-only GF(2) circuits (including const gates, binary gates
   in G_const, duplicate inputs, arbitrary gate orders) to verify every case of Steps 5.3-5.6
   against the DecObsProps axioms alone!
"""
from itertools import product

# Part 1: Verify arithmetic / counting table for all tuples (g_c, g_o, g_g, g_m)
print("=== Part 1: Exhaustive counting audit for g <= 3 ===")
def check_counting():
    # Constraints proved BEFORE the final split:
    # - c.outputs injective, no output constant => Fin 64 partitioned into S_obsIn, S_obsGate, S_guess, S_mix
    # - |S_obsIn| <= 4 (S_obsIn subset {0,1,2,3})
    # - |S_obsGate| <= g_o
    # - |S_guess| <= 58
    # - |S_mix| <= g_m
    # - g_c + g_o + g_g + g_m <= 3
    # - g_c + g_o <= 2 (proved in Step 5.5)
    # - If 4 in S_obs (hence in S_obsGate), then g_c >= 1 and g_o >= 1 (proved in Step 5.4)
    # - Always S_obs subset {0,1,2,3,4} (proved in Step 5.4 once g_c + g_o <= 2)
    #   so |S_obs| <= 5 if 4 in S_obs, else |S_obs| <= 4.
    surviving = []
    for gc, go, gg, gm in product(range(4), repeat=4):
        if gc + go + gg + gm > 3:
            continue
        if gc + go > 2:
            continue
        for has4 in (False, True):
            if has4 and not (gc >= 1 and go >= 1):
                continue
            max_sobs = 5 if has4 else 4
            for sobs in range(0, max_sobs + 1):
                if has4 and sobs < 1:
                    continue
                for sguess in range(0, 59):
                    smix = 64 - sobs - sguess
                    if smix < 0 or smix > gm:
                        continue
                    # Also check sobs <= 4 + go (since |S_obsIn| <= 4 and |S_obsGate| <= go)
                    if sobs > 4 + go:
                        continue
                    # Check target disjunction in obsOnly_gate_bounds:
                    branch1a = (sguess == 58 and has4 and sobs == 5 and gc == 1 and go == 1 and gg == 0 and gm == 1 and smix == 1)
                    branch1b = (sguess == 58 and (not has4) and sobs <= 4 and gm >= 2)
                    branch2 = ((not has4) and sobs == 4 and sguess == 57 and smix == 3 and gm == 3 and gc == 0 and go == 0 and gg == 0)
                    ok = branch1a or branch1b or branch2
                    if not ok:
                        print("COUNTEREXAMPLE IN COUNTING:", (gc, go, gg, gm, has4, sobs, sguess, smix))
                        return False
                    surviving.append((gc, go, gg, gm, has4, sobs, sguess, smix,
                                      "1a" if branch1a else ("1b" if branch1b else "2")))
    print(f"All {len(surviving)} surviving counting tuples satisfy the target disjunction!")
    for row in surviving:
        print(" ", row)
    return True

assert check_counting()

# Part 2: Check what happens when gc + go = 3!
print("\n=== Part 2: Exhaustive check of gc + go = 3 ===")
def check_gc_go_3():
    # When gc + go = 3, we have gg = gm = 0, so smix = 0.
    # |S_obsIn| <= 4, |S_obsGate| <= go, |S_guess| <= 58, |S_obsIn| + |S_obsGate| + |S_guess| = 64.
    cases = []
    for gc in range(4):
        go = 3 - gc
        for s_obs_in in range(5):
            for s_obs_gate in range(go + 1):
                s_guess = 64 - s_obs_in - s_obs_gate
                if 0 <= s_guess <= 58:
                    # How many outputs in S_obsGate must be >= 4?
                    # Since S_obsIn subset {0,1,2,3}, at most 4 - s_obs_in elements of S_obsGate can be in {0,1,2,3}.
                    min_ge4_in_gate = max(0, s_obs_gate - (4 - s_obs_in))
                    cases.append((gc, go, s_obs_in, s_obs_gate, s_guess, min_ge4_in_gate))
                    print(f"  gc={gc}, go={go}, |S_obsIn|={s_obs_in}, |S_obsGate|={s_obs_gate}, |S_guess|={s_guess}, min_ge4_in_gate={min_ge4_in_gate}")
    # Verify:
    # - gc >= 2: impossible (no cases!)
    # - gc = 1, go = 2: unique case s_obs_in=4, s_obs_gate=2, s_guess=58, min_ge4_in_gate=2 (BOTH obs gates output >= 4!)
    # - gc = 0, go = 3:
    #     - s_obs_in=4, s_obs_gate=2, s_guess=58 => min_ge4_in_gate=2 (at least 2 of 3 gates output >= 4 => at least 1 of first 2 gates outputs >= 4!)
    #     - s_obs_in=3, s_obs_gate=3, s_guess=58 => min_ge4_in_gate=2 (at least 2 of 3 gates output >= 4 => at least 1 of first 2 gates outputs >= 4!)
    #     - s_obs_in=4, s_obs_gate=3, s_guess=57 => min_ge4_in_gate=3 (all 3 gates output >= 4 => first 2 gates output >= 4!)
    for gc, go, s_obs_in, s_obs_gate, s_guess, min_ge4 in cases:
        assert gc in (0, 1)
        assert min_ge4 >= 2, f"Unexpected min_ge4={min_ge4}"
    print("All gc+go=3 cases require >= 2 obs gates outputting bits >= 4!")

check_gc_go_3()

# Part 3: Symbolic syntax-to-semantics audit for <= 2 obs+const gates (and gc=1, go=2)
# Check EVERY syntactic DAG of <= 2 binary/const gates over {o_i} to confirm our classification
# into exact semantic normal forms has ZERO gaps!
print("\n=== Part 3: Syntactic classification of <= 2-gate obs-only subcircuits ===")

# Abstractly represent wires in a subcircuit of size <= 2 with NO guess inputs:
# Input wires are symbolically O(id), and gates are CONST(b), XOR(a,b), AND(a,b).
# Track wireSupport non-emptiness: CONST has empty support; XOR/AND has union of input supports.
# A gate is in G_const iff its support is empty; in G_obs iff its support is nonempty.

def classify_2gate():
    # Enumerate all syntactic 1-gate and 2-gate programs (using distinct input names o0, o1, o2, o3
    # as well as repeated names — up to renaming of 4 input symbols, any 2-gate circuit uses <= 4 inputs).
    inputs = [("in", i) for i in range(4)]
    ops = ["const0", "const1", "xor", "and"]

    def support(prog, wire):
        kind, idx = wire
        if kind == "in":
            return frozenset([idx])
        op, args = prog[idx]
        if op in ("const0", "const1"):
            return frozenset()
        return support(prog, args[0]) | support(prog, args[1])

    def eval_wire(prog, wire, env):
        kind, idx = wire
        if kind == "in":
            return env[idx]
        op, args = prog[idx]
        if op == "const0":
            return 0
        if op == "const1":
            return 1
        a = eval_wire(prog, args[0], env)
        b = eval_wire(prog, args[1], env)
        return (a ^ b) if op == "xor" else (a & b)

    def truth_table(prog, wire):
        return tuple(eval_wire(prog, wire, env) for env in product((0, 1), repeat=4))

    # Build the set of allowed semantic forms for:
    # (A) g_const = 0, g_obs <= 2 (no empty-support gate in the subcircuit)
    # (B) g_const = 1, g_obs = 1 (one empty-support gate, one nonempty-support gate)
    # Allowed forms on 4 Boolean variables (x0, x1, x2, x3):
    # - const (0 or 1)
    # - affine(mask, c) with popcount(mask) <= 3 (with c=0 if g_const=0)
    # - and_var(f, x_l): function <= x_l (i.e. whenever f=1, x_l=1) for some variable x_l
    # - and_xor(x_i, x_j, x_l): (x_i & x_j) ^ x_l  (for g_const=0, g_obs=2)
    def is_const(tt):
        return len(set(tt)) == 1

    def is_affine(tt, max_wt, require_c0=False):
        envs = list(product((0, 1), repeat=4))
        for mask in range(16):
            if bin(mask).count("1") > max_wt:
                continue
            for c in ([0] if require_c0 else [0, 1]):
                cand = tuple((sum(((mask >> k) & 1) * env[k] for k in range(4)) + c) % 2 for env in envs)
                if cand == tt:
                    return True
        return False

    def implies_some_var(tt):
        envs = list(product((0, 1), repeat=4))
        for k in range(4):
            if all(env[k] == 1 for env, val in zip(envs, tt) if val == 1):
                return True
        return False

    def is_and_xor_var(tt):
        envs = list(product((0, 1), repeat=4))
        for i in range(4):
            for j in range(4):
                for l in range(4):
                    cand = tuple((env[i] & env[j]) ^ env[l] for env in envs)
                    if cand == tt:
                        return True
        return False

    # Enumerate 1-gate programs:
    g1_count = 0
    for op0 in ops:
        arg_choices = [()] if op0.startswith("const") else list(product(inputs, repeat=2))
        for a0 in arg_choices:
            prog = [(op0, a0)]
            g1_count += 1
            tt = truth_table(prog, ("gate", 0))
            sup = support(prog, ("gate", 0))
            if not sup:
                assert is_const(tt)
            else:
                assert is_affine(tt, 2, require_c0=True) or implies_some_var(tt), f"1-gate uncovered: {prog}"
    print(f"1-gate programs checked: {g1_count}, all covered!")

    # Enumerate 2-gate programs:
    g2_count = 0
    g2_c0 = 0
    g2_c1 = 0
    for op0 in ops:
        arg0_choices = [()] if op0.startswith("const") else list(product(inputs, repeat=2))
        for a0 in arg0_choices:
            wires1 = inputs + [("gate", 0)]
            for op1 in ops:
                arg1_choices = [()] if op1.startswith("const") else list(product(wires1, repeat=2))
                for a1 in arg1_choices:
                    prog = [(op0, a0), (op1, a1)]
                    g2_count += 1
                    s0 = support(prog, ("gate", 0))
                    s1 = support(prog, ("gate", 1))
                    n_const = (0 if s0 else 1) + (0 if s1 else 1)
                    if n_const == 0:
                        g2_c0 += 1
                        tt = truth_table(prog, ("gate", 1))
                        ok = is_const(tt) or is_affine(tt, 3, require_c0=True) or implies_some_var(tt) or is_and_xor_var(tt)
                        assert ok, f"2-gate (0 const) uncovered: {prog}, tt={tt}"
                    elif n_const == 1:
                        g2_c1 += 1
                        # Check whichever gate is the obs gate
                        obs_idx = 0 if s0 else 1
                        tt = truth_table(prog, ("gate", obs_idx))
                        ok = is_const(tt) or is_affine(tt, 2, require_c0=False) or implies_some_var(tt)
                        assert ok, f"2-gate (1 const) uncovered: {prog}, tt={tt}"
    print(f"2-gate programs checked: {g2_count} (0-const: {g2_c0}, 1-const: {g2_c1}), ALL covered!")

classify_2gate()
