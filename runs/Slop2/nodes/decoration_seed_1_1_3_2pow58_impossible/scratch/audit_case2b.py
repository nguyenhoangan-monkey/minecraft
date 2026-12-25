#!/usr/bin/env python3
"""
Exhaustive audit of Case 2b:
  M = 57, K = 2, |J_obs| = 5, k = 2 (so D = 58: EXACTLY ONE extra guess bit e,
  and all other 57 guess bits are w_m for m in J_dir subset {5..63}).
  3 gates g0, g1, g2; two of them are outputs out1 = w_{j1}, out2 = w_{j2} (j1 != j2 in {5..63}).

Let's enumerate ALL syntactic 3-gate programs with 1 extra bit e, up to 3 obs bits o0,o1,o2
and up to 3 world bits w0,w1,w2 (from J_dir), where BOTH outputs depend on e!

For each candidate (out1, out2), we test:
  1. Single-seed zero-obs kill:
     Can we pick (w_j1, w_j2, w0, w1, w2) in {0,1}^5 such that for ALL (o0,o1,o2) in {0,1}^3,
     NO e in {0,1} satisfies (out1 == w_j1 and out2 == w_j2)?
     (Wait: since j1, j2, m0, m1, m2 are distinct in {5..63}, ANY assignment to (w_j1, w_j2, w0, w1, w2)
     exists in u64! If for SOME assignment to (w_j1, w_j2, w0, w1, w2), NEITHER e=0 NOR e=1 works
     for ANY (o0, o1, o2), then it's killed with ZERO obs computation!)
  2. W_top + W_bot kill:
     On W_top (w_j1 = w_j2 = w0 = w1 = w2 = 1):
       compute valid_top(o0,o1,o2) = exists e in {0,1}, out1(o,1,e)==1 and out2(o,1,e)==1.
     On W_bot (w_j1 = w_j2 = w0 = w1 = w2 = 0):
       compute valid_bot(o0,o1,o2) = exists e in {0,1}, out1(o,0,e)==0 and out2(o,0,e)==0.
     Check if valid_top == 0xFF AND valid_bot == 0xFF!
  3. Also check what condition (out1, out2) imposes on ALL of u64 when eliminated over e!
"""
from itertools import product

# Variables: 0:e, 1:o0, 2:o1, 3:o2, 4:w0, 5:w1, 6:w2
#Wait: total input slots across 3 gates is at most 6, and since BOTH outputs use e,
# e is used at least once (if shared via g0) or twice, so at most 3 obs + 3 w? Actually at most 5 total!
# Let's track inputs dynamically to avoid combinatorial blowup!
# Better: represent a 3-gate program directly as a DAG with inputs labeled by type in {'e', 'o0', 'o1', 'o2', 'w0', 'w1', 'w2'}
# Actually wait: 3 gates, two are outputs. At most how many DISTINCT external inputs besides 'e'?
# - If (l1, l2) = (0, 1): g0 has 2 inputs (1 is e), g1 has 2 inputs (can use g0, e, or 1 other): at most 2 other inputs!
# - If (l1, l2) = (0, 2): g0 has 2 inputs (at least 1 is e -> <= 1 other). g1 has <= 2 inputs, g2 has <= 2 inputs (uses g1 if g1 matters -> <= 3 other total!).
# - If (l1, l2) = (1, 2): g0 has <= 2 inputs, g1 has <= 2 inputs, g2 has <= 2 inputs.
#   If g0 feeds into both g1 and g2: g0 has <= 2 (1 is e -> <= 1 other), g1 has <= 1 other, g2 has <= 1 other -> <= 3 other inputs!
#   If g0 does NOT feed into both: one of g1, g2 is 1-gate (uses e + <= 1 other), other is 2-gate (uses e + <= 2 other) -> <= 3 other inputs!
# WAIT A SECOND! IN EVERY CASE OF CASE 2b, AT MOST 3 OTHER INPUTS BESIDES `e` CAN APPEAR IN (out1, out2)!!
# Let's verify this! Wait: what if g0 has 2 non-e inputs (a, b), g1 = op(e, g0), g2 = op(e, c)?
# That has 3 other inputs (a, b, c) + e!
# What if g0 has 2 non-e inputs (a, b), g1 = op(e, c), g2 = op(e, d)? Then g0 is unused -> only 2 other inputs!
# What if g0 = op(a, b), g1 = op(e, g0) -> out1, g2 = op(g0, e) -> out2? Only 2 other inputs!
# What if g0 = op(a, b), g1 = op(g0, c) -> out1? Then out1 DOESN'T depend on e!
# YES!! AT MOST 3 OTHER INPUTS BESIDES `e`!!

# So our universe of inputs is JUST 4 variables: e, u0, u1, u2!!
# Each of u0, u1, u2 can later be assigned a type in {'o', 'w'} (obs bit or distinct world bit w_m in J_dir)!
# Even better: we can enumerate ALL pairs of functions (f1, f2) of (e, u0, u1, u2) computable by a 3-gate GF(2) circuit
# where BOTH f1 and f2 depend semantically on e (Wait: syntactically depend on e; if one doesn't semantically depend on e,
# then it equals a <=3-gate function of (u0, u1, u2) alone, ALREADY KILLED by Case 1 (M=58)!!)!

# Represent a function of (e, u0, u1, u2) as a 16-bit truth table!
E_TT = 0xAAAA
U_TT = [0xCCCC, 0xF0F0, 0xFF00]
BASE = [E_TT] + U_TT
C0, C1 = 0x0000, 0xFFFF

def depends_on_e(tt):
    return (tt & 0x5555) != ((tt >> 1) & 0x5555)

def gate_outputs(wires):
    res = {C0, C1}
    for i in range(len(wires)):
        for j in range(i, len(wires)):
            res.add(wires[i] ^ wires[j])
            res.add(wires[i] & wires[j])
    return res

# Collect all pairs (f1, f2) where f1, f2 are two gate outputs of a 3-gate circuit over BASE,
# and BOTH f1, f2 depend semantically on e, and f1 != f2!
pairs_3gate = set()
g0s = gate_outputs(BASE)
for g0 in g0s:
    w1 = BASE + [g0]
    g1s = gate_outputs(w1)
    for g1 in g1s:
        # Case (l1, l2) = (0, 1):
        if depends_on_e(g0) and depends_on_e(g1) and g0 != g1:
            pairs_3gate.add((min(g0, g1), max(g0, g1)))
        w2 = w1 + [g1]
        g2s = gate_outputs(w2)
        for g2 in g2s:
            # Case (0, 2):
            if depends_on_e(g0) and depends_on_e(g2) and g0 != g2:
                pairs_3gate.add((min(g0, g2), max(g0, g2)))
            # Case (1, 2):
            if depends_on_e(g1) and depends_on_e(g2) and g1 != g2:
                pairs_3gate.add((min(g1, g2), max(g1, g2)))

print(f"Total distinct pairs (f1, f2) of e-dependent outputs from a 3-gate circuit: {len(pairs_3gate)}")

# Now, for EACH pair (f1, f2) and EACH typing of (u0, u1, u2) into ('o', 'w'):
# Note: distinct 'w' variables represent distinct bits in J_dir (and distinct from j1, j2!).
# Wait: what if two 'u' slots are the SAME variable? Already included because f1, f2 can use a subset of u0, u1, u2!
# Wait: what if f1, f2 only uses (e, u0, u1, u2) and we test:
# TEST A (Zero-obs kill on u64):
#   Is there an assignment to (w_j1, w_j2) in {0,1}^2 and to all w-typed u_i in {0,1}
#   such that for ALL assignments to o-typed u_i, NO e in {0,1} gives (f1 == w_j1 and f2 == w_j2)?
# TEST B (W_top / W_bot kill):
#   On W_top: w_j1 = w_j2 = 1 and all w-typed u_i = 1. Does every assignment to o-typed u_i have an e in {0,1}?
#   On W_bot: w_j1 = w_j2 = 0 and all w-typed u_i = 0. Does every assignment to o-typed u_i have an e in {0,1}?
#   If NOT (i.e. some pattern of o-typed vars is forbidden on W_top OR on W_bot), record the forbidden mask!

def vars_of_tt(tt):
    used = []
    masks = [0x5555, 0x3333, 0x0F0F, 0x00FF]
    shifts = [1, 2, 4, 8]
    for i in range(4):
        if (tt & masks[i]) != ((tt >> shifts[i]) & masks[i]):
            used.append(i)
    return used

def eval_tt(tt, e, u0, u1, u2):
    idx = e | (u0 << 1) | (u1 << 2) | (u2 << 3)
    return (tt >> idx) & 1

def tt_anf(tt):
    c = [(tt >> i) & 1 for i in range(16)]
    for b in range(4):
        for i in range(16):
            if i & (1 << b):
                c[i] ^= c[i ^ (1 << b)]
    names = ['e', 'u0', 'u1', 'u2']
    terms = []
    for i in range(16):
        if c[i]:
            terms.append("1" if i == 0 else "".join(names[b] for b in range(4) if i & (1 << b)))
    return " ^ ".join(terms) if terms else "0"

survive_A_and_B = []
need_obs_check = {}  # (num_obs, forb_bot_mask, forb_top_mask) -> example

for f1, f2 in pairs_3gate:
    used_u = sorted(set(vars_of_tt(f1) + vars_of_tt(f2)) - {0})
    # Try all assignments of types in {'o', 'w'} to used_u
    for types in product(['o', 'w'], repeat=len(used_u)):
        o_vars = [u for u, t in zip(used_u, types) if t == 'o']
        w_vars = [u for u, t in zip(used_u, types) if t == 'w']

        # TEST A: zero-obs kill
        killed_A = False
        for wj1, wj2 in product([0, 1], repeat=2):
            for wvals in product([0, 1], repeat=len(w_vars)):
                # Check if for ALL ovals, NO e works
                all_o_fail = True
                for ovals in product([0, 1], repeat=len(o_vars)):
                    env = [0, 0, 0, 0]
                    for u, v in zip(w_vars, wvals): env[u] = v
                    for u, v in zip(o_vars, ovals): env[u] = v
                    if any(eval_tt(f1, e, env[1], env[2], env[3]) == wj1 and
                           eval_tt(f2, e, env[1], env[2], env[3]) == wj2 for e in (0, 1)):
                        all_o_fail = False
                        break
                if all_o_fail:
                    killed_A = True
                    break
            if killed_A:
                break
        if killed_A:
            continue

        # TEST B: W_bot (all w = 0, wj1=wj2=0) and W_top (all w = 1, wj1=wj2=1)
        m = len(o_vars)
        # forbidden masks: bit inp is 1 if pattern inp of o_vars has NO valid e!
        forb_bot = 0
        forb_top = 0
        for inp in range(1 << m):
            env_b = [0, 0, 0, 0]
            env_t = [0, 0, 0, 0]
            for u in w_vars:
                env_b[u] = 0
                env_t[u] = 1
            for idx, u in enumerate(o_vars):
                bit = (inp >> idx) & 1
                env_b[u] = bit
                env_t[u] = bit
            ok_b = any(eval_tt(f1, e, env_b[1], env_b[2], env_b[3]) == 0 and
                       eval_tt(f2, e, env_b[1], env_b[2], env_b[3]) == 0 for e in (0, 1))
            ok_t = any(eval_tt(f1, e, env_t[1], env_t[2], env_t[3]) == 1 and
                       eval_tt(f2, e, env_t[1], env_t[2], env_t[3]) == 1 for e in (0, 1))
            if not ok_b:
                forb_bot |= (1 << inp)
            if not ok_t:
                forb_top |= (1 << inp)

        if forb_bot == 0 and forb_top == 0:
            survive_A_and_B.append((f1, f2, used_u, types))
        else:
            key = (m, forb_bot, forb_top)
            if key not in need_obs_check:
                need_obs_check[key] = (f1, f2, used_u, types)

print(f"\nCase 2b pairs surviving BOTH Test A (zero-obs) AND Test B (W_top & W_bot): {len(survive_A_and_B)}")
for f1, f2, used_u, types in survive_A_and_B[:20]:
    tmap = dict(zip(used_u, types))
    print(f"  f1 = [{tt_anf(f1)}], f2 = [{tt_anf(f2)}], types={tmap}")

print(f"\nCase 2b distinct (num_obs, forb_bot, forb_top) patterns needing obs check: {len(need_obs_check)}")
for (m, fb, ft), (f1, f2, used_u, types) in sorted(need_obs_check.items()):
    nb = bin(fb).count('1')
    nt = bin(ft).count('1')
    if m == 3 or (nb + nt <= 1):
        print(f"  m={m}, forb_bot={nb}/{1<<m} (0x{fb:x}), forb_top={nt}/{1<<m} (0x{ft:x}) : f1=[{tt_anf(f1)}], f2=[{tt_anf(f2)}], types={dict(zip(used_u, types))}")
