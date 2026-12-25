#!/usr/bin/env python3
"""
Exhaustive algebraic audit of:
  - Case 2a: M=57, K=2, |J_obs|=5, k=1 (one mixed output of <= 2 gates, inputs: obs, w_m, dead e_i)
  - Case 2b: M=57, K=2, |J_obs|=5, k=2 (two outputs of a 3-gate circuit, inputs: obs, w_m, ONE e_1)
  - Case 4:  M=56, K=3, |J_obs|=5, k in {1,2,3,4} (three outputs = ALL 3 gates)
"""
from itertools import product

# ==============================================================================
# PART 1: Case 2a (M=57, K=2, |J_obs|=5, k=1)
# Look at a single mixed output j_mix computed by <= 2 gates (g0, g1=out),
# where inputs are chosen from:
#   - obs bits: o0, o1, o2 (at most 3)
#   - known world bits w_m (m in {5..63} \ {j_mix}): w0, w1 (at most 2)
#   - dead extra guess bits e_i (forced to 0 on W_top!): e0, e1 (at most 2)
#Wait: a 2-gate circuit has at most 3 inputs total!
# Let's enumerate ALL 2-gate circuits with 3 input slots, each slot typed in {o0, o1, o2, w0, w1, e0, e1}!
# ==============================================================================

# Represent a function of (o0, o1, o2, w0, w1, e0, e1) as a truth table on 7 vars (128 bits).
# Actually let's use variables:
#   0: o0, 1: o1, 2: o2, 3: w0, 4: w1, 5: e0, 6: e1
NV = 7
NROWS = 1 << NV
VAR = [0] * NV
for row in range(NROWS):
    for i in range(NV):
        if (row >> i) & 1:
            VAR[i] |= (1 << row)
C0 = 0
C1 = (1 << NROWS) - 1

def wire_has_obs(tt_idx, inputs_used):
    return any(i in (0, 1, 2) for i in inputs_used)

def wire_has_guess(inputs_used):
    return any(i in (3, 4, 5, 6) for i in inputs_used)

# Wait: let's work syntactically on 2-gate expressions for Case 2a!
# Gate 0: op0(a, b) where a, b in {o0, o1, o2, w0, w1, e0, e1} (or const)
# Gate 1 (output = w_{j_mix}): op1(c, d) where c, d in {o0, o1, o2, w0, w1, e0, e1, g0}
# (Also covers 1-gate output: just ignore g0!)
# Constraint on Gate 1:
#   - Syntactically has at least one obs wire (mixed!) and at least one guess wire.
#   - On W_top: w0 = w1 = 1, e0 = e1 = 0, and output MUST be 1 for ALL (o0, o1, o2)?
#     WAIT: on W_top, (o0, o1, o2) takes values from O_top.
#     When is output = 1 on W_top ALREADY killed by:
#       - no single o_a constant on W_top
#       - every pair (o_a, o_b) hits all 4 values on W_top
#       - no triple o_a ^ o_b ^ o_c constant on W_top
#     Let's compute the 8-bit truth table of out(o0, o1, o2) when w0=w1=1, e0=e1=0!
#     If that 8-bit truth table is NOT identically 1 (0xFF), then it forbids at least one pattern of (o0, o1, o2) on W_top!
#     WAIT: what if it IS identically 1 (0xFF) on W_top?! Let's print EVERY syntactic 2-gate formula whose W_top restriction is 0xFF!

NAMES = ['o0', 'o1', 'o2', 'w0', 'w1', 'e0', 'e1']

def eval_on_wtop(expr):
    """Evaluate expr with w0=w1=1, e0=e1=0 as an 8-bit truth table over (o0, o1, o2)."""
    tt = 0
    for inp in range(8):
        env = [(inp >> 0) & 1, (inp >> 1) & 1, (inp >> 2) & 1, 1, 1, 0, 0]
        val = eval_expr(expr, env)
        if val:
            tt |= (1 << inp)
    return tt

def eval_expr(expr, env):
    tag = expr[0]
    if tag == 'v':
        return env[expr[1]]
    elif tag == 'c':
        return expr[1]
    elif tag == 'xor':
        return eval_expr(expr[1], env) ^ eval_expr(expr[2], env)
    elif tag == 'and':
        return eval_expr(expr[1], env) & eval_expr(expr[2], env)

def expr_vars(expr):
    tag = expr[0]
    if tag == 'v':
        return {expr[1]}
    elif tag == 'c':
        return set()
    else:
        return expr_vars(expr[1]) | expr_vars(expr[2])

def expr_str(expr):
    tag = expr[0]
    if tag == 'v':
        return NAMES[expr[1]]
    elif tag == 'c':
        return str(expr[1])
    elif tag == 'xor':
        return f"({expr_str(expr[1])} ^ {expr_str(expr[2])})"
    elif tag == 'and':
        return f"({expr_str(expr[1])} & {expr_str(expr[2])})"

# Generate all 0-gate wires (use canonical subset to avoid explosion: o0, o1, w0, w1, e0, e1; o2 only needed if 3 obs)
base = [('v', i) for i in range(7)]
# Gate 0 candidates (up to symmetry, use a subset of vars: first obs is o0, etc.)
g0_list = [('c', 0), ('c', 1)]
for i in range(7):
    for j in range(i, 7):
        g0_list.append(('xor', ('v', i), ('v', j)))
        g0_list.append(('and', ('v', i), ('v', j)))

# Gate 1 = op1(g0, x) or op1(x, y) — wait: for 1-gate output, g0 itself!
# Let's check ALL 1-gate and 2-gate mixed expressions!
wtop_all1_exprs = []
wtop_forbid_few = []

seen_semantic = set()
def semantic_sig(expr):
    sig = 0
    for row in range(128):
        env = [(row >> i) & 1 for i in range(7)]
        if eval_expr(expr, env):
            sig |= (1 << row)
    return sig

# Check 1-gate and 2-gate mixed expressions
candidates = []
for g0 in g0_list:
    candidates.append(g0)
    for x in base + [g0]:
        for op in ('xor', 'and'):
            candidates.append((op, g0, x))

for expr in candidates:
    vs = expr_vars(expr)
    has_o = any(v in (0, 1, 2) for v in vs)
    has_g = any(v in (3, 4, 5, 6) for v in vs)
    if not (has_o and has_g):
        continue
    # Canonical check: only keep if obs vars are a prefix of {0,1,2}, w vars prefix of {3,4}, e vars prefix of {5,6}
    o_vs = sorted(v for v in vs if v in (0, 1, 2))
    w_vs = sorted(v for v in vs if v in (3, 4))
    e_vs = sorted(v for v in vs if v in (5, 6))
    if o_vs != list(range(len(o_vs))):
        continue
    if w_vs != [3 + i for i in range(len(w_vs))]:
        continue
    if e_vs != [5 + i for i in range(len(e_vs))]:
        continue
    sig = semantic_sig(expr)
    if sig in seen_semantic:
        continue
    seen_semantic.add(sig)
    tt_top = eval_on_wtop(expr)
    if tt_top == 0xFF:
        wtop_all1_exprs.append(expr)
    else:
        # Count how many of the 2^|o_vs| patterns are forbidden on W_top
        m = len(o_vs)
        forb = sum(1 for inp in range(1 << m) if not ((tt_top >> inp) & 1))
        if m == 3 and forb == 1:
            wtop_forbid_few.append((expr, tt_top))

print(f"=== CASE 2a: 2-gate mixed expressions that are IDENTICALLY 1 on W_top ({len(wtop_all1_exprs)}) ===")
for e in wtop_all1_exprs:
    # Check what this expression forces on ALL of u64!
    # Does setting o0=0 (or o0=1) make it independent of e0, e1?
    print(f"  {expr_str(e)}")

print(f"\n=== CASE 2a: 2-gate mixed expressions on 3 obs vars forbidding only 1/8 on W_top ({len(wtop_forbid_few)}) ===")
for e, tt in wtop_forbid_few:
    print(f"  {expr_str(e)}  (tt_top=0x{tt:02x})")
