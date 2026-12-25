# Evidence for the card58_regimeA_impossible blueprint.
# 1. Leaves of card58A_close: abstract bit facts + real obsTable (decorationObs 1 0).
# 2. Brute-force check of mixed_gate_wire_split on a toy wire model.
# 3. Brute-force check of guess_inputs_cover (i),(ii) for small D.
# 4. The used relation o_i = w_4 is refuted on the table (card57_obs_eq_highBits part 1, p = 4).
import re, itertools
src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
blk = src.split('def obsTable')[1].split(']')[0]
T = [int(h, 16) for h in re.findall(r'0x([0-9a-f]+)#64', blk)]
assert len(T) == 64
M = (1 << 64) - 1
def seed64(r): return r if r < 32 else M ^ (r - 32)
obs = {seed64(r): T[r] for r in range(64)}
bit = lambda x, k: (x >> k) & 1
twoPow = lambda a: 1 << a

# ---- 1. close-lemma leaves -------------------------------------------------
# (and) at w = twoPow b: w_b = 1, w_m = 0 for every b != m.
and_ok = all(bit(twoPow(b), b) == 1 and bit(twoPow(b), m) == 0
             for b in range(5, 64) for m in range(5, 64) if b != m)
# (xor, Y = w_4) at w = twoPow b: lhs 1, rhs w_4 ^ w_m = 0.
xor_w4_ok = all(bit(twoPow(b), b) == 1 and (bit(twoPow(b), 4) ^ bit(twoPow(b), m)) == 0
                for b in range(5, 64) for m in range(5, 64) if b != m)
# (xor, Y = o_i) on B0[:16]: bits >= 4 of r < 16 vanish, so o_i would be 0 on all of B0[:16];
# not_zero_B0_16 says some r gives o_i = 1.  Check both facts on the real table.
bf1 = all(bit(r, k) == 0 for r in range(16) for k in range(4, 64))
nz16 = all(any(bit(obs[r], i) == 1 for r in range(16)) for i in range(64))
# Directly: no (i, b, m) with b != m >= 5 has o_i(w) == w_b ^ w_m on all of B0[:16]:
direct = not any(all(bit(obs[r], i) == (bit(r, b) ^ bit(r, m)) for r in range(16))
                 for i in range(64) for b in (5, 6) for m in (5, 6) if b != m)
print('close: and', and_ok, 'xor_w4', xor_w4_ok, 'BF1', bf1, 'not_zero_B0_16', nz16, 'direct', direct)

# ---- 4. o_i = w_4 refuted on B0 (r < 32) -------------------------------
ne_w4 = all(any(bit(obs[r], i) != bit(r, 4) for r in range(32)) for i in range(64))
print('o_i != w_4 somewhere on B0 for every i:', ne_w4)

# ---- 2. mixed_gate_wire_split toy model ---------------------------------
# Toy: D = 2 guess inputs (indices 64,65), obs inputs 0..2 (stand-ins), gates with arbitrary
# supports drawn from small subsets.  A wire is ('in', idx) or ('g', supp, usesGuessForbidden).
obs_idx = [0, 1, 63]
guess_idx = [64, 65]
inputs = [('in', i, frozenset([i])) for i in obs_idx + guess_idx]
supps = [frozenset(s) for n in range(0, 3) for s in itertools.combinations(obs_idx + guess_idx, n)]
gates = [('g', None, s) for s in supps]
wires = inputs + gates
def uses_obs(s): return any(i < 64 for i in s)
def uses_guess(s): return any(i >= 64 for i in s)
viol = 0; cases = 0
for v in wires:
    for vp in wires:
        # hypotheses hv, hv': gate wires do not use guess
        if v[0] == 'g' and uses_guess(v[2]): continue
        if vp[0] == 'g' and uses_guess(vp[2]): continue
        U = v[2] | vp[2]
        if not (uses_obs(U) and uses_guess(U)): continue
        cases += 1
        def side(x, y):
            return (x[0] == 'in' and x[1] >= 64) and (
                (y[0] == 'in' and y[1] < 64) or (y[0] == 'g' and uses_obs(y[2])))
        if not (side(v, vp) or side(vp, v)): viol += 1
print('mixed_gate_wire_split toy: cases', cases, 'violations', viol)

# ---- 3. guess_inputs_cover brute force -----------------------------------
bad = 0; tot = 0
for D in range(0, 4):
    # outputs restricted to T: an injective assignment T -> guess inputs {0..D-1}
    for tsize in range(0, D + 1):
        for assign in itertools.permutations(range(D), tsize):
            tot += 1
            cov = set(assign)
            if tsize == D and cov != set(range(D)): bad += 1
            if tsize + 1 == D:
                if not any(all(j in cov for j in range(D) if j != j0) for j0 in range(D)): bad += 1
print('guess_inputs_cover brute force: instances', tot, 'bad', bad)
