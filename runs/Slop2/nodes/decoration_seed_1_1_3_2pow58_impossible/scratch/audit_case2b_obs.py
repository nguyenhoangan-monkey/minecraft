#!/usr/bin/env python3
"""
1. Check pairwise surjectivity & triple XOR on W_bot and W_top.
2. Check ALL 152 Case 2b patterns against W_bot and W_top (and see what minimal obs property kills ALL of them!).
3. Check W_extra = {mix64(t) : t in 0..63} for the single-obs implication property:
   forall j != m, forall a, exists w in W_extra, w_j != w_m and o_a == 0 (and also o_a == 1)!
"""
from verify_dec import decorationSeed, mix64
from audit_case2b import need_obs_check, tt_anf

W_bot = [k for k in range(32)]
W_top = [0xffffffffffffffe0 | k for k in range(32)]
O_bot = [decorationSeed(w, 1, 1) for w in W_bot]
O_top = [decorationSeed(w, 1, 1) for w in W_top]

# Check pairwise surjectivity on W_bot!
missing_bot = []
for i in range(64):
    for j in range(i + 1, 64):
        vals = set((((o >> i) & 1), ((o >> j) & 1)) for o in O_bot)
        if len(vals) < 4:
            missing_bot.append((i, j, vals))
print(f"Pairs (o_i, o_j) missing a value on W_bot (32 seeds): {len(missing_bot)}")

# Check triple XOR on W_bot!
const_triples_bot = 0
for i in range(64):
    for j in range(i + 1, 64):
        for k in range(j + 1, 64):
            vals = set((((o >> i) ^ (o >> j) ^ (o >> k)) & 1) for o in O_bot)
            if len(vals) < 2:
                const_triples_bot += 1
print(f"Triples with o_i ^ o_j ^ o_k constant on W_bot (32 seeds): {const_triples_bot}")

# Check for each of the 152 Case 2b patterns (m, fb, ft):
# Does fb (or ft) forbid an entire 2-variable projection (i.e., killed by pairwise surjectivity on W_bot or W_top)?
def forbids_pair(m, mask):
    """Returns True if mask (on m <= 3 bits) contains a full fiber of some 1-bit or 2-bit projection."""
    if mask == 0:
        return False
    if m <= 2:
        return True  # any nonempty forbidden set on <= 2 vars is killed by pairwise surjectivity!
    # m == 3: check if for some bit b in {0,1,2} and some pattern p on the OTHER 2 bits,
    # BOTH (p with b=0) AND (p with b=1) are set in mask!
    for b in range(3):
        step = 1 << b
        for inp in range(8):
            if not (inp & step):
                if ((mask >> inp) & 1) and ((mask >> (inp | step)) & 1):
                    return True
    return False

def forbids_3xor(m, mask):
    """Returns True if mask forbids all even-parity or all odd-parity 3-bit patterns."""
    if m != 3:
        return False
    even = 0b10010110  # popcount even: 0(0),3(3),5(5),6(6) -> bits 0,3,5,6 -> 0x69
    odd  = 0b01101001  # wait: 0:even, 1:odd, 2:odd, 3:even, 4:odd, 5:even, 6:even, 7:odd
    even_m = (1<<0)|(1<<3)|(1<<5)|(1<<6)  # 0x69
    odd_m  = (1<<1)|(1<<2)|(1<<4)|(1<<7)  # 0x96
    return (mask & even_m) == even_m or (mask & odd_m) == odd_m

not_pair_or_3xor = []
for (m, fb, ft), info in sorted(need_obs_check.items()):
    if forbids_pair(m, fb) or forbids_pair(m, ft):
        continue
    if forbids_3xor(m, fb) or forbids_3xor(m, ft):
        continue
    not_pair_or_3xor.append(((m, fb, ft), info))

print(f"\nCase 2b patterns NOT killed by pairwise surjectivity OR triple-XOR on W_bot/W_top: {len(not_pair_or_3xor)}")
for (m, fb, ft), (f1, f2, used_u, types) in not_pair_or_3xor:
    print(f"  m={m}, fb=0x{fb:02x}, ft=0x{ft:02x}: f1=[{tt_anf(f1)}], f2=[{tt_anf(f2)}]")

# Check W_extra = [mix64(t) for t in range(64)] for:
# forall j != m in 0..63, forall a in 0..63, exists w in W_extra with (w_j != w_m) and (o_a == pol)
W_extra = [mix64(t) for t in range(64)]
O_extra = [decorationSeed(w, 1, 1) for w in W_extra]
wv = [0] * 64
ov = [0] * 64
for s, (w, o) in enumerate(zip(W_extra, O_extra)):
    for i in range(64):
        if (w >> i) & 1: wv[i] |= (1 << s)
        if (o >> i) & 1: ov[i] |= (1 << s)
M64 = (1 << 64) - 1

fails_extra = []
for j in range(5, 64):
    for m in range(5, 64):
        if j == m: continue
        diff = wv[j] ^ wv[m]
        for a in range(64):
            if (diff & ((~ov[a]) & M64)) == 0:
                fails_extra.append((j, m, a, 0))
            if (diff & ov[a]) == 0:
                fails_extra.append((j, m, a, 1))
print(f"\nW_extra (64 seeds) failures for (w_j != w_m => o_a = pol) [j!=m >= 5]: {len(fails_extra)}")
