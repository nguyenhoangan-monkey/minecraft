#!/usr/bin/env python3
"""
Test ALL 65 surviving (Phi0, Phi1) pairs on W_64 = W_bot U W_top for decorationSeed · 1 1!
"""
from verify_dec import decorationSeed
from check_m58 import surviving_pairs

W_bot = [k for k in range(32)]
W_top = [0xffffffffffffffe0 | k for k in range(32)]
W_64 = W_bot + W_top
O_64 = [decorationSeed(w, 1, 1) for w in W_64]

v_bot = [0] * 64
v_top = [0] * 64
for s in range(32):
    for i in range(64):
        if (O_64[s] >> i) & 1:
            v_bot[i] |= (1 << s)
        if (O_64[32 + s] >> i) & 1:
            v_top[i] |= (1 << s)
M32 = (1 << 32) - 1

def eval_tt_on_vecs(k, tt, vecs):
    """Evaluate k-var truth table tt on list of k 32-bit vectors, returning 32-bit mask."""
    out = 0
    for inp in range(1 << k):
        if (tt >> inp) & 1:
            term = M32
            for b in range(k):
                term &= vecs[b] if ((inp >> b) & 1) else (~vecs[b] & M32)
            out |= term
    return out

# Check arity 0, 1, 2, 3 exhaustively! (For arity 4, only r=0, we already know how to check!)
for (m, p0, p1), (r, s0, s1) in sorted(surviving_pairs.items()):
    if m == 4:
        continue
    hits = []
    if m == 0:
        if eval_tt_on_vecs(0, p0, []) == 0 and eval_tt_on_vecs(0, p1, []) == M32:
            hits.append(())
    elif m == 1:
        for a in range(64):
            if eval_tt_on_vecs(1, p0, [v_bot[a]]) == 0 and eval_tt_on_vecs(1, p1, [v_top[a]]) == M32:
                hits.append((a,))
    elif m == 2:
        for a in range(64):
            for b in range(64):
                if a == b:
                    continue
                if eval_tt_on_vecs(2, p0, [v_bot[a], v_bot[b]]) == 0 and eval_tt_on_vecs(2, p1, [v_top[a], v_top[b]]) == M32:
                    hits.append((a, b))
    elif m == 3:
        # Optimize: check p0 on v_bot first (skip quickly!)
        for a in range(64):
            va_b, va_t = v_bot[a], v_top[a]
            for b in range(64):
                if b == a:
                    continue
                vb_b, vb_t = v_bot[b], v_top[b]
                for c in range(64):
                    if c == a or c == b:
                        continue
                    if eval_tt_on_vecs(3, p0, [va_b, vb_b, v_bot[c]]) == 0:
                        if eval_tt_on_vecs(3, p1, [va_t, vb_t, v_top[c]]) == M32:
                            hits.append((a, b, c))
                            if len(hits) >= 5:
                                break
                if len(hits) >= 5:
                    break
            if len(hits) >= 5:
                break
    if hits:
        print(f"HIT! arity={m} (r={r}): Phi0=[{s0}], Phi1=[{s1}] -> {hits[:5]}")
print("Done checking all arity <= 3 surviving pairs on W_64!")
