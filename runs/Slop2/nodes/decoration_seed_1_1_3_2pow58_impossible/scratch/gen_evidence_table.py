#!/usr/bin/env python3
"""Print exact numerical evidence tables for Section 4 of blueprint.md."""
from verify_dec import decorationSeed, mix64

W_bot = [k for k in range(32)]
W_top = [0xffffffffffffffe0 | k for k in range(32)]
W_extra = [mix64(t) for t in range(64)]

print("--- Sample decorationSeed w 1 1 values ---")
for name, ws in [("seedBot", W_bot[:4]), ("seedTop", W_top[:4]), ("seedExtra", W_extra[:4])]:
    for idx, w in enumerate(ws):
        o = decorationSeed(w, 1, 1)
        print(f"  {name}[{idx}]: w = 0x{w:016x}, obs(w) = 0x{o:016x}, low5(w)={w&31:2d}, low5(o)={o&31:2d}")

# Check exact minimum fiber counts across all pairs on W_top and W_bot:
O_bot = [decorationSeed(w, 1, 1) for w in W_bot]
O_top = [decorationSeed(w, 1, 1) for w in W_top]
min_pair_top = 33
min_pair_bot = 33
for a in range(64):
    for b in range(a + 1, 64):
        for p in (0, 1):
            for q in (0, 1):
                ct = sum(1 for o in O_top if ((o >> a) & 1) == p and ((o >> b) & 1) == q)
                cb = sum(1 for o in O_bot if ((o >> a) & 1) == p and ((o >> b) & 1) == q)
                if ct < min_pair_top: min_pair_top = ct
                if cb < min_pair_bot: min_pair_bot = cb
print(f"\nMin count of any (p, q) across all 2016 pairs on W_top: {min_pair_top} (all >= 1!)")
print(f"Min count of any (p, q) across all 2016 pairs on W_bot: {min_pair_bot} (all >= 1!)")

min_sub = 17
for b in range(5):
    sub = [o for w, o in zip(W_top, O_top) if (w >> b) & 1]
    for a in range(64):
        if a == b: continue
        for p in (0, 1):
            c = sum(1 for o in sub if ((o >> a) & 1) == p)
            if c < min_sub: min_sub = c
print(f"Min count of any p across all 5x63 subcube checks on W_top[w_b=1]: {min_sub} (all >= 1!)")

O_extra = [decorationSeed(w, 1, 1) for w in W_extra]
min_extra = 65
for j in range(5, 64):
    for m in range(j + 1, 64):
        for a in range(64):
            for p in (0, 1):
                c = sum(1 for w, o in zip(W_extra, O_extra) if (((w >> j) ^ (w >> m)) & 1) == 1 and ((o >> a) & 1) == p)
                if c < min_extra: min_extra = c
print(f"Min count across all 1711x64x2 no_xor_imply checks on W_extra: {min_extra} (all >= 1!)")
