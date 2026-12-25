# BF2: for r < 16 and 4 <= k < 64, bit k of r is 0.
fails = [(r, k) for r in range(16) for k in range(4, 64) if (r >> k) & 1]
print("BF2 failures:", len(fails), "cases:", 16 * 60)

# Boundary: k = 3 is NOT covered (shows 4 <= p is needed).
print("bit 3 of r<16 nonzero for r in", [r for r in range(16) if (r >> 3) & 1])

# Real obs table (decorationObs 1 0 at seed64 r, r < 16 -> seed64 r = ofNat r):
import re, pathlib
src = pathlib.Path(__file__).resolve().parents[5] / "Minecraft" / "Slop.lean"
txt = src.read_text()
block = txt[txt.index("def obsTable"):txt.index("def dualRows")]
vals = [int(h, 16) for h in re.findall(r"0x([0-9a-f]+)#64", block)]
assert len(vals) == 64
# not_zero_B0_16 on the real table: every bit i is 1 for some r < 16
missing = [i for i in range(64) if not any((vals[r] >> i) & 1 for r in range(16))]
print("not_zero_B0_16 violations on real table:", missing)
# Direct check of the target on B0[:16]: o_i(r) = r_p (=0) for all r<16 fails for every i
bad1 = [(i, p) for i in range(64) for p in range(4, 64)
        if all(((vals[r] >> i) & 1) == ((r >> p) & 1) for r in range(16))]
bad2 = [(i, p, q) for i in range(64) for p in range(4, 64) for q in range(4, 64) if p != q
        and all(((vals[r] >> i) & 1) == (((r >> p) ^ (r >> q)) & 1) for r in range(16))]
print("part1 identities surviving on r<16:", len(bad1), " part2:", len(bad2))
