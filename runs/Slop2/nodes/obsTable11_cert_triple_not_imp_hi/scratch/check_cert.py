"""Independent check of obsTable11_cert_triple_not_imp_hi.

Parses obsTable11 from the parent's live proof_scaffold.lean and evaluates
orMaskList11 (fun r x => x_c ^^ x_d ^^ [32<=r]) (fun _ x => ~~~x) 0 table
for every c, d in 0..63, exactly as the Lean definition does.
"""
import re, sys

SCAF = "/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/decorationObs_1_1_props/proof_scaffold.lean"
src = open(SCAF).read()
m = re.search(r"def obsTable11 : Vector u64 64 := #v\[(.*?)\]", src, re.S)
T = [int(h, 16) for h in re.findall(r"0x([0-9a-f]+)#64", m.group(1))]
assert len(T) == 64, len(T)
M = (1 << 64) - 1

def bit(x, i):
    return (x >> i) & 1

def ormask(c, d):
    acc = 0
    for r, x in enumerate(T):
        if bit(x, c) ^ bit(x, d) ^ (1 if r >= 32 else 0):
            acc |= (~x) & M
    return acc

fails = []
minrows = 64
for c in range(64):
    for d in range(64):
        v = ormask(c, d)
        if v != M:
            fails.append((c, d, hex(v)))
        # how many rows are selected
        sel = sum(1 for r, x in enumerate(T) if bit(x, c) ^ bit(x, d) ^ (r >= 32))
        minrows = min(minrows, sel)
print("table[0] =", hex(T[0]), "table[63] =", hex(T[63]))
print("failures:", len(fails), fails[:5])
print("min selected rows over (c,d):", minrows)
# diagonal c = d: predicate reduces to [32<=r]; selected rows are 32..63
v = ormask(5, 5)
print("c=d=5 ->", hex(v))
# Worst-case slack: for each (c,d,i), number of witness rows
worst = 64
for c in range(64):
    for d in range(64):
        rows = [x for r, x in enumerate(T) if bit(x, c) ^ bit(x, d) ^ (r >= 32)]
        for i in range(64):
            w = sum(1 for x in rows if bit(x, i) == 0)
            worst = min(worst, w)
print("min number of witness rows over all (c,d,i):", worst)
# example witness for (c,d,i) = (0,1,2)
for r, x in enumerate(T):
    if bit(x, 0) ^ bit(x, 1) ^ (r >= 32) and bit(x, 2) == 0:
        print("witness (0,1,2): r =", r, hex(x)); break
sys.exit(1 if fails else 0)
