# Verify obsTable11_cert_triple_and_sep6 by brute force, parsing the tables from the parent scaffold.
import re, sys
src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/decorationObs_1_1_props/proof_scaffold.lean').read()
def table(name):
    m = re.search(r'def '+name+r' : Vector u64 (\d+) := #v\[(.*?)\]', src, re.S)
    n = int(m.group(1)); vals = [int(h,16) for h in re.findall(r'0x([0-9a-fA-F]+)#64', m.group(2))]
    assert len(vals) == n, (name, len(vals), n); return vals
T = table('obsTable11'); S = table('sep6Obs11')
M = (1<<64)-1
def ormask(rows, i, p):
    acc = 0
    for x in rows:
        if (x>>i)&1 and (x>>p)&1: acc |= x
    return acc
bad = []; nonzero6 = 0
for i in range(64):
    for p in range(64):
        m6 = ormask(S,i,p); m64 = ormask(T,i,p)
        if m6: nonzero6 += 1
        if m6 & (~m64 & M): bad.append((i,p,hex(m6 & ~m64 & M)))
print('pairs', 64*64, 'nonzero sep6 masks', nonzero6, 'failures', len(bad), bad[:5])
# Hand-checkable instance
i,p = 0,6
print('i=0,p=6: m6 =', hex(ormask(S,i,p)), 'm64 =', hex(ormask(T,i,p)))
