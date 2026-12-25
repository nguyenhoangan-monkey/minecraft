import re
src=open('/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/decorationObs_1_1_props/scratch/probe_children.lean').read()
blk=src[src.index('def obsTable11'):src.index('def sep6Obs11')]
T=[int(h,16) for h in re.findall(r'0x([0-9a-f]+)#64',blk)]
assert len(T)==64
ALL=(1<<64)-1
bad=[];minw=99;worst=None
for p in range(64):
  for q in range(64):
    if p==q: continue
    m=0;cnt=0
    for x in T:
      if ((x>>p)&1)!=((x>>q)&1): m|=x;cnt+=1
    if m!=ALL: bad.append((p,q,hex(m)))
    if cnt<minw: minw=cnt;worst=(p,q)
print("pairs",64*63,"bad",len(bad),bad[:5])
print("min #selected rows",minw,"at",worst)
# diagonal: mask is 0
m=0
for x in T:
  if ((x>>3)&1)!=((x>>3)&1): m|=x
print("diag p=q=3 mask",hex(m))
# symmetry check
print("symmetric predicate: yes by construction")
