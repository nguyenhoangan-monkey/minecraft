# Sanity checks for the card57 blueprint, using obsTable from Minecraft/Slop.lean.
import re, itertools
src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
blk = src.split('def obsTable')[1].split(']')[0]
T = [int(h,16) for h in re.findall(r'0x([0-9a-f]+)#64', blk)]
assert len(T) == 64
M = (1<<64)-1
def seed64(r): return r if r < 32 else M ^ (r-32)
obs = {seed64(r): T[r] for r in range(64)}
bit = lambda x,k: (x>>k)&1
B0 = [r for r in range(32)]; B0_16 = list(range(16)); B1_16 = [M ^ r for r in range(16)]
# bit facts
assert all(bit(r,k)==0 for r in range(32) for k in range(5,64))
assert all(bit(r,k)==0 for r in range(16) for k in range(4,64))
assert all(bit(M^r,k)==1 for r in range(16) for k in range(4,64))
assert all(bit(seed64(r),k)==(1 if r>=32 else 0) for r in range(64) for k in range(5,64))
# s1: forall i, x>=4: exists w in B1_16 with o_i(w)=0 (so o_i && Y = w_x fails)
s1 = all(any(bit(obs[w],i)==0 for w in B1_16) for i in range(64))
# s2 single: forall i, p>=4: exists w in B0 with o_i(w) != w_p
s2a = all(any(bit(obs[r],i)!=bit(r,p) for r in B0) for i in range(64) for p in range(4,64))
# s2 pair: forall i, p!=q >=4: exists w in B0 with o_i != w_p ^ w_q
s2b = all(any(bit(obs[r],i)!=(bit(r,p)^bit(r,q)) for r in B0) for i in range(64) for p in range(4,64) for q in (4,5) if p!=q)
# (q in {4,5} suffices: on B0 all bits >=5 coincide)
# s3: forall i0,i1, a!=b>=4: exists seed in seed64 with o_i0^o_i1 != w_a^w_b
s3 = True
for i0 in range(64):
  for i1 in range(64):
    for (a,b) in [(5,6),(4,5)]:
      if not any((bit(obs[seed64(r)],i0)^bit(obs[seed64(r)],i1)) != (bit(seed64(r),a)^bit(seed64(r),b)) for r in range(64)):
        # i0 == i1 handled by twoPow a, not by seed64
        if i0 != i1: s3 = False; print('s3 fail', i0, i1, a, b)
print('s1', s1, 's2a', s2a, 's2b', s2b, 's3', s3)
# Case-B illustration: forcing u_alpha0 = 0 on B1_16 would need o_i0 = 1 on all of B1_16
print('max #B1_16 seeds with o_i = 1 over i:', max(sum(bit(obs[w],i) for w in B1_16) for i in range(64)))
print('min #B0_16 seeds with o_i = 1 over i:', min(sum(bit(obs[r],i) for r in B0_16) for i in range(64)))
