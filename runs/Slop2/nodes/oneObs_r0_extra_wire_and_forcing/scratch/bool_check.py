from itertools import product
bb=lambda x,a,b:(a^b) if x else (a and b)
# 2.3: isXor0=false, wa=true, Y=false impossible
assert all(not(True==bb(False,d,False)) for d in (False,True))
# solve: wa = d^Y  ->  d = wa^Y
assert all((d==(wa^Y)) for d,Y in product((0,1),repeat=2) for wa in [d^Y])
# boolBin x false false = false
assert all(bb(x,False,False)==False for x in (False,True))
# boolBin false true true = true ; boolBin true false true = true ; p=q xor = false
assert bb(False,True,True) and bb(True,False,True) and all(bb(True,t,t)==False for t in (0,1))
# Y = wa ^ wm with both false -> false; wa=1,wm=0 -> true
assert (False^False)==False and (True^False)==True
print("all Bool identities OK")
# bit facts: r<32, k>=5
for r in range(32):
  for k in range(5,64):
    assert (r>>k)&1==0 and (((2**64-1)^r)>>k)&1==1
for a in range(64):
  for m in range(64):
    assert ((1<<a)>>m)&1 == (1 if a==m else 0)
print("bit facts OK")
