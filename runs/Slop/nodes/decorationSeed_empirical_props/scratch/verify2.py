import itertools
ok = True
for A,B,C,D,E,c1,chi,h in itertools.product([0,1], repeat=8):
    hyp1 = (A ^ (c1 & B) ^ (chi & C)) == 0
    hyp2 = (E ^ c1 ^ (chi & h)) == 0
    goal = ((A ^ (D & E)) ^ (c1 & (B ^ (D & 1))) ^ (chi & (C ^ (D & h)))) == 0
    if hyp1 and hyp2 and not goal: ok = False
print("step tautology:", ok)
u62 = 0x213b40f2cde1868a; u65 = 0xfdfbb20107d94f3c
b = lambda x,i: (x>>i)&1
for (m62, chi, idx) in [(1,0,[1,3,7,9,10,15,16]),(0,1,[2,3,4,5,8,9,10]),(1,1,[1,2,4,5,7,8,11])]:
    print(m62, chi, all(((m62 & b(u62,t)) ^ (chi & b(u65,t))) == 1 for t in idx), all(t < 62 for t in idx))
# forced masks & exact weights per case
for m62, chi in [(1,0),(0,1),(1,1)]:
    mask = 0
    for j in range(62):
        if (m62 & b(u62,j)) ^ (chi & b(u65,j)): mask |= 1<<j
    if m62: mask |= 1<<62
    if (m62 & b(u62,62)) ^ (chi & b(u65,62)): mask |= 1<<63
    c1 = (m62 & b(u62,63)) ^ (chi & b(u65,63))
    print("case", m62, chi, "weight", bin(mask).count("1") + c1 + chi)
