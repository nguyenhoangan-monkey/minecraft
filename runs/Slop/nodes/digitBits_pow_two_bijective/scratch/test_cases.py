import itertools, math
def clog2(r):
    # Nat.clog 2 r : least k with r <= 2^k (clog 2 0 = clog 2 1 = 0)
    k=0
    while 2**k < r: k+=1
    return k
def width(rs): return sum(clog2(r) for r in rs)
def prod(rs): return math.prod(rs)
def bits(rs,g):
    if not rs: return ()
    r,t=rs[0],rs[1:]; P=prod(t)
    return tuple(((g//P)>>i)&1 for i in range(clog2(r)))+bits(t,g%P)
ok=0
for L in range(0,4):
    for es in itertools.product(range(0,4),repeat=L):
        rs=[2**e for e in es]; M=sum(es)
        assert width(rs)==M
        imgs={bits(rs,g) for g in range(prod(rs))}
        assert len(imgs)==2**M and all(len(b)==M for b in imgs)
        ok+=1
print("power-of-two lists checked:",ok)
# falsification: non power of two products never equal 2^M; check one non-pow factor e.g. [3] not bijective
for rs in ([3],[6],[2,3],[1,4],[1,1,2]):
    P=prod(rs);W=width(rs);imgs={bits(rs,g) for g in range(P)}
    print(rs,"prod",P,"width",W,"image",len(imgs),"2^W",2**W)
