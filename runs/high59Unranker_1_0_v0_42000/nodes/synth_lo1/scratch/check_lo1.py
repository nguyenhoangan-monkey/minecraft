import random
kMix1=0xbf58476d1ce4e5b9; kMix2=0x94d049bb133111eb
M=lambda w:(1<<w)-1
def ext(x,s,l): return (x>>s)&M(l)
def shiftSum(w,p0,ps):
    acc=(1<<p0)&M(w) if p0<w else 0
    for p in ps: acc=(acc+((1<<p)&M(w) if p<w else 0))&M(w)
    return acc
def cost(w,ps): return sum(5*max(w-p,0) for p in ps)
# constant equations
hK3=(shiftSum(6,0,[])-shiftSum(6,3,[]))&M(6); print("hK3",hK3,kMix1&M(6),hK3==kMix1&M(6))
hK4=(shiftSum(33,9,[12,16,22,26,28,32])-shiftSum(33,0,[2,4,20,24]))&M(33); print("hK4",hex(hK4),hex(kMix2&M(33)),hK4==kMix2&M(33))
c2=cost(6,[])+cost(6,[])+36; c5=cost(33,[12,16,22,26,28,32])+cost(33,[2,4,20,24])+6*33
tot=6+c2+5*6+6+c5+5*33+64
print("e2",c2,"e5",c5,"total",tot, tot<=1300)
# Target body vs gadget chain, with arbitrary unrelated words; also simulate adders/mulconst via gadget semantics
def target(A0,BL,P2,d):
    bTop=(ext(BL,58,6)+((ext(A0,58,6)^d)*(kMix1&M(6))))&M(6)
    cTop=(bTop<<27)|(ext(BL,37,21)<<6)|(ext(BL,31,6)^bTop)
    dd=(((ext(P2,31,33)+cTop*(kMix2&M(33)))&M(33))<<31)|ext(P2,0,31)
    return dd^(dd>>31)
def mulconst(X,w,p0,ps,q0,qs):
    # chain semantics: shiftSum X p0 ps - shiftSum X q0 qs
    def ss(p0,ps):
        acc=(X<<p0)&M(w)
        for p in ps: acc=(acc+((X<<p)&M(w)))&M(w)
        return acc
    return (ss(p0,ps)-ss(q0,qs))&M(w)
def adc(a,b,cin,w): return (a+b+cin)&M(w)
def chain(A0,BL,P2,d):
    AH=ext(A0,58,6)^d
    U=mulconst(AH,6,0,[],3,[])
    BT=adc(ext(BL,58,6),U,0,6)
    CM=ext(BL,31,6)^BT
    CT=(BT<<27)|(ext(BL,37,21)<<6)|CM
    # bits of CT by source table
    for j in range(33):
        b=(CT>>j)&1
        if j<6: assert b==(CM>>j)&1
        elif j<27: assert b==(BL>>(37+j-6))&1
        else: assert b==(BT>>(j-27))&1
    WZ=mulconst(CT,33,9,[12,16,22,26,28,32],0,[2,4,20,24])
    DT=adc(ext(P2,31,33),WZ,0,33)
    D=(DT<<31)|ext(P2,0,31)
    for j in range(64):
        b=(D>>j)&1
        assert b==((P2>>j)&1 if j<31 else (DT>>(j-31))&1)
        s=(D>>(31+j))&1 if 31+j<64 else 0
        assert s==((DT>>j)&1 if 31+j<64 else 0)
    return D^(D>>31)
random.seed(1); bad=0
for t in range(200000):
    A0,BL,P2=(random.getrandbits(64) for _ in range(3)); d=random.randrange(4)
    if target(A0,BL,P2,d)!=chain(A0,BL,P2,d): bad+=1
for A0 in [0,M(64)]:
  for BL in [0,M(64)]:
    for P2 in [0,M(64)]:
      for d in range(4):
        if target(A0,BL,P2,d)!=chain(A0,BL,P2,d): bad+=1
print("mismatches",bad)
# mix64 cross-check against parent's sharing identity (sanity that body is the mix64 member)
def mix64(z):
    z=((z^(z>>30))*kMix1)&M(64); z=((z^(z>>27))*kMix2)&M(64); return z^(z>>31)
def v0World(d): return ((d<<28)|(d<<58))&M(64)
bad=0
for t in range(50000):
    x0=random.getrandbits(64); d=random.randrange(4)
    a0=x0^(x0>>30); bl=((a0&M(58))*kMix1)&M(64); cb=bl^(bl>>27); p2=((cb&M(31))*kMix2)&M(64)
    if target(a0,bl,p2,d)!=mix64(x0^v0World(d)): bad+=1
print("sharing mismatches",bad)
