#!/usr/bin/env python3
"""Check that the SPECIFIC test points named in blueprint.md refute each case."""
import itertools, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from symbolic_check import refuted_at, boolBin, wire, IDX, I0, assignments

def B(kind, typ, p, q): return (kind, typ, p, q)
def T(*S): return ('T', tuple(S))

def refuted_with_free(hyp, pt):
    # hyp takes an extra free Bool Y (arbitrary partner value)
    return all(refuted_at(lambda o, h, U, Y=Y: hyp(o, h, U, Y), pt) for Y in (False, True)) and \
        refuted_at(lambda o, h, U: any(hyp(o, h, U, Y) for Y in (False, True)), pt)

ok = True
def expect(cond, msg):
    global ok
    if not cond:
        ok = False; print('FAIL', msg)

# ---------- s2 : all refutations on B1 ----------
for i in IDX:
    # AND, f = O i : w_a = o_i && Y
    expect(refuted_with_free(lambda o,h,U,Y: h['a'] == (o[i] and Y), B('B1','00',i,i)), f's2 AND O{i}')
expect(refuted_with_free(lambda o,h,U,Y: h['a'] == ((o[I0] and U) and Y), B('B1','00',I0,I0)), 's2 AND G0')
for i in IDX:
    for j in IDX:
        expect(refuted_at(lambda o,h,U: h['a'] == (o[i] != o[j]), B('B1','00',i,j)), f's2 XOR O{i} O{j}')
    expect(refuted_at(lambda o,h,U: h['a'] == (o[i] != h['m2']), B('B1','11',i,i)), f's2 XOR O{i} M')
    expect(refuted_at(lambda o,h,U: h['a'] == (o[i] != (o[I0] and U)), B('B1','00',I0,i)), f's2 XOR O{i} G0')
expect(refuted_at(lambda o,h,U: h['a'] == ((o[I0] and U) != U), B('B1','11',I0,I0)), 's2 XOR G0 A')
expect(refuted_at(lambda o,h,U: h['a'] == ((o[I0] and U) != (o[I0] and U)), B('B1','00',I0,I0)), 's2 XOR G0 G0')

# ---------- s3 ----------
for i1 in (0, 1):
    hU = lambda o,h,U,i1=i1: U == (h['a'] != o[i1])
    for i in IDX:
        expect(refuted_with_free(lambda o,h,U,Y: hU(o,h,U) and h['b'] == (o[i] and Y), B('B1','00',i,i)), 's3 AND O')
    for lab in ('a','m2'):
        expect(refuted_with_free(lambda o,h,U,Y,lab=lab: hU(o,h,U) and h['b'] == (h[lab] and Y), T('b')), 's3 AND M')
    expect(refuted_with_free(lambda o,h,U,Y: hU(o,h,U) and h['b'] == (U and Y), B('B1','11',i1,i1)), 's3 AND A')
    expect(refuted_with_free(lambda o,h,U,Y: hU(o,h,U) and h['b'] == ((o[I0] and U) and Y), B('B1','00',I0,I0)), 's3 AND G0')
    # XOR via S_b shapes: on S_b the wire values are O i -> o_i, M -> 0, A -> o_{i1}, G0 -> o_{i0} && o_{i1}
    # verify the S_b collapse at B0 points and at 2^b:
    for pt in [T('b')] + [B('B0',t,p,q) for p in IDX for q in IDX for t in ('11','00','01') if not (t=='01' and p==q)]:
        for o, h in assignments(pt):
            U = h['a'] != o[i1]
            assert h['a'] is False and h['m2'] is False
            assert U == o[i1] and (o[I0] and U) == (o[I0] and o[i1])
print('s3 S_b collapse verified')

# five S_b shapes: shape value must equal w_b on B0 (=0) and at 2^b (=1)
def shape_refuted(shape, pt):  # shape: function of o
    return refuted_at(lambda o,h,U: h['b'] == shape(o), pt)
expect(shape_refuted(lambda o: False, T('b')), 'shape 0')
for p in IDX:
    expect(shape_refuted(lambda o,p=p: o[p], B('B0','11',p,p)), 'shape o_p')
    for q in IDX:
        pt = T('b') if p == q else B('B0','01',p,q)
        expect(shape_refuted(lambda o,p=p,q=q: o[p] != o[q], pt), 'shape xor')
        expect(shape_refuted(lambda o,p=p,q=q: o[p] and o[q], B('B0','11',p,q)), 'shape and')
        for l in IDX:
            if p != l: pt = B('B0','01',p,l)
            elif q != l: pt = B('B0','01',q,l)
            else: pt = T('b')
            expect(shape_refuted(lambda o,p=p,q=q,l=l: (o[p] and o[q]) != o[l], pt), 'shape andxor')

# ---------- s4 ----------
hb = lambda o,h,U: (o[I0] and U) == (h['a'] != h['m'])
for i in IDX:
    expect(refuted_with_free(lambda o,h,U,Y: hb(o,h,U) and h['b'] == (o[i] and Y), B('B1','00',i,i)), 's4 AND O')
for lab in ('m','m2','a'):
    expect(refuted_with_free(lambda o,h,U,Y,lab=lab: hb(o,h,U) and h['b'] == (h[lab] and Y), T('b')), 's4 AND M/G1')
expect(refuted_with_free(lambda o,h,U,Y: hb(o,h,U) and h['b'] == ((o[I0] and U) and Y), T('b')), 's4 AND G0')
expect(refuted_at(lambda o,h,U: hb(o,h,U) and h['b'] == U, T('a')), 's4 AND A A')
expect(refuted_at(lambda o,h,U: hb(o,h,U) and h['b'] == False, T('b')), 's4 XOR A A')
for i2 in IDX:
    expect(refuted_at(lambda o,h,U: hb(o,h,U) and U == (h['b'] != o[i2]), B('B0','11',I0,i2)), 's4 one-A O')
for lab in ('m','m2'):
    expect(refuted_at(lambda o,h,U,lab=lab: hb(o,h,U) and U == (h['b'] != h[lab]), T('a')), 's4 one-A M')
expect(refuted_at(lambda o,h,U: hb(o,h,U) and U == (h['b'] != h['a']), T('a','b')), 's4 one-A G1')
expect(refuted_at(lambda o,h,U: hb(o,h,U) and U == (h['b'] != (o[I0] and U)), T('a','b')), 's4 one-A G0')
# neither-A XOR: on S_b, O i -> o_i, M/G1 -> 0, G0 = w_a xor w_m -> 0
for pt in [T('b')] + [B('B0','11',p,p) for p in IDX]:
    for o, h in assignments(pt):
        assert h['a'] is False and h['m'] is False and h['m2'] is False
print('s4 S_b collapse verified')
print('PLAN CHECK', 'PASSED' if ok else 'FAILED')
