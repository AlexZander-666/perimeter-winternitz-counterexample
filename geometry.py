"""Rebuild the very same endpoint laws, independently from the polygon.
Arithmetic is rational with positive radicals isolated by squaring."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("assertions required")

A,B,C=[(F(x),F(y)) for x,y in ((0,0),(1,0),(2,10))]
tri=(A,B,C)
edges=list(zip(tri,tri[1:]+tri[:1]))
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sqdist(a,b): return sum(t*t for t in sub(a,b))
def slope(a,b): return (b[1]-a[1])/(b[0]-a[0])
def line_at(a,b,x):
    t=(x-a[0])/(b[0]-a[0])
    assert 0<=t<=1
    return x,a[1]+t*(b[1]-a[1])
def root_bounds(a):
    assert a>=0
    N=10**12
    lo=F(isqrt(a*N*N//1),N)
    hi=lo if lo*lo==a else lo+F(1,N)
    assert lo**2<=a<=hi**2
    return lo,hi
def bounds(arcs):
    return tuple(sum(pair[i] for pair in [root_bounds(sqdist(p,q)) for p,q in arcs]) for i in range(2))
def frac(x): return str(x)

twice=sum(det(p,q) for p,q in edges)
assert twice==10
assert all(det(sub(q,p),sub(r,p))>0 for p,q,r in [(A,B,C),(B,C,A),(C,A,B)])
G=tuple(sum((p[i]+q[i])*det(p,q) for p,q in edges)/(3*twice) for i in (0,1))
assert G==(F(1),F(10,3))
X=G[0]; cuts=set(); arcs=[[],[]]
for p,q in edges:
    pts=[p,q]
    if min(p[0],q[0])<=X<=max(p[0],q[0]):
        v=line_at(p,q,X)
        cuts.add(v)
        if v not in (p,q): pts.insert(1,v)
    for a,b in zip(pts,pts[1:]):
        assert (a[0]-X)*(b[0]-X)>=0 and a!=b
        arcs[int(a[0]+b[0]>2*X)].append((a,b))
assert cuts=={B,(1,5)} and 0<G[1]<5
assert [[sqdist(p,q) for p,q in a] for a in arcs]==[[1,26],[101,26]]
assert sorted(sqdist(p,q) for p,q in edges)==[1,101,104]
left,right=map(bounds,arcs); T=bounds(edges)
assert 10*left[1]<3*T[0] and 7*left[1]<3*right[0]
assert 10*right[0]>7*T[1]
print('area =',twice/2,'; G =',*map(frac,G),'; x=1 intersections (1,0), (1,5)')
print('ordered squared segment lengths left/right = [1,26], [101,26]; chord not counted')
print('left fraction bounded by',left[0]/T[1],left[1]/T[0])
print('lower bound on 3*perimeter-10*left =',3*T[0]-10*left[1])
# The similarity (x,y)->(x/2,y/2) preserves slopes. Check both
# unnormalized laws on the two cells via formal linear expressions.
r=lambda d: Counter({d:F(1)})
def combine(*parts):
    out=Counter()
    for k,v in parts:
        for n,c in v.items(): out[n]+=k*c
    return out
one=r(1); Tform=combine((1,one),(2,r(26)),(1,r(101)))
U=combine((11,one),(-1,r(101)))
V=combine((9,one),(1,r(101)))
f=slope(A,C); g=[slope(A,B),slope(B,C)]
assert f==5 and g==[0,10]
for i in (0,1):
    radial=combine((1,r(1+f*f)),(1,r(1+g[i]**2)))
    wprime=f-g[i]
    # The normalized perimeter is T/2, so multiply densities by T.
    mu=combine((2,radial),(2*wprime,one))
    nu=combine((2,radial),(-2*wprime,one))
    assert mu==combine((1,Tform),(1-2*i,U))
    assert nu==combine((1,Tform),(2*i-1,V))
    print(f'cell {i}: Wprime={wprime} ; T*mu,T*nu coefficients in (1,sqrt26,sqrt101) =',
          *[tuple(int(p[k]) for k in (1,26,101)) for p in (mu,nu)])
assert line_at(A,C,0)==line_at(A,B,0) and line_at(A,C,2)==line_at(B,C,2)
assert slope(A,B)<slope(B,C)
print('zero endpoint heights; concave top, convex bottom; both densities match the fixed mixture: PASS')
