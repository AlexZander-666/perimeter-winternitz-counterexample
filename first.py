"""Exact one-normal test. Measures scaled by T. No external packages."""
from fractions import Fraction as F
from math import isqrt

def add(*terms):
    return tuple(sum(c, F(0)) for c in zip(*terms, strict=True))

def mul(k, term):
    return tuple(k*c for c in term)

def sub(x,y):
    return add(x,mul(-1,y))

def bounds(x):
    # Linear forms in 1, sqrt(26), sqrt(101). Rational enclosures.
    lo = hi = x[0]
    for c,n in zip(x[1:], (26,101),strict=True):
        k = isqrt(10000*n)
        assert k*k < 10000*n < (k+1)**2
        l,h = sorted([c*F(k,100), c*F(k+1,100)])
        lo,hi = lo+l,hi+h
    return lo,hi

def pos(x):
    assert bounds(x)[0] > 0, (x, bounds(x))

def cdf(side,d,m):
    assert 0 < m < 1 and 0 <= d <= 1
    if side=="L": return F(1) if d >= 1-m else m/(1-d)
    assert side=="R"
    return F(0) if d >= m else (m-d)/(1-d)

def weight_sum(data):
    return add(*(w for d,w in data))

def moment(side,d,m):
    # Integral (x-m)(CDF_L-x) or (x-m)(x-CDF_R)
    return d*((2-d if side=='L' else 1+d)-3*m)/6

def mean_test():
    Z=(0,0,0); O=(1,0,0)
    T=(1,2,1); U=(11,0,-1); V=(9,0,1); m=F(1,2)
    left=((F(0),sub(T,U)), (m,U))
    right=((F(0),sub(T,V)), (m,V))
    assert weight_sum(left)==weight_sum(right)==T
    for d,w in left+right: pos(w)
    D=add(*(mul(d/2,w) for d,w in left+right))
    assert D==mul(5,O)
    pos(D)
    M=add(*(mul(moment(s,d,m),w) for s,data in [('L',left),('R',right)] for d,w in data))
    assert M==Z
    q=mul(m,add(*(mul(cdf(s,d,m),w) for s,data in [('L',left),('R',right)] for d,w in data)))
    assert q==(1,1,0)
    gap=sub(mul(3,T),mul(10,q))
    assert gap==(-7,-4,3)
    pos(gap)
    # Independent CDF integration on [0,1/2],[1/2,1] with slope and intercept.
    def integrate(p,lo,hi):
        return add(*(mul((hi**(i+1)-lo**(i+1))/(i+1),c) for i,c in enumerate(p)))
    diffs=[(Z,add(U,V)),(add(U,V),mul(-1,add(U,V)))]
    I=[(F(0),m),(m,F(1))]
    assert add(*(integrate(p,a,b) for p,(a,b) in zip(diffs,I)))==D
    assert add(*(integrate([Z,*p],a,b) for p,(a,b) in zip(diffs,I)))==mul(m,D)
    print("mixture [basis 1,sqrt(26),sqrt(101)] mass(L)=mass(R)=T=(1,2,1)")
    print("T*D = 5 ; centered moment = 0 ; mean = 1/2 ; T*Qleft = 1+sqrt(26)")
    print("3T-10T*Qleft = -7-4sqrt(26)+3sqrt(101) in",*[str(x) for x in bounds(gap)])
    print("all four weights strictly positive; original CDF integrals agree; trigger PASS")

def controls():
    for w,h in [(1,1),(3,2)]:
        L=2*(w+h); u=F(2*w,L); e=F(2*h,L)
        assert e+u==1
        mu=((F(0),u),(F(1),e))
        nu=((F(0),u),(F(1),e))
        for m in [F(1,2),F(1,4)]:
            val=sum(y*cdf(s,d,m) for s,data in [('L',mu),('R',nu)] for d,y in data)/2
            assert val==(h+2*w*m)/L
            print(f"rectangle {w}x{h}: x/w={m}, Qleft=direct arc share={val}")
        if w==h:
            bad=sum(y for d,y in nu if d!=1)
            assert bad==F(1,2) and bad!=1
            print("delete only right atom: mass(nu)=1/2 -> REJECT")
    # b=4c; intercept fractions on sides c and b are 1 and 1/2.
    c=F(1); b=4*c; u,v=F(1),F(1,2)
    assert 1/u+1/v==3 and c*u+b*v==c+b/2==(b+c+2*2*c)/3==3
    assert F(3,10)<(c+b/2)/(F(9,2)+b+c)==F(6,19)
    print("b=4c: median = both branches = 3c ; a=9/2,c=1 gives 6/19")
    assert cdf('L',F(1),F(1,2))==1 and cdf('R',F(1),F(1,2))==0
    assert (F(0)+F(0))/2==0  # Only the uniform-uniform pair, P undefined.
    print('endpoint and zero-denominator controls PASS')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    controls()
    mean_test()
