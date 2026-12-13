"""Exact M18 period-four checks, c=1, P=0."""
from itertools import product
from sympy import factorint, sqrt_mod, nthroot_mod
class F:
    def __init__(self,a,b=0):self.a,self.b=a%p,b%p
    def __add__(x,y):
        if isinstance(y,int):y=F(y)
        return F(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return F(-x.a,-x.b)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if isinstance(y,int):return F(x.a*y,x.b*y)
        return F(x.a*y.a-x.b*y.b,x.b*y.a+x.a*y.b)
    __rmul__=__mul__
    def __truediv__(x,y):
        if isinstance(y,int):return x*pow(y,-1,p)
        return x*F(y.a,-y.b)*pow((y.a*y.a+y.b*y.b)%p,-1,p)
    def __pow__(x,n):
        z=F(1)
        for _ in range(n):z=z*x
        return z
    def __eq__(x,y):return (x-y).a==(x-y).b==0
    def __hash__(x):return hash((x.a,x.b))
    def __repr__(x):return str((x.a,x.b))

def init():
    global i,g
    if p%4==1:
        i=F(int(sqrt_mod(-1,p)))
        g=F(int(nthroot_mod(pow(2,-1,p),4,p)))
    else:
        i=F(0,1)
        if p%8==7:
            h=int(sqrt_mod(2,p))
            g=F(1)/int(sqrt_mod(h,p) or sqrt_mod(-h,p))
        else:
            h=int(sqrt_mod(-2,p))
            a=int(sqrt_mod(h*pow(2,-1,p),p) or sqrt_mod(-h*pow(2,-1,p),p))
            g=F(1)/F(a,a)
    assert i*i==-1 and 2*g**4==1

from functools import lru_cache
from math import prod
def fourth(a,b):
    return (a**4-6*a*a*b*b+b**4,4*a*b*(a*a-b*b))
def candidates():
    same={fourth(a*(b-c),0) for a,b,c in product((1,3),(1,3),(1,-1,3,-3)) if b!=c}
    mixed={fourth(a*b,a*c) for a,b,c in product((1,3),(1,3),(1,-1,3,-3))}
    assert same=={(16*s**4,0) for s in (1,2,3,6,9)}
    assert mixed=={(-4,0),(-324,0),(-26244,0)}|{(28*s,96*j*s) for j in (-1,1) for s in (1,81)}
    result=[]
    for T in (same,mixed):
        primes=set()
        for (a,b),(u,v) in product(((0,1),(0,2),(2,1)),T):
            x,y=fourth(a,b)
            norm=(2**21*x-u)**2+(2**21*y-v)**2
            fac=factorint(norm)
            assert norm==prod(int(q)**int(e) for q,e in fac.items())
            primes.update(int(q) for q in fac if q>=7)
        result.append(primes)
    return result

def test(r,restricted):
    def blocks(t):
        return [(s*g**(t+1)*j/8,s) for s in ((1,) if t==0 or restricted else (1,3))
                for j in (F(1),F(-1),i,-i)]
    def A(b):return -16*b[0]*b[0]/(b[1]**2)
    def C(a,b,d):return -A(b)/(32*a)+b[0]*d[0]/(2*A(b))
    def E(a,b,d,h,m):
        z=A(b)
        return -d[0]/(32*a)+b[0]*((C(z,d,h)-m)/(2*z)-d[0]**2/(8*z*z))
    u=[F((-1)**(r*j))/(1-i**j) for j in (1,2,3)]
    moments={1:[sum(u)-2*x for x in u],3:[sum(u)/3]}
    diffs={x-y for x,y in product(moments[1],repeat=2) if x!=y}
    @lru_cache(None)
    def options(a,d,h):
        return {E(a,d,h,j,s) for j,s in product(blocks(3),moments[d[1]])}
    hits=bad=0
    ratios=set()
    for b,d,h,k in product(blocks(0),blocks(1),blocks(2),blocks(2)):
        a=A(b)
        delta=d[0]*(h[0]-k[0])/(2*A(d))
        if delta not in diffs:continue
        hits+=1
        left=options(a,d,h)
        right=options(a,d,k)
        for l in (-1,1):
            gap=a*delta/(4*l*b[0])
            if any(x+gap in left for x in right):
                bad+=1
                ratios.add(A(h)/A(d))
    if restricted:
        assert all(2*z*z==1 for z in ratios)
        assert not any(-z in ratios for z in ratios)
        if ratios: print("surviving A3/A2",p,r,ratios)
    return hits,bad

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    same,mixed=candidates()
    print('same',len(same),sorted(same),'mixed',len(mixed),sorted(mixed))
    assert {7,23,103,127,1399,8111,8191,131071}<=same
    results={}
    for p in sorted(same|mixed):
        init()
        for r in (0,1):
            full=test(r,False)
            small=test(r,True)
            results[p,r]=(full,small)
            print(p,r,full,small)
    for idx in (0,1):
        print('hits, bad',sum(x[idx][0] for x in results.values()),sum(x[idx][1] for x in results.values()))
        print('survivors',[(k,x[idx][1]) for k,x in results.items() if x[idx][1]])
    assert len(same|mixed)==48
    assert [sum(x[i][1] for x in results.values()) for i in (0,1)]==[2256,160]
    print("PASS: no opposite pair in any restricted survivor set")
