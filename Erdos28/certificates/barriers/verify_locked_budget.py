"""Exact certificates of two simultaneous equations. Run python -B verify_locked_budget.py.
Rows [p,k,variant,[i,j],numerators] use radians / 10^13 and one-based pivots.
All optimization is external to this verifier. No numerical root solver needed.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json

from mpmath import iv
import sympy as sp
import verify_q2_torus as prev

iv.dps = 50
I, old = prev.I, prev.old
UNIT = 10**13
RAD = I(Q(1,10**9))
EXPECTED = [
    [57305,720,983,2379,314,623,310],
    [62992,653,1364,11518,219,546,378],
    [52387,699,1132,12478,791,656,369],
    [55421,571,930,14274,2840,674,308],
    [48385,467,1552,17410,1958,597,378],
    [52889,832,1240,17912,3005,686,325],
    [60294,579,1076,16624,4209,699,319],
    [56084,577,1231,18746,2864,646,356],
    [81135,514,1133,10712,2248,473,372],
]


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def convolution():
    a,t,h,c,u=sp.symbols("a t h c u")
    assert sp.expand((a*a-1)*(t*t-1)+2*(a-1)**2+2*(t-1)**2
                     -(a+t-2)**2-(a*t-1)**2)==0
    assert sp.expand((h+a-3)*(h+a-4)-h*h+(7-2*a)*h-(a-3)*(a-4))==0
    assert sp.expand(c*(h-u)-h**2+(h-c/2)**2-c*c/4+c*u)==0
    assert (7-4*iv.sqrt(3))/4 < I(Q(18,1000))
    assert ((Q(7,2)-3)*(4-Q(7,2))/Q(7,2))**2/4 == Q(1,28)**2
    # Cancellation of defects after using sum q = -7k+12+e_delta.
    k,e,g1,g2,i=sp.symbols("k e g1 g2 i")
    q2=g1-4*(-7*k+12+e)
    energy=48*(q2+4*e-73*k+48)+g2-90*i+2025*k
    assert sp.expand(energy-(g2-42*g1-135*k-90*(i-g1)))==0
    print("PASS peak recursion, signed convolution cost, expanded budget")


def sos():
    x, b = sp.symbols("x b")
    q = x*x-4
    g = q*(q+4)
    d, v = g-(6*q+15)*b, x*q*(1-b)
    assert sp.expand(d-x*v-b*(q-5)*(q+3)) == 0
    assert sp.expand((1+x*x)*(d*d+v*v)-(d-x*v)**2-(x*d+v)**2) == 0
    assert Q(17,2)**2*Q(1,2)**2 / Q(3,2) > 3
    assert 8**2 > 3*6
    # Lower bounds for q^2(q+4) on [-7/2,-1] and [1,5].
    y = sp.Symbol("y")
    assert sp.factor(sp.diff(y*y*(y+4),y)) == y*(3*y+8)
    assert Q(49,4)*Q(1,2) >= 3 and 1*(4-1) >= 3 and 1*(4+1) >= 3
    for r in range(1,8):
        assert d.subs({x:r-4,b:r%2}) == v.subs({x:r-4,b:r%2}) == 0
    for p,k in prev.PAIRS:
        assert all(p%a for a in range(2,isqrt(p)+1))
        assert 7*(p-1) == 2*k*(k-1) and p%4 == 1 and k**3%p
        assert (2*k-7)**2 < 14*p
        norm = ((2*k-7)**2-p)//4
        if p == 233:
            assert sp.factorint(norm) == {2:4,37:1}
            assert all(sp.n_order(a,p)==29 for a in (2,37))
            subgroup = {pow(2,i,p) for i in range(29)}
            assert max(old.counts(p,subgroup,subgroup,-1)[1:]) == 5
        else:
            a = {673:2,881:317,1153:3}[p]
            assert sp.factorint(norm)[a]%2 and sp.n_order(a,p)%2 == 0
    print("PASS SOS, parity, interval box infeasibility even without scalar folding")


def witnesses():
    cases = old.table("verify_barriers_conservation.py","WIT_5")
    cases.update(old.table("verify_barriers_r11_r18.py","WITNESSES"))
    rows = list(cases.items())+[(m,old.table("verify_barriers_closure.py","A"+str(m)))
                              for m in (103,133)]
    assert len(rows)==10
    for p,A in rows:
        k = len(A)
        r = old.counts(p,A,A)
        assert min(r) >= 1 and max(r) <= 7
        B = [int((n*((p+1)//2))%p in A) for n in range(p)]
        ed = sum((x-3)*(x-4) for x in old.counts(p,A,A,-1)[1:])
        q = [(x-2)*(x-6) for x in r]
        g = [v*(v+4) for v in q]
        assert dot(g,B) == sum(g) == dot(q,q)-28*k+48+4*ed
        assert dot(g,g) == 42*sum(g)+135*k
        assert dot(q,q)+4*ed+Q(sum((a-45*b)**2 for a,b in zip(g,B)),48)==73*k-48
        assert all(a==(6*v+15)*b and (x-4)*v*(1-b)==0
                   for x,v,a,b in zip(r,q,g,B))
        print("PASS integer", p,k,"residual 0, inner",dot(g,B))


def check(row, grid=False, raw=False):
    p,k,variant,piv,nums = row
    N=(p-1)//2
    assert len(nums)==N and all(type(u) is int for u in nums)
    assert len(set(piv))==len(piv)==2 and all(1<=a<=N for a in piv)
    L,mu=I(Q(2*k-7,2)),I(Q(k*k,p))
    tau=iv.sqrt(p)/(2*L) if variant else 1/iv.sqrt(14)
    assert L==I(Q(k*(p-k),p-1)) and (k*k-L)/p==I(Q(7,2))
    z=[1+tau*(1 if pow(i,N,p)==1 else -1) for i in range(1,N+1)]
    ed=(p-1)*((L*tau)**2/p-I(Q(1,4)))
    assert (0 in ed) if variant else (ed < 0)
    angles=[iv.mpf(n)/UNIT for n in nums]
    psi=[(iv.cos(t),iv.sin(t)) for t in angles]
    amp=[iv.sqrt(L*v) for v in z]
    f0=[(k+a)/p for a in prev.synthesis(p,[(v*iv.cos(t/2),v*iv.sin(t/2))
                                          for v,t in zip(amp,angles)])]
    h0=[a/iv.sqrt(p) for a in prev.synthesis(p,psi)]
    r0=[mu+L*a/p for a in prev.synthesis(p,[(v*c,v*s) for v,(c,s) in zip(z,psi)])]
    half=[n*((p+1)//2)%p for n in range(p)]
    B0=[f0[n] for n in half]
    assert k in sum(B0) and k in dot(B0,B0)
    target=228 if grid else k*mu
    if grid:
        assert (p,k,variant)==(1153,64,1) and abs(228-k*mu)<1
    E0=[(x-2)*(x-6) for x in r0]
    diff0=[q*(q+4)-45*b for q,b in zip(E0,B0)]
    if raw:
        assert not grid and variant==0 and ed<0
    y0=[dot(r0,B0)-target, dot(E0,E0)+(0 if raw else 4*ed)+dot(diff0,diff0)/48-(73*k-48)]
    # Enclose partial derivatives on the whole square, then use mean values.
    delta=iv.mpf([-RAD,RAD])
    deriv=[]
    for i in piv:
        t=angles[i-1]+delta
        dh=[-2*iv.sin(t+2*iv.pi*(i*n%p)/p)/iv.sqrt(p) for n in range(p)]
        dr=[L*z[i-1]*v/iv.sqrt(p) for v in dh]
        db=[-amp[i-1]*iv.sin(t/2+2*iv.pi*(i*n%p)/p)/p for n in half]
        deriv.append((dh,dr,db))
    def tube(base,j):
        return [v+delta*a+delta*b
                for v,a,b in zip(base,deriv[0][j],deriv[1][j])]
    h,r,B=tube(h0,0),tube(r0,1),tube(B0,2)
    assert all(1<x<7 for x in r)
    q=[(x-2)*(x-6) for x in r]
    g=[v*(v+4) for v in q]
    res=[v-45*b for v,b in zip(g,B)]
    J=[[],[]]
    for dh,dr,db in deriv:
        dq=[2*(x-4)*u for x,u in zip(r,dr)]
        dg=[(2*v+4)*u-45*w for v,u,w in zip(q,dq,db)]
        J[0].append(dot(r,db)+dot(dr,B))
        J[1].append(2*dot(q,dq)+dot(res,dg)/24)
    # Exact interval entries containing a fixed matrix, chosen from left endpoints.
    (a,b),(c,d)=[[x.a for x in v] for v in J]
    det=a*d-b*c
    assert 0 not in det
    inverse=[[d/det,-b/det],[-c/det,a/det]]
    for i,line in enumerate(inverse):
        bound=abs(dot(line,y0))+RAD*sum(abs(int(i==j)-dot(line,col))
                                        for j,col in enumerate(zip(*J)))
        assert bound < RAD/2
    scores=[I(Q(p-1,p))-s*s/(j*(p-j))
            for j,s in enumerate(list(old.top_sums(h))[:-1],1)]
    loss=iv.mpf([min(v.a for v in scores),min(v.b for v in scores)])
    lo=iv.mpf([min(v.a for v in B),min(v.b for v in B)])
    hi=iv.mpf([max(v.a for v in B),max(v.b for v in B)])
    inner=dot(g,B)
    defect=sum((v*(1-v))**2 for v in B)/k
    sosval=sum((a-(6*v+15)*b)**2+((x-4)*v*(1-b))**2
               for x,v,a,b in zip(r,q,g,B))/k
    gap=(sum(g)-inner)/k
    assert lo < 0 and 0 not in gap and 0 not in (dot(g,g)-42*sum(g)-135*k)
    assert loss < I(Q(82 if grid else 63,1000))
    assert sosval > (0 if raw else 300)
    if grid:
        assert defect < I(Q(474,1000))
    rowvals=[prev.box(loss),prev.box(-lo,1000),prev.box(hi,1000),
             prev.box(inner/k,1000),prev.box(abs(gap),1000),prev.box(defect,1000),
             prev.box(sosval,1)]
    print(p,variant,"raw" if raw else ("grid" if grid else "mean"),rowvals,"gap sign",1 if gap>0 else -1)
    return rowvals


if __name__=="__main__":
    assert __debug__
    convolution()
    sos()
    witnesses()
    old.adversaries()
    rows=json.loads(Path(__file__).with_name("locked_budget.json").read_text("ascii"))
    assert [tuple(v[:3]) for v in rows[:9]]==[(p,k,j) for p,k in prev.PAIRS for j in (0,1)]+[(1153,64,1)]
    assert [tuple(v[:3]) for v in rows[9:]]==[(p,k,0) for p,k in prev.PAIRS]
    for i,row in enumerate(rows[:9]):
        assert check(row,i==8)==EXPECTED[i]
    for row in rows[9:]:
        check(row,raw=True)
    print("PASS simultaneous roots, coupled equality and locked doubling")
