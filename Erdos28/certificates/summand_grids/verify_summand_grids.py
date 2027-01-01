from fractions import Fraction as Q
from math import comb
from pathlib import Path
import ast
if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}

from itertools import product
from collections import Counter
def check(p):
    Z=range(p)
    for A,B in (([0,1],[1,2]),([0],[0,1,2]),([0,1,2],[1,2])):
        def diff(L):
            D=Counter((x-y)%p for x,y in product(L,repeat=2))
            R=Counter((x+y)%p for x,y in product(L,repeat=2))
            assert sum(v*v for v in D.values())==sum(v*v for v in R.values())
            return D
        D,E=diff(A),diff(B)
        for f in product((-1,0,1),repeat=p):
            def cube(a,b,n):
                return f[(a+b+n)%p]
            def box(a,b,u,v,n):
                return cube(a,b,n)*cube(a,v,n)*cube(u,b,n)*cube(u,v,n)
            T=sum(sum(box(a,b,u,v,n) for n in Z)**2
                for a,b,u,v in product(A,B,A,B))
            V={(h,j):sum(box(0,0,h,j,n) for n in Z)**2 for h,j in product(Z,Z)}
            assert T==sum(D[h]*E[j]*x for (h,j),x in V.items())
            assert T*T<=sum(x*x for x in D.values())*sum(x*x for x in E.values())*sum(V.values())*p*p
            assert Q(T,(len(A)*len(B)*p)**2)<=1
    print("weighted cube normalization PASS",p)
for p in (3,5):
    check(p)
for mask in range(1<<9):
    W=lambda a,b:(mask>>(a*3+b))&1
    e=sum(W(i,j) for i,j in product(range(3),repeat=2))
    t=sum(sum(W(a,j)*W(b,j) for j in range(3))**3 for a,b in product(range(3),repeat=2))
    assert Q(t,3**5)>=Q(e,9)**6
print("all 512 bipartite graphs on 3+3 vertices PASS")

# The Fourier column identity in real space by autocorrelation.
for p in (3,5,7):
    for f in product((-1,0,1),repeat=p):
        for t in range(p):
            L=sum(f[i]*f[(i+h)%p]*f[(i+t)%p]*f[(i+t+h)%p]
                  for i,h in product(range(p),repeat=2))
            assert L==sum(f[i]*f[(i+t)%p] for i in range(p))**2
        s=sum(f)
        if min(f)>=0 and s:
            g=[sum(f[(i-h)%p] for h in (-1,0,1)) for i in range(p)]
            H=[sum(g[(i-h)%p] for h in (-1,0,1)) for i in range(p)]
            assert sum(x*y for x,y in zip(f,H))==sum(x*x for x in g)
            for q in (2,4,7):
                assert Q(sum(x*y**(q-1) for x,y in zip(f,H)),p*9**(q-1))>=Q(s,p)**q
assert 4*Q(22,7)+2<15 and 17<100
print("Fourier autocorrelation and smoothing PASS")

# Mixed diagonal identity after conditioning on the translation difference.
def check_mixed(p):
    z=range(p)
    def corr(v,u,b):
        return sum(v[t]*v[(t+u)%p]*v[(t+b)%p]*v[(t+u+b)%p] for t in z)
    for w in product((-1,0,1),repeat=p):
        for g in product((0,1),repeat=p):
            left=0
            for d in z:
                v=[w[t]*g[(t+d)%p] for t in z]
                left+=sum(sum(v[t]*v[(t+u)%p] for t in z)**2 for u in z)
            right=sum(corr(w,u,b)*corr(g,u,b) for u,b in product(z,repeat=2))
            assert left==right
    print("mixed diagonal identity PASS",p)
for p in (3,5):
    check_mixed(p)

# Fejer cutoff, exponents, and the determinant maximizing design
# for a nonorthogonal three-row example.
for N in range(1,101):
    for j in range(-2*N,2*N+1):
        v=2*max(0,1-Q(abs(j),2*N))-max(0,1-Q(abs(j),N))
        assert 0<=v<=1 and (abs(j)>N or v==1)
assert Q(1,2)*Q(1,4)==Q(1,8)
for e in (2,3):
    assert (1-Q(e,4))/2+Q(e,8)-Q(1,2)==0
rows=[(1,0),(0,1),(1,1)]
for x,y in rows:
    assert 2*x*x-2*x*y+2*y*y==2
for x,y in product(range(-8,9),repeat=2):
    if max(abs(x),abs(y),abs(x+y))<=8:
        assert 2*Q(x*x+y*y+(x+y)**2,3*64)<=2
print("matrix factorization and continuous cutoff PASS")
