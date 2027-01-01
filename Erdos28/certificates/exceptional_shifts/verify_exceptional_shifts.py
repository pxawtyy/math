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
def energy(A):
    return sum(k*k for k in Counter(i+j for i in A for j in A).values())
for n in (2,3,4,5,6):
    S=[[j for j in range(n) if (m>>j)&1] for m in range(1,1<<n)]
    for A,V in product(S,S):
        e=energy(V)
        assert e<=len(V)**3
        H=Counter(i+j for i in A for j in V)
        assert sum(v*v for v in H.values())**2<=energy(A)*e
        if set(V)<=set(A):
            assert e<=len(V)**2*max(Counter(i+j for i in A for j in A).values())
        for j,t in H.items():
            u=sum(1 for i in V if j-i in A)
            assert u==t
assert Q(1,2)*Q(1,4)==Q(1,8)
assert Q(1,2)*8==4
print("mixed energy and exceptional shift exponents PASS")
# Squared weighted matrix test after the substitution t=n+b+c.
for p in (3,5):
    for f in product((-1,0,1),repeat=p):
        A=range(p)
        W=lambda n: n+1
        F=lambda n,b: (n+2*b)%3-1
        left=sum(W(n)*sum(f[(n+b+c)%p]*F(n,b) for b in A)**2 for n,c in product(A,repeat=2))
        right=0
        for d,t,c,b in product(A,repeat=4):
            n=(t-b-c)%p
            right+=W(n)*f[t]*f[(t+d)%p]*F(n,b)*F(n,(b+d)%p)
        assert left==right
print("weighted duplication identity PASS")
