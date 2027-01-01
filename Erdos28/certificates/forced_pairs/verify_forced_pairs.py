import ast
from pathlib import Path
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}

from fractions import Fraction as Q
import sympy as sp
h,s,w=sp.symbols("h s w")
l=2+h
def zero(a):
    assert sp.cancel(a)==0,a
zero(w*(l-2*w)/(4*(1-w))-w/2-h*w/(4*(1-w)))
zero((4-l)*((3-l)*l+2*s)-l*(l-s)-((6-h)*s-l*h*(4-h)))
zero(9*l*h*(4-h)-(12*h+4*h*h)*(6-h)-h*h*(6-5*h))
zero(l*l/4+l-4*h-(l-4)*(l-8)/4)
zero(sp.diff((1-w)/(3-l+2*w),w,2)-4*(5-l)/(3-l+2*w)**3)
assert 2-Q(3,4)*Q(16,9)==Q(2,3)
assert Q(5,4)**2-Q(1,4)==Q(21,16)
assert (Q(3,4)**2-Q(1,2))/(4*Q(21,16))==Q(1,84)
print("local bounds, Schur complement, comparison constants PASS")
for W in product([Q(0),Q(1,5),Q(1,2),Q(4,5),Q(1)],repeat=3):
    lam=sum(W)
    M=[[Q(0)]*4 for _ in range(4)]
    lower=Q(0)
    for x in product([0,1],repeat=3):
        wt=Q(1)
        for a,p in zip(x,W):
            wt*=p if a else 1-p
        if 1 not in W:
            f=1-sum((a-p)/(1-p) for a,p in zip(x,W))/2
            lower+=wt*(sum(x)-1)*f*f
        v=[Q(1)]+[a-p for a,p in zip(x,W)]
        for i,j in product(range(4),repeat=2):
            M[i][j]+=wt*(4-sum(x))*v[i]*v[j]
    if 1 not in W:
        assert lower==(lam-2)*(Q(1,2)+sum(p/(4*(1-p)) for p in W))
    assert M[0][0]==4-lam
    for i,p in enumerate(W,1):
        assert M[i][0]==-p*(1-p)
        assert M[i][i]==p*(1-p)*(3-lam+2*p)
        assert all(not M[i][j] for j in range(1,4) if i!=j)
print("125 product laws including fixed endpoints PASS")
