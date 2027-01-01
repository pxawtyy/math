"""Rational checks for dependence along progressions."""
import ast
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sympy as sp
if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}

h,s2,s3,u,v,w=sp.symbols("h s2 s3 u v w")
m=2+h
f2=m**2-s2+u
f3=m**3-3*m*s2+2*s3+v
assert sp.expand(f3-6*f2+16*m-16-(4*h+h**3-3*h*s2+2*s3+v-6*u))==0
assert sp.expand(-f3+3*f2-4*m+4-(-4*h-3*h**2-h**3+3*(1+h)*s2-2*s3+3*u-v))==0
assert sp.cancel(w*(m-2*w)/(4*(1-w))-w/2-h*w/(4*(1-w)))==0
assert max(6**2+1,3**2+1)==37 and Q(4**2,37)==Q(16,37)
for wts in product([Q(0),Q(1,5),Q(1,2),Q(4,5)],repeat=4):
    ex=Q(0)
    for bits in product([0,1],repeat=4):
        pr=Q(1)
        for x,p in zip(bits,wts):
            pr*=p if x else 1-p
        f=1-sum((x-p)/(1-p) for x,p in zip(bits,wts))/2
        ex+=pr*(sum(bits)-1)*f*f
    assert ex==(sum(wts)-2)*(Q(1,2)+sum(p/(4*(1-p)) for p in wts))
print("cubic and localizing identities PASS")

# Exact finite tests of the repeated-distance charge, including diagonals.
q=Q(3,4)
for mask in range(1,1<<7):
    A={i for i in range(7) if mask>>i&1}
    r=[{b-a for a in A for b in A if a<=b and a+b==n} for n in range(13)]
    for l in range(7):
        c=sum((q**(2*a) for a in A if a+l in A),Q(0))
        cost=sum(q**(2*n)*len(r[n]&r[n+2*l]) for n in range(13-2*l))
        assert cost<=c*c
        assert 2*cost==c*c+sum(q**(4*a) for a in A if a+l in A)
print("repeated distance charges PASS")
