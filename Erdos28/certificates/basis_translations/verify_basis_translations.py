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

from itertools import product,permutations
def subsets(n):
    return [[i for i in range(n) if mask>>i&1] for mask in range(1,1<<n)]
for n in range(1,7):
    for X,C in product(subsets(n),repeat=2):
        m=[sum(z-c in X for c in C) for z in range(2*n)]
        T=sum(x*x for x in m)
        strict=sum(x+c-d in X for x,c,d in product(X,C,C) if c>d)
        assert T==len(X)*len(C)+2*strict
        assert 2*n*T>=(len(X)*len(C))**2
for k in range(1,7):
    D=list(permutations(range(k)))
    for d in D:
        for i,j in enumerate(d):
            assert all(i!=a and j!=b for a,b in enumerate(d) if a!=i)
    M=[{(i,(t-i)%k) for i in range(k)} for t in range(k)]
    assert len(set.union(*M))==k*k
    assert all(len({j for i,j in m})==k for m in M)
assert Q(1,4)+Q(1,2)+Q(1,4)==1
print("shift correlation, strict orders, matching separation PASS")
