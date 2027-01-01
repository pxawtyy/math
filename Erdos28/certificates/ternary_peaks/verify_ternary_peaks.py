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

from functools import lru_cache
B=10**7
R=17320508
assert R**2<3*B**2<(R+1)**2

@lru_cache(None)
def parts(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]

@lru_cache(None)
def splits(n,m):
    out=set()
    for u in parts(n):
        for v in parts(m):
            out.add(tuple((u[i]+v[i],
                           2*(u[i-1]+v[(i+1)%3]),
                           u[(i+1)%3]+v[i-1]) for i in range(3)))
    return out

@lru_cache(None)
def peak(k,n,p,m):
    if k==1:
        return 3*B*n+2*R*p+4*B*m
    return min(max(peak(k-1,a+w[i],b+p-w[i],c+w[i])
                 for i,(a,b,c) in enumerate(triple))
             for triple in splits(n,m) for w in parts(p))

six=peak(5,0,1,0)
assert six==14*B+4*R
assert Q(six,4*B)>Q(523205,100000)
print("six levels PASS",Q(six,4*B))
seven=peak(6,0,1,0)
assert seven>=28*B
assert 9*7-16-7**2<0
print("seven levels PASS",Q(seven,4*B))
