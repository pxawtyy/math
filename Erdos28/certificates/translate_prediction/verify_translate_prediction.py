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

import runpy
data=Path(__file__).resolve().parents[1]/"weighted_variance"/"verify_weighted_variance_d18.py"
d=runpy.run_path(str(data))
d["audit"]()
coeff=d["verify_kernel"]()
c=Q(1093697618,10**9)
average=sum(x*Q(comb(2*j,j),4**j) for j,x in enumerate(coeff))
assert average>c
assert 0<c<2
assert c/2==Q(546848809,10**9)
assert c*Q(225,416)>Q(9843273,16640000)>Q(59,100)
print("angular inequality PASS",average*10**9//1)

for r in (2,4,6,8):
    for b in range(2):
        y=r-2*b
        e=(r==2)*b+(r==8)*(1-b)
        assert (y-2)*(y-6)<=12*e
assert 12-(8-c)**2/4>0
assert Q(1,4)+Q(1,8)+Q(1,4)<1
assert 3**2>2**2
print("real prediction inequalities PASS")

# Exhaustive checks of the induced subgraphs of the four-dimensional cube.
def vc(V,d):
    if not V:
        return -1
    return max(bin(m).count('1') for m in range(1<<d)
               if len({x&m for x in V})==2**bin(m).count('1'))
def edges(V,d):
    return sum((x^(1<<i)) in V for i in range(d) for x in V)//2
d=4
for mask in range(1,1<<(1<<d)):
    V={x for x in range(1<<d) if mask>>x&1}
    W=[{x//2 for x in V if x%2==i} for i in range(2)]
    U=W[0]|W[1]
    I=W[0]&W[1]
    r=vc(V,d)
    assert vc(U,d-1)<=r and vc(I,d-1)<r
    assert edges(V,d)<=edges(U,d-1)+edges(I,d-1)+len(I)
    assert edges(V,d)<=r*len(V)
print("all 65535 nonempty four-cube families PASS")

# Difference energy and the count of intersecting endpoint sets.
for mask in range(1,1<<9):
    B=[i for i in range(9) if mask>>i&1]
    S=[{a for a in B if j-a in B} for j in range(17)]
    D={h:sum(a-h in B for a in B) for h in range(-8,9)}
    assert sum(v*v for v in D.values())==sum(len(u)**2 for u in S)
    for h in range(1,9):
        assert sum(len(x&y) for x,y in zip(S[h:],S))==len(B)*D[h]
assert Q(1,5)<Q(1,4) and Q(3,4)<Q(4,5) and Q(2,5)<Q(1,2)
print("endpoint packing identities PASS")
