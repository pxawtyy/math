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
    for u in (0,1):
        loss=(r==2)*u+(r in (6,8))*(1-u)
        d=Q(283,100)*(1+u)
        x=(r-d)**2+Q(39,10)-64*loss
        assert x<=0 or x*x<Q(100,9)*r
assert Q(3,2)*Q(10,3)==5 and Q(3,2)*Q(39,10)==Q(117,20)
assert 4*c*Q(117,20)>25
print("scalar separation PASS, gap",Q(117,20)-Q(25,4)/c)
# Exponents per unit u for thresholding and the common fiber projection.
cut=2
op=-5
assert 4*cut+2*op<0 and 2-2*cut<0 and 1+op<0
# Squared projection identity for arbitrary vectors expressed via Gram entries.
# Y, Z_1, Z_2, Z_3; the constraints are <Y,Z_i>=||Z_i||^2.
from itertools import product
def gram(i,j):
    if not i or not j:
        return (max(i,j),)*2
    return min(i,j),max(i,j)
def form(v):
    g={}
    for i,j in product(range(4),repeat=2):
        key=gram(i,j)
        g[key]=g.get(key,0)+v[i]*v[j]
    return g
a=form((1,-1,-1,-1))
b=[form([int(j==0)-int(j==i) for j in range(4)]) for i in range(1,4)]
for ij in a:
    assert sum(z[ij] for z in b)-2*(ij==(0,0))==a[ij]-2*(ij[0]!=ij[1])
print("projection identity PASS")

for i,j in product(range(21),repeat=2):
    x,y=Q(i,20),Q(j,20)
    z=x+y-x*y
    assert max(x,y)<=z<=min(1,x+y)
    assert 1-z<=(1-x) and 1-z<=(1-y)
assert 2*Q(1,4)<1
print("two exact high levels and prediction union PASS")
