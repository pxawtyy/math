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

from itertools import product
u=Q(249,100)
assert u*u-(10-c)*u+16>0 and 2*u<10-c
assert u+c>2+6*Q(13,50)
for r in (2,4,6,8):
    assert r*r<=2*r+6*r*(r>=4) and r*r<=10*r-16
def level(s,x,y):
    return (0,8,6,2)[len({s,x,y})]
for s in range(7):
    data=[level(s,x,y) for x,y in product(range(7),repeat=2)]
    assert [data.count(v) for v in (2,6,8)]==[30,18,1]
    assert all(v==6 or (v==8)==(x==y) for (x,y),v in zip(product(range(7),repeat=2),data))
m=Q(sum(data),49)
ratio=Q(sum(x*x for x in data),49)/m-m
assert ratio>Q(113,100)>c
assert Q(1,7)<Q(13,50)
print("variance, profile and repeated-row threshold PASS",ratio)
# Test every invertible change of the two forms and every new color.
n=0
for a,b,d,e in product(range(7),repeat=4):
    if (a*e-b*d)%7==0:
        continue
    n+=1
    for s in range(1,7):
        t=(a+b)*s%7
        if (d+e)*s%7!=t:
            continue
        if all(level(s,x,y)==level(t,(a*x+b*y)%7,(d*x+e*y)%7)
               for x,y in product(range(7),repeat=2)):
            assert (a==e==0 and b==d) or (b==d==0 and a==e)
            k=(a+b)%7
            if k*k*s%7==t:
                assert k==1
assert n==2016
print(n,"invertible plane changes PASS")

for r in (2,4,6,8):
    assert r*r<=6*r-8+3*r*(r>=6)
    assert r*r<=8*r-12+Q(3,2)*r*(r>=8)
for slope,const in ((6+Q(3,4),8),(8+Q(3,2)*Q(29,2000),12)):
    margin=4*const-(slope-c)**2
    assert margin>0
    print("negative discriminant margin PASS",margin)
