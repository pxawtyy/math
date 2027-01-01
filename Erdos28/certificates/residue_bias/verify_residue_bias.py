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

D=81
L=10**8
assert 2*41==D+1 and 2+3+9+27==41
for j in range(42):
    if comb(41,j)%3:
        assert j//3%3<=1 and j//9%3<=1 and j//27%3<=1
for n in range(D):
    for k in range(41):
        t=1
        for step in (1,3,9,27):
            t*=comb(n//step%3,k//step%3)
        assert (comb(n,k)-t)%3==0
        assert (comb(n+D,k)-t)%3==0
for i in range(4):
    top=40//3**i
    assert top%3==1
    assert all(k%3<=1 for k in range(top+1) if k//3==top//3)
for a,b in product([1,2],range(3)):
    assert sorted((a*j+b)%3 for j in range(3))==[0,1,2]
v=[Q(x)-Q(24,D) for x in [1,2]*8+[0]*65]
assert sum(v)==0 and sum(x*x for x in v)/D==Q(296,729)
assert 16*Q(8,10000)<Q(1,50)
a=Q(64,9*296)+Q(1,2)
b=-Q(640,3*296)-Q(9,2)
c=Q(1600,296)+8
gap=c-b*b/(4*a)
assert gap>Q(2,5)
assert ((Q(2,5)-Q(1,100))/8)**2>Q(1,500)
print("ternary support, digit tests, arc split PASS, gap",gap)

for k,i,c,d in [(5,3,Q(2,25),Q(103,10)),(6,2,Q(7,25),Q(8))]:
    p=Q(2,3)**i
    m=3**i
    D=3**k
    assert (3*2**(k-1))**2>=d*d*p*p*D and d>=8
    assert (p/(1-p))**2>=c*c*(m-1)
    a=c+Q(1,2)
    b=-2*c*d-Q(9,2)
    gap=c*d*d+8-b*b/(4*a)
    assert gap>Q(1,20)
    assert ((Q(1,20)-Q(1,100))/8)**2==Q(1,40000)
    M=(D+1)//2
    assert M==2+sum(3**j for j in range(1,k))
    for j in range(M+1):
        if comb(M,j)%3:
            assert all(j//(3**l)%3<=1 for l in range(1,k))
    print("short modulus",m,"PASS, rational gap",gap)
