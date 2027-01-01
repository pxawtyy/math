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

c=Q(1093697618,10**9)
root=Q(1046,1000)
assert root**2>c
gamma=12-(8-c)**2/4
assert gamma/12>Q(6312237,10**9)
def margin(a):
    v0=Q(186,100)
    k=c-a*root/v0
    assert 0<k<2
    return 12-(8-k)**2/4+a*a-a*root*v0
assert margin(Q(39,2000))>0
assert margin(Q(1,64))>Q(12,1000)
assert Q(1,64)**2==Q(1,4096)
assert Q(39,4000)**2*4>Q(38,100000)
assert 4*Q(39,4000)**4>Q(36,10**9)
for r in (2,4,6,8):
    for b in range(2):
        v=r-2*b
        err=(r==2)*b+(r==8)*(1-b)
        assert (v-2)*(v-6)==12*err-4*(v==4)
print("spectral separation PASS",gamma/12,margin(Q(1,64))/12)
