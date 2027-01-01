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
