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

from itertools import product
# q=2^(12+440L) and m=2^34 L. All comparisons after division by L>=1.
H=4096
assert 12+11*40==12+440
assert Q(1,1024)<Q(1,1000)
assert Q(1,500*8)==Q(1,4000)
assert Q(2**34,4000)-H*(12+440)>2
assert 34+2<40
assert 4<2**3
# E exp(-Z) <= exp(-(1-exp(-1))*E Z), with 1-exp(-1)>5/8.
assert 1+1+Q(1,2)+Q(1,6)+Q(1,24)>Q(8,3)
assert Q(5,8)-Q(1,2)==Q(1,8)
print("sample, depth and shattering bounds PASS")
# Partial shattering counts and splitting at every coordinate for 3 rows.
def shattered(cols,rows):
    out=set()
    for mask in range(1<<len(rows)):
        sub=tuple(r for i,r in enumerate(rows) if mask>>i&1)
        words={tuple(c[r] for r in sub) for c in cols if all(c[r]!=2 for r in sub)}
        if len(words)==2**len(sub):
            out.add(sub)
    return out
from itertools import combinations
v=list(product(range(3),repeat=3))
for cols in combinations(v,3):
    rows=(0,1,2)
    s=shattered(cols,rows)
    for r in rows:
        rest=tuple(i for i in rows if i!=r)
        a,b=[shattered([c for c in cols if c[r]==value],rest) for value in (0,1)]
        assert a|b<=s
        assert all(tuple(sorted(z+(r,))) in s for z in a&b)
        assert len(s)>=len(a)+len(b)
print("partial-word recursion PASS")

# Reverse direction for k>=2 and log_2 N in [4000k,4000(k+1)).
assert Q(1,4)+Q(440,4000)<Q(3,8)
assert Q(1,2)+1000*Q(3,2)+440<2000
assert Q(2**36,4000)-H*2000>2
assert 36+2<40 and 36+2+1==39
assert Q(39,4000)<Q(1,20)
assert Q(9,10)-Q(17,20)==Q(1,20)
assert Q(3,4)<Q(17,20)
print("logarithmic dimension and multiplicity PASS")
