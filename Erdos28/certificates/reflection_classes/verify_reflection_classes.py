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

# The profile has 61 equal small weights, four intermediate,
# eight of size 1/9 and eight of size 2/9.
U=5
b=Q(796,22875)
assert 61*b+4*Q(79,1500)+8*Q(1,9)+8*Q(2,9)==U
s=61*b
a=9*61*b*b/U
V=3*s*s/U+4*a/9-a*a
W=9*U-16-U**2
eps=Q(1483,100000)
z=2*s-U*a-18*eps
assert V>0 and W>0 and z>0 and z*z>V*W
assert sum(Q(6**i,__import__('math').factorial(i)) for i in range(16))>400
assert (eps-Q(1,400))/6>Q(1,500)
print("profile PASS", "s",s,"a",a,"V",V,"squared gap",z*z-V*W)
# If max B_j <= 1/5 and s sqrt(d) >= 5.
assert (Q(9,5)-Q(1,50))**2>3+Q(4,25)
print("small-class bound PASS")
