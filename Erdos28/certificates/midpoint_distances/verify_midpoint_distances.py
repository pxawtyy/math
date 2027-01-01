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

from itertools import combinations
from math import prod

# Scalar identities at the four possible unordered counts.
for k in range(1,5):
    a,b=int(k==2),int(k==3)
    assert k*(k-1)==4*k-4-2*(a+b)
    assert k*(k-1)*(k-2)==8*(k-1)-8*a-10*b
    assert prod(k-i for i in range(4))<=8*(k-1)
    assert 4*k*k+2*k<=22*k-16
assert Q(15,4)**2/26==Q(225,416)>Q(16,37)
p=[Q(339,416),Q(0),Q(23,416),Q(54,416)]
def moment(i):
    return sum(w*prod(k-h for h in range(i)) for k,w in enumerate(p,1))
l=moment(1)
assert moment(0)==1 and l==Q(3,2)
a,b=moment(2)-l*l,moment(3)-l**3
assert (a,b)==(Q(-75,208),Q(15,208))
assert (a*a+b*b)==Q(225,416)*(l-2)**2
# 27 x^4 - 256(x-1) = (3 x - 4)^2 (3 x^2 + 8 x + 16)
def mul(a,b):
    return [sum(x*y for i,x in enumerate(a) for j,y in enumerate(b) if i+j==k)
            for k in range(len(a)+len(b)-1)]
assert mul([16,-24,9],[16,8,3])==[256,-256,0,0,27]
assert Q(24,9)==Q(27,32)*Q(4,3)**4
# 121 x^2 - 16 (22 x - 16) = (11 x - 16)^2.
assert mul([-16,11],[-16,11])==[256,-352,121]
alpha=Q(1,128)-Q(11,4*10**6)
assert alpha>Q(39,5000)
assert alpha**2*Q(16,121)>Q(1,130000)
assert Q(27,32)<Q(49,50)*prod(range(122,126))*alpha**4
assert Q(49,50)<Q(99,100)*Q(99,100)
print("scalar, sharp constants and separated bins PASS")
# Finite checks of the midpoint injection with both parities of the step.
from collections import Counter
for mask in range(1<<9):
    A=[a for a in range(9) if mask>>a&1]
    for d in range(1,6):
        for base in range(d):
            pairs=[[(a,n-a) for a in A if a<=n-a and n-a in A] for n in range(base,17,d)]
            f=Counter((y-x,i%2) for i,row in enumerate(pairs) for x,y in row)
            u=Counter()
            for (b,j),z in f.items():
                u[b]+=z
            assert sum(comb(c,2) for c in f.values())<=sum(2*comb(len(row),2)+len(row) for row in pairs)
            assert sum(c*c for c in u.values())<=sum(4*len(row)**2+2*len(row) for row in pairs)
print("midpoint check PASS")
