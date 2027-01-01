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

from math import isqrt
from pathlib import Path
import runpy
# Recover the exact finite minimax comparison from its independent verifier.
sibling=Path(__file__).resolve().parents[1]/"ternary_peaks"/"verify_ternary_peaks.py"
proof=runpy.run_path(str(sibling))
assert Q(proof['six'],4*proof['B'])>Q(523205,100000)
r=Q(isqrt(3*10**16),10**8)
assert r*r<3
M2=Q(16**2,243)*(2+r)**2
assert Q(9,8)**2*M2>Q(4309,1000)**2
assert Q(27*6,64)*M2>8*Q(4309,1000)
assert (4+2)//3==2 and (8+2)//3==3
print("moving trees PASS")

# Frobenius digit and support counts for the progression refinement
for i in (5,6):
    m=(3**i+1)//2
    def digits(n):
        return [(n//3**j)%3 for j in range(i)]
    assert digits(m)==[2]+[1]*(i-1)
    assert max(sum(digits(k)) for k in range(m)
               if all(a<=b for a,b in zip(digits(k),digits(m))))==i
assert (3**6+1)//2==(3**5+1)//2+3**5
for j in range(243):
    for b in (0,1):
        assert sorted(h%3 for h in range(6) if (j+243*h)%2==b)==[0,1,2]
print("progression refinement PASS")
