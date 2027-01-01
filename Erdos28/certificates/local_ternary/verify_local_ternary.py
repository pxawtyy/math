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

def digit_sum(x):
    return 0 if not x else x%3 + digit_sum(x//3)

for D,l,max_digits in [(9,4,2),(27,2,3)]:
    m=(D+1)//2
    assert pow(2,m,3)*pow(l,m-1,3)%3==2
    assert digit_sum(m)==max_digits+1
    assert max(digit_sum(i) for i in range(m) if comb(m,i)%3)==max_digits
    assert all(comb(D,k)%3==0 for k in range(1,D))
    assert all((comb(k+D,i)-comb(k,i))%3==0 for k in range(D) for i in range(m))
    for k,i in product(range(D),range(m)):
        c=1
        a,b=k,i
        while a or b:
            c*=comb(a%3,b%3)
            a//=3
            b//=3
        assert (c-comb(k,i))%3==0
    assert m-1==sum(3**i for i in range(max_digits))
    for b in range(3):
        for a in (1,2):
            assert sorted((a*x+b)%3 for x in range(3))==[0,1,2]
    print(D,l,"digit and clearing tests PASS")
assert 8**2<4*27
for w in product(range(3),repeat=4):
    q=[*w]
    for i in range(4,27):
        q.append((2+q[i-1]+q[i-3]-q[i-4])%3)
    assert q[:9]*3==q and q[:9].count(2)>=2
for y in range(1,5):
    assert (y-1)*(4-y)==2*(y in [2,3])
print("run and factorial checks PASS")
