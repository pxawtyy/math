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

from math import factorial

def exp_upper(x,n):
    assert n+2>x
    return (sum(Q(x**j,factorial(j)) for j in range(n+1))
            +Q(x**(n+1),factorial(n+1))/(1-Q(x,n+2)))
assert exp_upper(5,18)<150
assert Q(17,4)**2 < Q(83,100)**2*27
assert Q(9,10)-Q(83,100)==Q(7,100)
assert Q(7,100*150)>Q(1,2200)
# Population of the short interval and square-root integral.
assert Q(44,100)**2<Q(2,10) and Q(13,100)**2>Q(16,1000)
assert Q(44-13,100)>Q(3,10)
assert Q(3162,1000)**2<10 and Q(3017,1000)**2>Q(91,10)
assert 2*Q(3162-3017,1000)*Q(14,10)/2>Q(1,5)
assert Q(14,10)**2<2 and 13**2>160
# Net gain after the tail and the two cross terms.
k=Q(3,10*2200**2)
assert Q(3,4)-208*k>Q(7,10)
margin=k/5-Q(17,10**11)-Q(8,10**9)
assert margin>Q(3,10**9)
assert 8**2*Q(17,4)<17**2
print("tail margin",margin)
# Cardinality of the discarded dilations.
# log(10) < 7/3 by the lower Taylor sum.
assert sum(Q(7,3)**j/factorial(j) for j in range(8))>10
n=10**45
assert (Q(n,10**9))**2>64*n*(107*10**23+1)
assert n<10**46
# Tighter bound on powers of three. The row sum is 2+sqrt(3)<4.
m=10**21
assert Q(m,10**9)**2>64*m*4
assert 3**47>=10**22
print("mixed uniqueness PASS")
# Two large coprime coefficients: finite averages
assert Q(3,8)>208*k
assert Q(41,10)**2>16 and 9**2<91
assert Q(29,100)*(Q(7,5)-Q(41,10*9))/5>Q(1,20)
assert 2*Q(7,3)<5
exp_lower=sum(Q(5**j,factorial(j)) for j in range(13))
assert k/20-Q(81,10**11)-17/exp_lower**5>Q(5000,10**13)
print("uniform two-coefficient bound PASS")
