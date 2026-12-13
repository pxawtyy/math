"""Exact cyclotomic checks for M18 in period six."""
from itertools import combinations
from sympy import Poly, QQ, invert, symbols
x = symbols("x")
cyclotomic = Poly(x*x-x+1, x, domain=QQ)
zero = Poly(0, x, domain=QQ)
expected = {
    0: ({0,3,12,27,48,75,108,147,192}, {(2,(1,5),(2,4))}),
    1: ({3,12,27,39,48,75,84,108,111,144,171,183,192}, set()),
}
if not __debug__:
    raise RuntimeError("Assertions required")
for residue, (expected_norms, expected_ties) in expected.items():
    values = {j: Poly(x**((-2*residue*j)%6),x,domain=QQ)
              *invert(Poly(1-x**j,x,domain=QQ),cyclotomic)%cyclotomic
              for j in range(1,6)}
    norms, ties = set(), set()
    for size in (1,2):
        for left,right in combinations(list(combinations(values,size)),2):
            diff = sum((values[j] for j in left),zero)-sum((values[j] for j in right),zero)
            a,b = (6*diff).nth(0), (6*diff).nth(1)
            assert a.q==b.q==1
            norms.add(a*a+a*b+b*b)
            if not diff:
                ties.add((size,left,right))
    assert norms==expected_norms and ties==expected_ties
    if residue==0:
        assert (values[1]**2+values[5]**2-values[2]**2-values[4]**2)%cyclotomic==Poly(-QQ(4,3),x,domain=QQ)
    print("PASS:",residue,sorted(norms),sorted(ties))
