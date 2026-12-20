"""Exact moment and valuation-grade checks for period six."""
from itertools import combinations
from math import prod
from sympy import Poly, QQ, factorint, invert, symbols

x = symbols("x")
phi = Poly(x*x-x+1, x, domain=QQ)
zero = Poly(0, x, domain=QQ)
pairs = [(a,b) for h in (1,2)
         for a,b in combinations(combinations(range(1,6),h),2)]
expected = [set(), {13,37,61}, set()]
if not __debug__:
    raise RuntimeError("Assertions required")

for r in range(3):
    values = {j: Poly(x**((-2*r*j)%6), x, domain=QQ)
              * invert(Poly(1-x**j,x,domain=QQ),phi)%phi for j in range(1,6)}
    exceptional, norms = set(), set()
    for a,b in pairs:
        d = 6*(sum((values[j] for j in a),zero)-sum((values[j] for j in b),zero))
        A,B = d.nth(0),d.nth(1)
        assert A.q == B.q == 1
        n = int(A*A+A*B+B*B)
        norms.add(n)
        if n:
            exceptional.update(q for q in factorint(n) if q%24==13)
    assert exceptional == expected[r]
    print(r, sorted(norms), sorted(exceptional))

# p=13 is also a representative for the identities that persist in
# all characteristics: the r=0 square gap and r=2 derivative gap.
for p,r in [(13,0),(13,1),(37,1),(61,1),(13,2)]:
    roots = [z for z in range(p) if (z*z-z+1)%p == 0]
    assert len(roots)==2
    for z in roots:
        u = {j: pow(z,-2*r*j,p)*pow(1-pow(z,j,p),-1,p)%p for j in range(1,6)}
        du = {j: pow(z,(1-2*r)*j,p)*pow(1-pow(z,j,p),-2,p)%p for j in range(1,6)}
        counts = [0,0]
        for a,b in pairs:
            def gap(table):
                return (sum(table[j] for j in a)-sum(table[j] for j in b))%p
            if gap(u):
                continue
            if gap({j:u[j]**2 for j in u}):
                counts[0]+=1
                continue
            assert sorted(u[j] for j in a)==sorted(u[j] for j in b)
            assert gap(du)
            counts[1]+=1
        assert counts=={(13,0):[1,0],(13,1):[1,4],(37,1):[1,0],
                        (61,1):[1,0],(13,2):[0,4]}[p,r], (p,r,z,counts)
        print(p,r,z,counts)

for b in range(4):
    ell = lambda t: (-b-t)%4
    allowed = lambda t: {ell(t),(ell(t)+1)%4}
    assert (2*b-ell(1))%4 not in allowed(2)
    assert (-3*(b+1)-ell(1)-ell(2))%4 not in allowed(3)
    grade2 = (-ell(1))%4
    assert grade2 != (-3*(b+2))%4
    assert (grade2-ell(2)-ell(3))%4 not in allowed(4)
print("PASS")
