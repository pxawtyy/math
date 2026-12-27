"""Rational bounds and finite tests for Erdos28-Prefix-Barrier.tex.
Standard library only. Execute with python -B, assertions enabled.
These checks do not certify the asymptotic theorems by themselves.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in forbidden
        if isinstance(node, ast.ImportFrom):
            assert node.module not in forbidden
        if isinstance(node, (ast.Name, ast.alias, ast.Attribute)):
            word = getattr(node, "id", getattr(node, "name", getattr(node, "attr", "")))
            assert not set(word.split(".")) & forbidden
    print("[AST] rational arithmetic only")


def constants():
    # Machin's identity and alternating arctangent series.
    def atan_inv(d):
        s = sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(12))
        return s, s+Q(1, 25*d**25)

    a,b = atan_inv(5)
    u,v = atan_inv(239)
    pi_lo, pi_hi = 16*a-4*v, 16*b-4*u
    # log(4) = 4 atanh(1/3), with geometric remainder.
    L = 4*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(16))
    U = L+4*Q(1,33*3**33)*Q(9,8)
    low, high = Q(1423,100), Q(1425,100)
    assert low*U < 2*pi_lo**2 < 2*pi_hi**2 < high*L
    exp_lo = sum(low**j*Q(1,factorial(j)) for j in range(65))
    sinh_lo = (exp_lo-1)*Q(1,2)
    ratio, loss = Q(1,800), Q(88,10000)
    assert 2 < exp_lo*ratio**2
    assert 4*high < loss**2*(1-ratio)**2*sinh_lo

    # Positive integrals from the geometric series and arcsine.
    tri = sum(2*Q(3,5)**(2*j+1)*Q(2,(2*j+1)*(2*j+2)*(2*j+3))
              for j in range(10))
    assert 2*(1-loss)*tri > 3*U*Q(99,500)
    series = [Q(comb(2*k,k), 4**k*(2*k+1)) for k in range(10)]
    total = Q(0)
    for j,k,l in product(range(10),repeat=3):
        power = 2*(j+k+l)+3
        total += series[j]*series[k]*Q(3,5)**power*Q(1,power)
    assert (1-loss)*16*total > Q(41,1000)*9*pi_hi*U

    # Prefix ratio. The stationary point is sqrt(18/5).
    slope = Q(3,20)
    A = Q(16,27)-slope*Q(8,3)
    assert A>0 and A**2 > Q(18,5)*Q(1,100)
    assert Q(16,27)+Q(4**3,72) > slope*(Q(8,3)+4)
    assert Q(16,27)+Q(16,9) > slope*(Q(8,3)+8)
    assert 9*Q(3,20) > 4*pi_hi**2*Q(34,1000)
    assert 9*Q(99,500) > 4*pi_hi**2*Q(45,1000)
    print("[Profiles] prefix > 3/20, Abel > 99/500, Gamma loss < 88/10000")
    print("[No coverage] Abel ratios below 1959/1000 and 1955/1000")

    D, c = 10**6,10**28
    assert 1542*5*8*5 < D
    assert 1542*2*2*4 < D
    assert 3*(c-D-2) > 40*(3*D)**4+2*c
    print("[Basis] variance deficit at least c/20 for c >= 10^28")


def graph_checks(p):
    field = range(p)
    for d,e in product(field,repeat=2):
        if not (d or e):
            continue
        fibers = Counter((x*x*pow(y,-1,p)-(x+d)**2*pow(y+e,-1,p))%p
                         for x,y in product(field,repeat=2) if y and (y+e)%p)
        assert max(fibers.values()) <= 2*p
    count = 0
    for a in range(1,p):
        for s,t in product(field,repeat=2):
            points = [p*x+(a*(x-s)**2+t)%p for x in field]
            pairs = Counter()
            diff = {}
            for i,j in product(points,repeat=2):
                x,y = divmod(i,p)
                z,w = divmod(j,p)
                pairs[i+j,(y+w)//p] += 1
                if i!=j:
                    u,v = (z-x)%p,(w-y)%p
                    r = (v*pow(2*a*u,-1,p)-u*pow(2,-1,p))%p
                    assert (x,y)==((s+r)%p,(t+a*r*r)%p)
                    assert (u,v) not in diff
                    diff[u,v] = x,y
            assert max(pairs.values()) <= 2
            assert sum(v*v for v in pairs.values())==2*p*p-p
            assert len(diff)==p*(p-1)
            # For two different carries the lift constraints must
            # reproduce exactly the ordered cross-carry multiplicity.
            cross = 0
            for (u,v),(x,y) in diff.items():
                for e in (-1,1):
                    if (u+e)%p==0:
                        continue
                    xx,yy = diff[(u+e)%p,v]
                    cross += ((x+u)//p==(xx+u+e)//p and
                              (yy+v)//p-(y+v)//p==e)
            assert cross==2*sum(pairs[n,0]*pairs[n,1] for n in range(2*p*p))
            count += 1
    print("[Digit graph]",p,count,"graphs, all fibers and carry splits")


def coverage(p):
    squares = {x*x%p for x in range(p)}
    d = next(j for j in range(3,p-2) if (1-j*j)%p not in squares)
    b,c = pow(1+d,-1,p),pow(1-d,-1,p)
    assert all((u+v)%p for u,v in product((1,b,c),repeat=2))
    vertical = []
    for h in range(p):
        table = {}
        for a1,a2 in ((1,1),(b,c)):
            for x in range(p):
                z = (h-x)%p
                y,w = a1*x*x%p,a2*z*z%p
                table[(y+w)%p] = x,y,z,w
        assert len(table)==p
        vertical.append(table)
    tested = 0
    for U in range(2*p+2, 4*p+2):
        for V in range(p):
            x,y,z,w = vertical[U%p][V]
            j,rem = divmod(U-x-z,p)
            ell = -((y+w)//p)
            assert rem==0 and 0<=j<=256 and -1<=ell<=0
            assert p*U+V==p*x+y+p*z+w+j*p*p+ell*p
            tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    audit()
    constants()
    for prime in (3,5,7,11,13):
        graph_checks(prime)
    print("[Coverage]",sum(coverage(p) for p in (11,13,17,19,23,29,31,61,101)))
    print("PASS")
