"""Exact finite checks for Erdos28-Gowers-Patterns.tex. Python 3.10+.
Run with assertions enabled. The analytic arguments are not formalized.
"""
import ast
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path

C = Q(2187, 2000)
B = Q(3, 5)
BANDS = ((2, 6), (4, 8), (6, 12), (8, 14), (10, 16), (12, 18))


def exact_only():
    assert __debug__
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    for x in ast.walk(tree):
        assert not isinstance(x, ast.Div)
        if isinstance(x, ast.Constant):
            assert type(x.value).__name__ != "float"
        assert getattr(x, "id", "") != "float"
    print("[AST] no floating-point constants, casts or true division")


def chord(interval):
    l, u = interval
    z = (l + u - C) * Q(1, 2)
    g = l*u - z*z
    assert 2*z+C == l+u
    for r in range(0, 21):
        assert (r-z)**2-C*r == (r-l)*(r-u)-g
    return z, g


def margin(i, j, m, t):
    v, g = chord(i)
    w, h = chord(j)
    z = v + t*(w-v)
    return (4*m-B)*(g + t*(h-g)+(m-z)**2) - B*t*(1-t)*(v-w)**2


def bernstein2(f):
    a, y, b = (f(Q(i, 2)) for i in range(3))
    return a, 2*y-(a+b)*Q(1, 2), b


def bernstein3(f):
    a, y, z, b = (f(1+Q(19*i, 3)) for i in range(4))
    u, v = 27*y-8*a-b, 27*z-a-8*b
    return a, (2*u-v)*Q(1,18), (2*v-u)*Q(1,18), b


def split(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a+b)*Q(1,2) for a,b in zip(row, row[1:])]
    return left, right[::-1]


def transpose(a):
    return list(zip(*a))


def certify(a, depth=0):
    low = min(map(min, a))
    if low > Q(2, 5):
        return 1, depth, low
    assert depth < 24
    children = transpose([split(r) for r in a])
    checks = [certify(transpose(c), depth+1) for c in children]
    return (sum(n for n,_,_ in checks), max(d for _,d,_ in checks),
            min(l for _,_,l in checks))


def margins():
    checks = []
    # Row index is t, column index is the rescaled m.
    for i,j in combinations_with_replacement(BANDS, 2):
        rows = [bernstein3(lambda m: bernstein2(
            lambda t: margin(i, j, m, t))[a]) for a in range(3)]
        checks.append(certify(rows))
    print("[Bernstein] pairs", len(checks), "leaves", sum(a for a,_,_ in checks),
          "depth", max(d for _,d,_ in checks), "minimum coefficient",
          min(l for _,_,l in checks))
    assert margin(BANDS[0],BANDS[2],Q(419,100),Q(151,1000)) < Q(7,16)
    # The mean-square projection matters for the pair [2,6], [6,12].
    t = Q(1,4)
    m = 2+4*t
    z = (1-t)*chord(BANDS[0])[0]+t*chord(BANDS[2])[0]
    old = margin(BANDS[0],BANDS[2],m,t)-(4*m-B)*(m-z)**2
    assert old < 0
    print("[Mean term] without projection at t=1/4, m=3", old)


def admissible(u,v):
    return not any(a <= u and v <= b for a,b in BANDS)


def ranges():
    levels = tuple(range(2,20,2))
    edges = {(u,v) for u,v in combinations(levels, 2) if admissible(u,v)}
    for i in range(1,1<<len(levels)):
        s = [n for j,n in enumerate(levels) if i & (1<<j)]
        if not any(pair in edges for pair in combinations(s,2)):
            assert any(a <= min(s) <= max(s) <= b for a,b in BANDS)
    assert {e for e in edges if e[1]<=8} == {(2,8)}
    assert all(u<=6 and v>=8 for u,v in edges if v<=14)
    assert all((v+u-C)>0 and (v+u-C)**2>4*v*u for u,v in edges)
    assert all(v-u>=6 for u,v in edges)
    assert all((v-u-1)**2 != 4*u for u,v in combinations(range(2,401,2),2))
    print("[Intervals] 511 nonempty subsets,",len(edges),"separated pairs")
    for k in (9,11,13,15,17,19):
        print(k, sorted(e for e in edges if e[1]==k-1))


def cube(u, x, h):
    p = len(u)
    points = [x]
    for step in h:
        points += [(a+step)%p for a in points]
    return prod(u[i] for i in points)


def box():
    # Exhaustive real box identity before Schur's inequality.
    cases = 0
    for p in (3,5):
        for mask in range(1,1<<p):
            a = [i for i in range(p) if mask>>i & 1]
            d = [sum((x-h)%p in a for x in a) for h in range(p)]
            for bits in range(1<<p):
                u = [1-2*(bits>>i & 1) for i in range(p)]
                lhs = sum(u[(x+y+z)%p]*u[(xx+y+z)%p]*
                          u[(x+yy+z)%p]*u[(xx+yy+z)%p]
                          for x,xx,y,yy in product(a,repeat=4) for z in range(p))
                rhs = sum(d[h]*d[k]*cube(u,x,(h,k))
                          for x,h,k in product(range(p),repeat=3))
                assert lhs == rhs
                cases += 1
    print("[Box averaging] cases", cases)


def directions():
    # Use variables x, y, t_1, ..., t_m. y is the second start for q=2.
    targets, ordered_pairs = 0, 0
    for m in range(1, 10):
        for q in (2, 3):
            vectors = [tuple(z.count(i) for i in range(m+1))
                       for z in combinations_with_replacement(range(m+1), q)]
            forms = [(1, 0)+w[1:] for w in vectors]
            if q == 2:
                forms += [(0, 1)+w[1:] for w in vectors]
            for v in vectors:
                target = (1, 0)+v[1:]
                dirs = []
                for i, vi in enumerate(v):
                    for j in range(vi):
                        if i == 0:
                            dirs.append((q-j, 0)+(-1,)*m)
                        else:
                            dirs.append((-j, 0)+tuple(int(i == l)
                                                       for l in range(1,m+1)))
                if q == 2:
                    dirs.append((1, 0)+(0,)*m)
                assert len(dirs) == 3
                for w in forms:
                    values = [sum(a*b for a,b in zip(d, w)) for d in dirs]
                    if w == target:
                        assert all(1 <= x <= 3 for x in values)
                        targets += 1
                    else:
                        assert 0 in values
                        ordered_pairs += 1
    print("[Directions] targets", targets, "competitors", ordered_pairs)


def transfer():
    # Compare the powered inequality on small cyclic groups. No rounding.
    cases = 0
    for p in (3, 5, 7):
        for mask in range(1, 1<<p):
            a = [i for i in range(p) if mask>>i & 1]
            r = [sum((x-y)%p in a for y in a) for x in range(p)]
            m2 = Q(sum(x*x for x in r), p)
            for step in range(1, p):
                raw = [r[x]-r[x-step] for x in range(p)]
                height = max(1, *map(abs,raw))
                u2 = Q(sum(cube(raw,x,h) for x in range(p)
                           for h in product(range(p),repeat=2)), p**3*height**4)
                u3 = Q(sum(cube(raw,x,h) for x in range(p)
                           for h in product(range(p),repeat=3)), p**4*height**8)
                assert 0 <= u2 <= 1 and 0 <= u3 <= 1
                assert u3**8 <= 2**8*m2**4*u2
                cases += 1
    print("[Transfer] shifted convolution examples", cases)


if __name__ == "__main__":
    exact_only()
    margins()
    ranges()
    box()
    directions()
    transfer()
    print("PASS")
