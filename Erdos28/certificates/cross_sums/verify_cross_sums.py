"""Exact checks for Erdos28-Cross-Sums.tex. Python 3.10+, standard library.
Run: python -B verify_cross_sums.py
The limiting arguments in the note are analytic proofs, not enumerations.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def audit():
    source = Path(__file__).read_text(encoding="utf-8-sig")
    tree = ast.parse(source)
    banned = {"float", "float64", "scipy", "numpy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in banned
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not set(name.split(".")) & banned
        if isinstance(node, ast.ImportFrom):
            assert node.module not in banned
        assert not isinstance(node, ast.Div)
    print("[AST] exact arithmetic only, no true division")


def sums(x, y, sign=1):
    return Counter(i + sign * j for i in x for j in y)


def norm2(c):
    return sum(t * t for t in c.values())


def masks(n):
    return [tuple(i for i in range(n) if (b >> i) & 1) for b in range(1 << n)]


def energy_side(x, n):
    small = tuple(i for i in x if i < n)
    d = sums(small, x, -1)
    e = norm2(sums(small, x))
    assert norm2(d) == e
    masses = [sum(v for k, v in d.items() if abs(k) < h) for h in range(1, n + 1)]
    assert sum(Q(t * t, h * h) for h, t in enumerate(masses, 1)) <= 8 * e
    return small, masses


def finite_counts():
    count = 0
    for n in (1, 2, 3, 4):
        all_sets = masks(2 * n)
        cached = {x: energy_side(x, n) for x in all_sets}
        for x, y in product(all_sets, repeat=2):
            # Outside [0,2N) the two factors are empty in this finite test.
            r = sums(x, y)
            small, masses = cached[y]
            b = len(small)
            z = 4 * n - len(r)
            e = z + sum((v - 1) ** 2 for v in r.values())
            d = sums(x, small, -1)
            f = sum(v - 1 for v in d.values())
            assert z + f <= e
            assert sum(v * (v - 1) for v in d.values()) == sum(
                v * (v - 1) for v in sums(x, small).values())
            chosen = {i + j: (i, j) for i in x for j in y}
            displacement = positive = 0
            for h, mass in enumerate(masses, 1):
                incoming = Counter()
                for c in small:
                    if (p := chosen.get(c + h - 1)) is not None:
                        i, j = p
                        assert i == c + h - 1 - j
                        incoming[j] += 1
                        displacement += c - j
                assert all(v <= d[h - 1 - j] for j, v in incoming.items())
                assert displacement <= n * b * (z + f)
                ux = sum(max(0, h - i) for i in x)
                uy = sum(max(0, h - i) for i in y)
                positive = sum(max(0, h - chosen[c + s][0])
                               for c in small for s in range(h) if c + s in chosen)
                assert ux * mass >= positive
                assert 2 * positive >= b * (h * (h + 1) - 2 * (h + n) * e)
                assert 3 * ux * uy <= h * h * (3 + 2 * h + 3 * e)
            count += 1
    print(f"[F] {count} ordered pairs of sets, transport, excess, wedge, Hardy")


def weighted_isometry():
    count = 0
    all_sets = masks(5)
    for x, y in product(all_sets, repeat=2):
        raw = sums(x, y)
        for base in (Q(1, 2), Q(2, 3), Q(7, 8)):
            r = Counter({i: v * base ** i for i, v in raw.items()})
            d = Counter()
            for i in x:
                for j in y:
                    d[i - j] += base ** (i + j)
            assert norm2(r) == norm2(d)
            for u in range(1, 10):
                sr = sum(v * r[k + u] for k, v in r.items())
                sd = sum(v * d[k + u] for k, v in d.items())
                assert sr == sd
                count += 1
    print(f"[D] {count} exact weighted shift comparisons")


def constants():
    # Logarithmic inequality, including the last normalization.
    assert Q(1, 2) - Q(2, 100) == Q(12, 25)
    assert Q(12, 25) ** 2 >= (Q(2, 3) + Q(1, 100)) * Q(1, 3)
    assert Q(99, 401) >= Q(12, 25) ** 2
    assert Q(12, 25) * Q(1, 3) * Q(1, 8) * Q(1, 2) == Q(1, 100)
    assert 11 ** 2 == 121
    # Moment test. Once the powers 2*j*M cancel, (L0+1)*16 <= 2**(M+4)
    # follows from L0+1 <= 2**M and M=4*(L0+1).
    for l0, j in product((1, 4, 32, 512), (5, 8, 21)):
        m = 4 * (l0 + 1)
        p = 2 * j * m + m + 4
        assert (l0 + 1) * 2 ** (p + 2 * j * m + 2) <= 4 ** (p - 1)
        assert 2 ** (2 * m) * 2 ** (p + 2 * j * m + 2) == 2 ** (p + 2 * j * m + 2 * m + 2)
    # Schur bound after deleting offsets, mass transfer, scale choices.
    assert 8 ** 2 * 6 * 4 ** 2 < 128 ** 2
    assert Q(7, 9) * (2 - Q(1, 8)) - Q(1, 8) > 1
    assert Q(10, 64) + Q(16, 64) + Q(1, 4) < 1
    assert Q(2, 128) == Q(1, 8) ** 2
    # The positive-radius iteration in the continuum argument.
    for i in range(100):
        d = Q(1, 2 ** (i + 1))
        h = d * Q(1, 4)
        assert 2 * Q(1, 32 * 3 ** i) <= h * Q(1, 2)
        assert 3 * h == d - h
        assert (1 + Q(1, 2 ** i)) - (1 + Q(1, 2 ** (i + 1))) == d
    print("[C] rational constants and powers checked")


def polynomial_atoms():
    count = 0
    for roots in ((), (Q(1, 4),), (Q(3, 8), Q(7, 8)), (Q(3, 4),) * 4):
        bound = 4 ** len(roots)
        coeff = [1]
        for w in roots:
            for _ in range(2):
                tmp = [0] * (len(coeff) + 1)
                for i, a in enumerate(coeff):
                    tmp[i] -= w * a
                    tmp[i + 1] += a
                coeff = tmp
        assert sum(map(abs, coeff)) <= bound
        for v in (Q(i, 32) for i in range(33)):
            val = sum(t * v ** j for j, t in enumerate(coeff))
            exact = 1
            for w in roots:
                exact *= (v - w) ** 2
            assert val == exact
            count += 1
    print(f"[P] {count} rational polynomial tests with multiplicity")


def modular_prefixes():
    # A nontrivial finite modular tiling, with an initial hole at 1.
    prefixes = [((0,), (0,), 1), ((0, 3), (0, 2), 4),
                ((0, 2, 4), (0, 3), 6)]
    count = 0
    for x0, y0, m0 in prefixes:
        assert all(v == 1 for v in Counter(
            (x + y) % m0 for x in x0 for y in y0).values())
        assert len(x0) * len(y0) == m0
        for digits in product((2, 3, 4), repeat=5):
            x, y, m = x0, y0, m0
            for i, k in enumerate(digits):
                prev = m
                if i % 2 == 0:
                    y = tuple(b + j * m for j in range(k) for b in y)
                else:
                    x = tuple(a + j * m for j in range(k) for a in x)
                m *= k
                assert len(x) * len(y) == m
                if i >= 2 and i % 2 == 0:
                    lo = min(m - 2 * max(x), prev - 2 * max(y) - 1) - 1
                    sx = {n % m for n in sums(x, x)}
                    sy = {(n + 1) % m for n in sums(y, y)}
                    assert all(m - l not in sx | sy for l in range(1, lo + 1))
            assert len(sums(x, y)) == m
            assert max(sums(x, y).values()) == 1
            # Reflection of the full digit products with residues fixed to 0.
            a = tuple(u for u in x if u % m0 == 0)
            b = tuple(u for u in y if u % m0 == 0)
            assert sums(a, a)[max(a)] == len(a)
            assert sums(b, b)[max(b)] == len(b)
            assert len(a) * len(b) * m0 == m
            count += 1
    print(f"[M] {count} digit systems, modular holes and reflection")


def phase_returns():
    # Exact pigeonhole estimate for the simultaneous shifts in Theorem 3.5.
    tested = 0
    for side, d, modulus, q in product((2, 3, 4), (1, 2), (5, 13), (1, 2, 7)):
        boxes = side ** d
        for size in (2 * boxes, 3 * boxes + 1):
            for a in product(range(4), repeat=d):
                pos = [tuple((q * k * u) % modulus for u in a)
                       for k in range(size)]
                box = [tuple(side * w // modulus for w in point) for point in pos]
                shifts = set()
                same = 0
                for i in range(size):
                    for j in range(i):
                        if box[i] == box[j]:
                            same += 1
                            shifts.add(q * (i - j))
                            assert all(abs(x - y) * side < modulus
                                       for x, y in zip(pos[i], pos[j]))
                assert (2 * same + size) * boxes >= size ** 2
                assert 4 * boxes * len(shifts) >= size
                tested += 1
    print(f"[S] {tested} simultaneous phase-return counts")


def digit_support():
    # Count distinct self-sums, not their multiplicities.
    for depth in range(1, 9):
        x = (0,)
        for _ in range(depth):
            x = tuple(4 * a + b for a in x for b in (0, 1))
        y = tuple(2 * a for a in x)
        assert len(sums(x, x)) == len(sums(y, y)) == 3 ** depth
        assert sums(x, y) == Counter(range(4 ** depth))
    # 3 log_4(3)>2, used in the interval-count estimate.
    assert 3 ** 3 > 4 ** 2
    print("[H] base-four self-sum supports through depth eight")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    audit()
    constants()
    polynomial_atoms()
    finite_counts()
    weighted_isometry()
    modular_prefixes()
    phase_returns()
    digit_support()
    print("PASS")
