"""Exact finite checks for Erdos28-Shift-Bounds.tex. Python 3.10+.
Run with python -B verify_shift_bounds.py. No third-party dependencies.
These checks do not certify asymptotic statements by enumeration.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    banned = {"float", "float64", "numpy", "scipy"}
    for item in ast.walk(tree):
        assert not isinstance(item, ast.Div)
        if isinstance(item, ast.Constant):
            assert type(item.value).__name__ not in banned
        if isinstance(item, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(item, "id", getattr(item, "attr", getattr(item, "name", "")))
            assert not set(name.split(".")) & banned
        if isinstance(item, ast.ImportFrom):
            assert item.module not in banned
    print("[AST] exact arithmetic")


def constants():
    for k in (1, 2, 3, 4, 7, 9, 11, 20, 100):
        l = 64 * k ** 2
        m = 4 * l
        b = 32 * m
        c = Q(1, 8 * l)
        s = 16 * k * k // c + 1
        root_r = 128 * k * k // c
        r = root_r ** 2
        assert Q(2 * k ** 2, l ** 2) == c * Q(1, 4)
        assert Q(4 * k ** 2, l) == Q(1, 16)
        assert Q(7, 32 * l) > c
        assert s * c > 16 * k * k
        assert 8 * k * k * root_r <= c * r * Q(1, 4)
        for j in (5, 6, 15, 31, 64, 128):
            p = 4 * m * j
            top = p + 2 * m
            assert top <= 5 * m * j
            # The polynomial bound 2^w >= w^3 for w>=10 avoids huge powers.
            assert 2 ** 10 >= 10 ** 3 and 2 * 10 ** 3 >= 11 ** 3
            assert top ** 2 <= (b * j) ** 3
            assert 12 * k * k * top * 4 <= c * (16 * m * j) ** 3
            assert 14 * p == 56 * m * j
            assert p + 2 * m * j == 6 * m * j
            assert 2 * m + 1 < 2 * m * j and m < 2 * m
            assert 20 < 2 ** min(10, b * j)
        # Logarithmic scale recursion, using a reduced sample depth.
        depth = 7
        D = 2 * b * (3 * b) ** (depth - 1)
        assert Q(b, D) == Q(1, 2 * (3 * b) ** (depth - 1))
        for i in range(depth - 1):
            ji = 5 * (3 * b) ** i
            assert ji * 3 * b > 2 * ji * b + 5
    print("[C] moment, spacing, mass and exponent constants")


def energy(f):
    return sum(a * a for a in f.values())


def difference_norm(f, u):
    return sum((f.get(n + u, 0) - f.get(n, 0)) ** 2
               for n in set(f) | {t - u for t in f})


def exchange():
    count = 0
    sets = [tuple(i for i in range(5) if mask & (1 << i))
            for mask in range(32)]
    for x, y in product(sets, repeat=2):
        for a, b in ((1, 2), (2, 3), (5, 7)):
            # Common denominator b^8 removed before squaring.
            r, d = Counter(), Counter()
            for i, j in product(x, y):
                weight = a ** (i + j) * b ** (8 - i - j)
                r[i + j] += weight
                d[i - j] += weight
            assert energy(r) == energy(d)
            for u in range(1, 10):
                assert difference_norm(r, u) == difference_norm(d, u)
                count += 1
    print(f"[E] {count} weighted displacement identities")


def ordinary():
    count = 0
    for word in product(range(3), repeat=8):
        h = [sum(a != b for a, b in zip(word, word[u:])) for u in range(8)]
        d = [sum((a - b) ** 2 for a, b in zip(word, word[u:])) for u in range(8)]
        for u in range(1, 8):
            assert d[u] <= 4 * h[u]
            for i in range(1, 8 // u + 1):
                if i * u < 8:
                    assert h[i * u] <= i * h[u]
                    assert d[i * u] <= i * i * d[u]
                    count += 1
    print(f"[T] {count} ordinary-prefix bounds")


def spacing():
    count = 0
    for step, r in product(range(1, 17), range(1, 20)):
        row, col = Counter(), Counter()
        for v in range(-step, step + 1):
            if 2 * abs(v) < step:
                for i in range(1, r + 1):
                    row[v] += 1
                    col[v - i * step] += 1
        assert max(row.values()) <= r and max(col.values()) == 1
        count += 1
    print(f"[S] {count} incidence degree bounds")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    audit()
    constants()
    exchange()
    ordinary()
    spacing()
    print("PASS")
