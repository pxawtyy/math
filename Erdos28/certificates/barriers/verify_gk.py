"""Run python -B verify_gk.py with g++ available. All counts are exact.
The data contain witnesses, never optimization bounds from a heuristic.
"""

import ast
import json
import subprocess
import tempfile
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import sympy as sp
from mpmath import iv

from verify_controls import counts, old, phase, witnesses

iv.dps = 50
HERE = Path(__file__).resolve().parent
PAIRS = [(17, 8), (53, 14), (61, 15), (233, 29), (673, 49), (701, 50)]
EXPECTED = [
    (0, 1, 0, 0, 3, 8),
    (4, 0, 4, 0, 2, 7),
    (0, 0, 0, 0, 1, 6),
    (0, 0, 0, 0, 1, 6),
    (0, 1, 0, 0, 0, 6),
    (16, 0, 10, 12, 1, 7),
    (84, 31, 12, 132, 0, 6),
    (268, 12, 74, 176, 0, 8),
    (476, 71, 154, 448, 0, 8),
    (924, 57, 224, 728, 0, 8),
    (460, 94, 120, 460, 0, 10),
    (640, 61, 260, 380, 0, 8),
]


def audit():
    names = [
        "barriers_conservation",
        "mixed_phase",
        "incidence_tail",
        "q2_torus",
        "locked_budget",
        "e16_gram",
        "schatten_cone",
        "gram_exchange",
        "cone_range",
        "diffuse_gram",
        "island_bounds",
        "physical_island",
        "controls",
        "gk",
    ]
    banned = {"float", "float64", "numpy", "scipy"}
    for name in names:
        source = HERE / ("verify_" + name + ".py")
        for node in ast.walk(ast.parse(source.read_text(encoding="utf-8-sig"))):
            if isinstance(node, ast.Constant):
                assert type(node.value).__name__ not in banned | {"complex"}, source
            for key in ("id", "attr", "module", "name", "asname"):
                value = getattr(node, key, None)
                if isinstance(value, str):
                    assert not banned.intersection(value.split(".")), (
                        source,
                        node.lineno,
                    )
    print("PASS AST", len(names))


def score(p, A):
    k = len(A)
    assert len(set(A)) == k and 0 <= min(A) <= max(A) < p
    r = counts(p, A, A)
    d = counts(p, A, A, -1)
    u = [x - 3 - int(pow(h, p // 2, p) == 1) for h, x in enumerate(d[1:], 1)]
    assert u == u[::-1] and not sum(u)
    G = sum(x * x for x in u)
    S = sum(z * z for z, x in zip(u, d[1:], strict=True) if x in (3, 4))
    e = sum((x - 3) * (x - 4) for x in d[1:])
    v = sum(max(0, 1 - x, x - 7) ** 2 for x in r)
    assert G % 4 == 0 and 0 <= e <= 2 * G
    if not v:
        assert e + 4 * r.count(4) + 8 * (r.count(3) + r.count(5)) == 12 * k - 12
    return G, v, S, e, min(r), max(r)


def small():
    rows = [score(17, A) for A in combinations(range(17), 8)]
    assert len(rows) == 24310
    assert min(x[0] for x in rows) == 0 and min(x[0] for x in rows if not x[1]) == 4
    assert all(x[-1] == 8 for x in rows if x[0] == 0)
    # Check the cost charged for one or two new differences in the C++ proof.
    for d in range(20):
        for t in (1, 2):
            charge = (d >= 4) + (d >= 5) + (t == 2) * ((d >= 3) + (d >= 4))
            assert charge == sum(min(2, max(0, j - 4)) for j in range(d + 1, d + t + 1))
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "enum61.exe"
        subprocess.run(
            [
                "g++",
                "-O3",
                "-std=c++17",
                "-march=native",
                str(HERE / "enumerate_gk61.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        output = subprocess.check_output([str(exe)], text=True).splitlines()
        assert output == ["HIT 30484440041202f 16", "END 3894241768 1"]
    print("PASS exhaustive 17,61", output)


def exclusion():
    for p, k in PAIRS:
        assert sp.isprime(p) and 2 * k * (k - 1) == 7 * (p - 1) and p % 4 == 1
    assert [pow(2, p // 2, p) for p, k in PAIRS] == [1, 52, 60, 1, 1, 700]
    for p, k, factors in [
        (233, 29, {2: 4, 37: 1}),
        (673, 49, {2: 1, 3: 1, 317: 1}),
        (701, 50, {1987: 1}),
    ]:
        assert sp.factorint(((2 * k - 7) ** 2 - p) // 4) == factors
    assert sp.n_order(2, 673) == 48
    assert sp.n_order(1987, 701) == 175 and 50 % 175 not in (0, 1)
    assert sp.n_order(2, 233) == sp.n_order(37, 233) == 29
    H = {pow(2, i, 233) for i in range(29)}
    assert len(H) == 29 and max(counts(233, H, H, -1)[1:]) == 5
    print("PASS exact-profile exclusions")


def constants():
    assert iv.mpf("3.5") - 4 * iv.sqrt(12) / 10 > 2
    assert 4 * Q(1, 100) * Q(7 * 29, 2 * 28) < Q(1, 5)
    # Opposite N levels with both errors at most k/16.
    assert 51 / (29 * iv.sqrt(14)) - iv.mpf(1) / 8 > iv.mpf(1) / 3
    assert 1 / iv.sqrt(14) < iv.mpf(1) / 2
    assert 1 + 32 / iv.sqrt(14) < 10
    assert 9 * Q(5, 2) ** 4 < 400 and 400 * 16 * 7 < 50000
    # Range-free proof with t=k^(1/6)>=4, m<=t/2, sqrt(G)<t^3/64.
    assert Q(6, 7) + Q(2, 4096) + Q(2, 4096**2) < Q(15, 16) ** 2
    assert Q(2, 16 * 4**2) + Q(1, 2 * 64 * 8) < Q(1, 64)
    assert Q(1, 4**4) + Q(1, 4 * 64 * 4) < Q(1, 128)
    assert Q(4, 16) - Q(4, 64) - Q(4, 128) - Q(6, 4 * 4**4) > Q(2, 4096)
    # Two composite witnesses at 133 do satisfy the parameter equation.
    for p, A in witnesses():
        k = len(A)
        r = counts(p, A, A)
        assert (
            min(r) >= 1
            and max(r) <= 7
            and (not sp.isprime(p) or 2 * k * (k - 1) != 7 * (p - 1))
        )
    assert len(witnesses()) == 10 and all(
        2 * i * (i - 1) != 7 * 400 for i in range(402)
    )
    old.adversaries()
    print("PASS affine constants, exclusions, ten witnesses")


def doubling(p, k, h):
    # Normalize one start to 1. A nonsquare scaling switches the target.
    # Full nonzero orbits have length h and at most one fits.
    H = {pow(2, i, p) for i in range(h)}
    assert k <= h + 1
    assert len(H) == h and pow(2, h, p) == 1 and 2 * h > k and 1 < h
    cosets = sorted({frozenset(x * y % p for y in H) for x in range(1, p)}, key=min)
    assert sum(map(len, cosets)) == p - 1

    def blocks():
        for z in (0, 1):
            n = k - z
            base = {0} if z else set()
            if n == h:
                yield base | H
            if n == h + 1:
                for C in cosets:
                    if 1 not in C:
                        yield base | C | {1}
            if n < h:
                yield base | {pow(2, i, p) for i in range(n)}
            for a in range(1, n // 2 + 1):
                if n - a >= h:
                    continue
                first = base | {pow(2, i, p) for i in range(a)}
                second = [pow(2, i, p) for i in range(n - a)]
                for start in range(2, p):
                    A = first | {start * x % p for x in second}
                    if len(A) == k and sum(x * 2 % p not in A for x in A) == 2:
                        yield A

    qr = {x * x % p for x in range(1, p)}
    cnt = [0] * 3
    best = [None] * 3
    low = [None] * 3
    half = (p - 1) // 2
    target = [3 + int(x in qr) for x in range(1, half + 1)]
    for A in blocks():
        assert len(A) == k
        m = sum(x * 2 % p not in A for x in A)
        cnt[m] += 1
        b = sum(1 << x for x in A)
        double = b | (b << p)
        rev = sum(1 << ((-x) % p) for x in A)
        rev |= rev << p
        # Half of the difference profile, both target orientations.
        d = [(b & (double >> x)).bit_count() for x in range(1, half + 1)]
        G = 2 * min(
            sum((x - y) ** 2 for x, y in zip(d, target)),
            sum((x + y - 7) ** 2 for x, y in zip(d, target)),
        )
        # Intersect A with -x-A, counting all sums once.
        v = 0
        for x in range(1, p + 1):
            r = (b & (rev >> x)).bit_count()
            if r == 0:
                v += 1
            elif r > 7:
                v += (r - 7) ** 2
        best[m] = min(best[m] or (G, v), (G, v))
        low[m] = min(low[m] or (v, G), (v, G))
    return cnt, best, low


def check_doubling():
    assert doubling(233, 29, 29) == (
        [1, 1, 5684],
        [(116, 30), (84, 31), (128, 30)],
        [(30, 116), (31, 84), (24, 372)],
    )
    assert doubling(673, 49, 48) == (
        [1, 13, 29328],
        [(3072, 1860), (2620, 1770), (1100, 119)],
        [(1860, 3072), (1770, 2620), (119, 1100)],
    )
    assert doubling(701, 50, 700) == (
        [0, 2, 31825],
        [None, (2684, 579), (1172, 143)],
        [None, (579, 2684), (111, 1196)],
    )
    print("PASS all doubling deficits through two")


def main():
    audit()
    data = json.loads((HERE / "gk.json").read_text(encoding="ascii"))

    def integer_tree(x):
        return all(map(integer_tree, x)) if isinstance(x, list) else type(x) is int

    assert all(map(integer_tree, data.values()))
    assert [(p, len(A)) for p, A in data["sets"]] == [
        z for z in PAIRS for _ in range(2)
    ]
    for (p, A), row in zip(data["sets"], EXPECTED, strict=True):
        assert score(p, A) == row
        G, _v, S, *_ = row
        print(p, row, Q(G, len(A)), Q(G, p), Q(S, G) if G else "undefined")
    assert sum(1 << x for x in data["sets"][5][1]) == 0x30484440041202F
    A233 = set(data["sets"][6][1])
    assert len(A233 - {2 * x % 233 for x in A233}) == 1
    assert [a[:3] for a in data["phase"]] == [[53, 14, 1], [61, 15, 1]]
    assert [phase(a) for a in data["phase"]] == [
        [0, 1747118, 1000001, 6426183, 116747, 296],
        [0, 1827003, 1000001, 6493416, 150327, 330],
    ]
    assert (
        iv.mpf(116748) / 10**6
        < (10 - 2 * iv.sqrt(6) - 2 * iv.sqrt(2) - iv.sqrt(3)) / 4
        < iv.mpf(150327) / 10**6
    )
    exclusion()
    constants()
    check_doubling()
    small()
    print("PASS discrete gaps and phase controls")


if __name__ == "__main__":
    assert __debug__
    main()
