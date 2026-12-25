"""Exact ledger for the 145 residual profiles of Section 10.20.

Run python -B verify_profile233.py with the integer backend in verify_global_trace.
The catalog gives proposed prime factors, cofactors, roots and trace witnesses.
"""

import ast
from collections import Counter
from math import gcd, prod
from pathlib import Path

from sympy import ZZ

import verify_composite_trace as ct
import verify_global_trace as gt


def audit():
    ct.audit()
    bad = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad | {"complex"}
        for key in ("id", "attr", "module", "name", "asname"):
            x = getattr(node, key, None)
            if isinstance(x, str):
                assert not bad.intersection(x.split("."))
    print("PASS AST residual profiles")


def norms():
    # Join the two prior ledgers by profile, not by row order.
    data = gt.read("composite_trace.json")
    norm = {(a, b): P for a, b, P in gt.crt(233, 29)}
    assert len(norm) == 230
    for rows, n in [(gt.read("global_trace.json")["trace"], 6), (data["split"], 10)]:
        keys = [(r[2], r[3]) for r in rows if r[0] == 233]
        assert len(keys) == n
        for key in keys:
            del norm[key]
    for p, a, b, q in data["local"]:
        if p == 233:
            P = norm.pop((a, b))
            assert q % 233 == 232 and P % q == 0 and P % (q * q)
    assert len(norm) == 145
    return norm


def controls():
    # Known indicators give equality at both levels. Check the norm
    # identities in the group ring, before projection to the field.
    p = 233
    H = [i for i in range(1, p) if pow(i, 29, p) == 1]
    assert len(H) == 29 and (p - 1) // len(H) == 8
    examples = [A for q, A in gt.read("gk.json")["sets"] if q == p]
    assert len(examples) == 2
    for A in examples:
        assert len(set(A)) == len(A) == 29
        f = [int(i in A) for i in range(p)]
        B = gt.convolution(f, f[:1] + f[:0:-1])
        assert B[0] == 29 and sum(B) == 29**2
        x = nu = [1] + [0] * (p - 1)
        for j in H:
            x = gt.convolution(x, [f[i * j % p] for i in range(p)])
            nu = gt.convolution(nu, [B[i * j % p] for i in range(p)])
        assert gt.convolution(x, x[:1] + x[:0:-1]) == nu
        assert len(set(nu)) > 1
        assert all(x[i] == x[i * j % p] for i in range(p) for j in H)
    assert 2 * (p - 2) == 462 and 2 * p == 466
    print("PASS two positive controls at degrees 8 and 232")


def repeated_prime(a, b, q):
    B = gt.target(233, 29)
    for i in (a, 233 - a):
        B[i] -= 1
    for i in (b, 233 - b):
        B[i] += 1
    f, g = [1] * 233, B
    while g:
        inv = pow(g[-1], -1, q)
        while len(f) >= len(g):
            j = len(f) - len(g)
            c = f[-1] * inv % q
            for i, val in enumerate(g):
                f[i + j] = (f[i + j] - c * val) % q
            while f and not f[-1]:
                f.pop()
        f, g = g, f
    return [v * pow(f[-1], -1, q) % q for v in f]


def check():
    data = gt.read("profile233.json")
    assert data["columns"] == [
        "a",
        "b",
        "status",
        "prime_factors_with_multiplicity",
        "cofactor",
    ]
    pending = norms()
    assert len(data["profiles"]) == len(pending)
    cert = {(a, b): (roots, proofs) for a, b, roots, proofs in data["orientations"]}
    assert len(cert) == len(data["orientations"])
    counts = Counter()
    partial = Counter()
    checked = set()
    cofactors = []
    choices = 0
    indices = {}
    for a, b, label, f, R in data["profiles"]:
        P = pending.pop((a, b))
        assert all(type(i) is int and i > 0 for i in [a, b, R, *f])
        assert f == sorted(f) and P == R * prod(f) and gcd(R, prod(f)) == 1
        for q in set(f) - checked:
            gt.prove_prime(q, data["lucas"])
            checked.add(q)
        if R > 1:
            assert R % 2 and pow(2, R - 1, R) != 1
            cofactors.append(R)
        obstruction = []
        for q, e in Counter(f).items():
            degree = gt.prior.order(q, 233)
            if e % degree:
                obstruction.append(degree)
        if 4 in obstruction:
            assert f.count(89) == 2
            actual = "order4"
        elif 2 in obstruction:
            actual = "order2"
        elif f.count(5591) == 2:
            assert (a, b) == (3, 23) and 5591 % 233 == 232
            assert repeated_prime(a, b, 5591) == [1, 5454, 3606, 5454, 1]
            actual = "two_places"
        elif R == 1:
            roots, proofs = cert.pop((a, b))
            assert all(d == 8 for d, T, x, z in proofs)
            ct.check_split([233, 29, a, b, f, roots, proofs], P, data["lucas"])
            choices += len(proofs)
            print("all choices obstructed", a, b, [w[1] for w in proofs], flush=True)
            actual = "trace"
        else:
            assert not obstruction
            for q, e in Counter(f).items():
                assert q % 233 == 1
                if e > 1:
                    assert e == 2 and len(repeated_prime(a, b, q)) == 5
            partial[len(f)] += 1
            B = gt.target(233, 29)
            for i in (a, 233 - a):
                B[i] -= 1
            for i in (b, 233 - b):
                B[i] += 1
            excess = sum((v - 3) * (v - 4) for v in B[1:])
            assert excess == 4 * ((a == 3) + (pow(b, 116, 233) == 1))
            indices.setdefault((a, excess), []).append(b)
            actual = "partial"
        assert label == actual
        counts[actual, R == 1] += 1
    assert not pending and not cert
    assert ZZ(1).primorial_ui(ct.LIMIT).gcd(ZZ(prod(cofactors))) == 1
    print("counts by obstruction and completeness", counts)
    print("unclassified by known multiplicity", partial, "choices", choices)
    assert counts == EXPECTED
    assert partial == PARTIAL
    assert choices == 30
    assert indices == {
        (1, 0): [
            5,
            6,
            11,
            20,
            24,
            27,
            35,
            41,
            45,
            53,
            57,
            67,
            70,
            73,
            80,
            83,
            86,
            87,
            95,
            99,
            111,
            114,
            115,
        ],
        (1, 4): [
            4,
            7,
            14,
            18,
            19,
            23,
            25,
            28,
            30,
            31,
            36,
            37,
            38,
            52,
            55,
            56,
            60,
            63,
            85,
            89,
            98,
            104,
            105,
            110,
        ],
        (3, 4): [11, 22, 27, 39, 42, 43, 47, 54, 57, 68, 70, 75, 77, 86, 103, 108],
        (3, 8): [1, 2, 8, 9, 25, 31, 36, 46, 49, 52, 63, 72, 89, 104, 109, 112, 113],
    }


EXPECTED = {
    ("order4", False): 4,
    ("order2", False): 41,
    ("two_places", False): 1,
    ("order2", True): 13,
    ("trace", True): 6,
    ("partial", False): 80,
}
PARTIAL = {0: 28, 1: 22, 2: 19, 3: 11}
if __name__ == "__main__":
    assert __debug__
    audit()
    controls()
    check()
    print("PASS residual profiles at 233")
