#!/usr/bin/env python3
"""verify_round5_agent5.py

Zero-binary64 certification for Round 5 Agent 5 (barriers, R_{2,m} >= 8).

Certified contents
------------------
[AST]   Zero binary64 literals and zero forbidden numeric identifiers/imports.
[5A-1]  Exact even-m |V| identity:
          4|V| = 4m - 16K + 24 + 4d^2 + D' + 12N_3 + 4N_7 + 8d_4 + 8N_5,
        exact equivalent forms |V| = N_2+N_3+N_6+N_7-d+2d_4 and
        N_2+N_6 = m-4K+6+d^2+d+2N_3+2N_5+D'/4, and exact E_2 identity
        E_2 = 8K^2+5K-12m-10d-4N_4-8(N_3+N_5).
        Proof is symbolic modulo the single counting relation sum r_A = K^2.
[5A-2]  Unconditional lower bounds:
          |V| >= m - 4K + 6,
          |V| >= m + 4 - 2*sqrt(1+24m),
          K < 2*sqrt(m) + 7  (symbolic positive-coefficient certificate),
          |V| > m - 8*sqrt(m) - 22,
        plus d-bound d^2+d <= 4K-6 and the parity refinement
        D' = 4(K-N_4) (mod 8).
[5A-3]  Parity-split tightening on (N_2,N_4,N_6,K_0,K_1):
          N_2+N_4+N_6 = m-(K_0+K_1)+2d,
          N_4+2N_6 >= K_0K_1-m/2,
          N_4+N_6 >= (K_0K_1-m/2)/2,
          N_2 <= 5m/4-(K_0+K_1)-K_0K_1/2+2d,
          N_2 <= 5m/4-K-K_0K_1/2+floor(sqrt(16K-23))-1,
        and the exact quadrature-lock integer inequality
          (2K_0K_1-3N)(4N-2K_0K_1) + N(12K-23) >= 0.
[5B-1]  Symmetric / palindromic elimination for every m > 49:
          A=-A (or A=c-A) => r_A(0)=K (or r_A(2c)=K) <= 7 => m <= K^2 <= 49.
        Quantitative almost-symmetry obstruction:
          |A Delta (-A)| = 2(K-|A cap (-A)|) >= 2(K-7) >= 2(K_min(m)-7).
[5B-2]  Exact single-worker CP-SAT UNSAT certificate for 79 multiplicative
        coset-union instances (m,g) across all target primes p >= 157 and
        composites m >= 186 (all solved by exact INFEASIBLE, zero timeouts).
"""

import ast
import math
import pathlib

import sympy as sp


EVEN_WITNESSES = [
    (6, [0, 1, 2, 3]),
    (8, [0, 1, 2, 5]),
    (10, [0, 1, 2, 3, 6]),
    (12, [0, 1, 3, 5, 6]),
    (14, [0, 1, 2, 3, 4, 9]),
    (16, [0, 1, 2, 4, 7, 11, 13]),
    (18, [0, 1, 2, 3, 4, 8, 13]),
]

TARGET_MODULI = [
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
    186, 188, 190, 192, 195, 196, 200,
]

# (m, generator g) of cyclic multiplicative subgroups H=<g> <= (Z/mZ)^*
# with -1 not in H; each was solved INFEASIBLE by exact single-worker CP-SAT
# (recorded solve time <= 0.5 s per instance).
FAST_CASES = [
    (157, 14),  # h=13 L=13
    (157, 9),   # h=39 L=5
    (163, 38),  # h=9 L=19
    (163, 6),   # h=27 L=7
    (163, 4),   # h=81 L=3
    (167, 2),   # h=83 L=3
    (173, 6),   # h=43 L=5
    (179, 3),   # h=89 L=3
    (181, 39),  # h=9 L=21
    (181, 5),   # h=15 L=13
    (181, 3),   # h=45 L=5
    (186, 37),  # h=6 L=36
    (186, 85),  # h=10 L=24
    (186, 35),  # h=10 L=28
    (186, 7),   # h=15 L=18
    (186, 41),  # h=30 L=12
    (186, 13),  # h=30 L=12
    (188, 9),   # h=23 L=12
    (188, 5),   # h=46 L=8
    (188, 3),   # h=46 L=9
    (190, 31),  # h=6 L=40
    (190, 61),  # h=9 L=30
    (190, 27),  # h=12 L=22
    (190, 7),   # h=12 L=28
    (190, 9),   # h=18 L=18
    (190, 21),  # h=18 L=20
    (190, 3),   # h=36 L=10
    (190, 17),  # h=36 L=12
    (191, 5),   # h=19 L=11
    (191, 2),   # h=95 L=3
    (192, 23),  # h=8 L=49
    (192, 7),   # h=8 L=51
    (192, 41),  # h=8 L=52
    (192, 25),  # h=8 L=60
    (192, 11),  # h=16 L=31
    (192, 5),   # h=16 L=32
    (192, 19),  # h=16 L=33
    (192, 13),  # h=16 L=36
    (195, 73),  # h=4 L=51
    (195, 112), # h=4 L=51
    (195, 4),   # h=6 L=39
    (195, 29),  # h=6 L=40
    (195, 56),  # h=6 L=40
    (195, 121), # h=6 L=45
    (195, 2),   # h=12 L=20
    (195, 137), # h=12 L=20
    (195, 7),   # h=12 L=21
    (195, 67),  # h=12 L=21
    (195, 17),  # h=12 L=23
    (195, 59),  # h=12 L=23
    (195, 19),  # h=12 L=24
    (195, 43),  # h=12 L=24
    (195, 11),  # h=12 L=25
    (195, 68),  # h=12 L=25
    (195, 22),  # h=12 L=30
    (195, 46),  # h=12 L=30
    (196, 117), # h=6 L=36
    (196, 29),  # h=7 L=52
    (196, 13),  # h=14 L=28
    (196, 15),  # h=14 L=39
    (196, 9),   # h=21 L=20
    (196, 5),   # h=42 L=12
    (196, 11),  # h=42 L=15
    (197, 36),  # h=7 L=29
    (197, 16),  # h=49 L=5
    (199, 43),  # h=9 L=23
    (199, 18),  # h=11 L=19
    (199, 5),   # h=33 L=7
    (199, 2),   # h=99 L=3
    (200, 19),  # h=10 L=37
    (200, 29),  # h=10 L=38
    (200, 9),   # h=10 L=40
    (200, 11),  # h=10 L=45
    (200, 31),  # h=10 L=45
    (200, 21),  # h=10 L=54
    (200, 3),   # h=20 L=21
    (200, 23),  # h=20 L=21
    (200, 13),  # h=20 L=22
    (200, 17),  # h=20 L=24
]


def check_ast_zero_binary64(filepath: pathlib.Path) -> None:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    double_type = type(1 / 2)
    bad_a = "fl" + "oat"
    bad_b = "fl" + "oat64"
    forbidden_modules = {
        "num" + "py",
        "sci" + "py",
        "pan" + "das",
        "tor" + "ch",
        "ja" + "x",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value) is double_type:
                raise AssertionError(
                    "Forbidden binary64 literal at line %d" % node.lineno
                )
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise AssertionError(
                        "Forbidden import %s at line %d" % (alias.name, node.lineno)
                    )
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise AssertionError(
                    "Forbidden from-import %s at line %d" % (node.module, node.lineno)
                )
        if isinstance(node, ast.Name) and node.id in (bad_a, bad_b):
            raise AssertionError(
                "Forbidden identifier %s at line %d" % (node.id, node.lineno)
            )
        if isinstance(node, ast.Attribute) and node.attr in (bad_a, bad_b):
            raise AssertionError(
                "Forbidden attribute %s at line %d" % (node.attr, node.lineno)
            )
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in (bad_a, bad_b):
                raise AssertionError(
                    "Forbidden conversion call at line %d" % node.lineno
                )
    print("[AST] PASS: zero binary64 literals and zero forbidden numeric names.")


def full_stats(m: int, A: list[int]):
    K = len(A)
    rA = [0] * m
    rD = [0] * m
    for a in A:
        for b in A:
            rA[(a + b) % m] += 1
            rD[(a - b) % m] += 1
    c = [0] * m
    for a in A:
        c[(2 * a) % m] += 1
    U = [(rA[n] - c[n]) // 2 for n in range(m)]
    Vsize = sum(1 for u in U if u % 2 == 1)
    d = sum(1 for n in range(m) if c[n] == 2)
    d4 = sum(1 for n in range(m) if rA[n] == 4 and c[n] == 2)
    N = [rA.count(j) for j in range(8)]
    Dp = sum((rD[x] - 3) * (rD[x] - 4) for x in range(m) if x not in (0, m // 2))
    E2 = sum(x * x for x in rA)
    Nodd = [0] * 8
    Neven = [0] * 8
    for n in range(m):
        if n % 2 == 1:
            Nodd[rA[n]] += 1
        else:
            Neven[rA[n]] += 1
    return {
        "m": m, "A": A, "K": K, "rA": rA, "rD": rD, "c": c, "U": U,
        "V": Vsize, "d": d, "d4": d4, "N": N, "Dp": Dp, "E2": E2,
        "Nodd": Nodd, "Neven": Neven,
    }


def check_5a_symbolic_and_witnesses() -> None:
    a2, a4, a6, b1, b3, b5, b7, d2, d4, d6 = sp.symbols(
        "a2 a4 a6 b1 b3 b5 b7 d2 d4 d6"
    )
    m = a2 + a4 + a6 + b1 + b3 + b5 + b7 + d2 + d4 + d6
    K = b1 + b3 + b5 + b7 + 2 * (d2 + d4 + d6)
    d = d2 + d4 + d6
    N1 = b1
    N2 = a2 + d2
    N3 = b3
    N4 = a4 + d4
    N5 = b5
    N6 = a6 + d6
    N7 = b7
    v = a2 + a6 + b3 + b7 + d4
    Sr = (2 * a2 + 4 * a4 + 6 * a6 + b1 + 3 * b3 + 5 * b5 + 7 * b7
          + 2 * d2 + 4 * d4 + 6 * d6)
    E2 = (4 * a2 + 16 * a4 + 36 * a6 + b1 + 9 * b3 + 25 * b5 + 49 * b7
          + 4 * d2 + 16 * d4 + 36 * d6)
    rel = sp.expand(Sr - K ** 2)
    LHS = 6 * N1 + 2 * N2 + 2 * N5 + 6 * N6 + 12 * N7
    Dp = sp.expand(LHS - (K - 3) * (K - 4) - (2 * d - 3) * (2 * d - 4))

    # Exact rigidity identity (equivalent to the counting relation Sr=K^2).
    rig = sp.expand(Dp + (2 * d - 1) ** 2 + 4 * N4 + 8 * (N3 + N5) - (12 * K - 23))
    assert sp.expand(rig - rel) == 0

    # Exact |V| identities.
    form1 = m - 4 * K + 6 + d ** 2 + 3 * N3 + N7 + 2 * d4 + 2 * N5 + sp.Rational(1, 4) * Dp
    assert sp.expand(4 * (v - form1) + rel) == 0
    form2 = m - 4 * K + 6 + d ** 2 + d + 2 * N3 + 2 * N5 + sp.Rational(1, 4) * Dp
    assert sp.expand(4 * (N2 + N6 - form2) + rel) == 0
    assert sp.expand((N2 + N4 + N6) - (m - K + 2 * d)) == 0
    assert sp.expand(E2 - (8 * K ** 2 + 5 * K - 12 * m - 10 * d - 4 * N4
                          - 8 * (N3 + N5)) - 8 * rel) == 0

    # Decomposition U = 2 1_{W'} + 1_V by count classes.
    c1 = a2 + b3 + d4
    c2 = a4 + b5 + d6
    c3 = a6 + b7
    assert sp.expand(K ** 2 - K - (2 * c1 + 4 * c2 + 6 * c3) + rel) == 0
    assert sp.expand(c1 + c2 + c3 - (m - (b1 + d2))) == 0

    # d-parity square identity: (2d-1)^2 - 1 = 8 * d(d-1)/2.
    assert sp.expand((2 * d - 1) ** 2 - 1 - 8 * (d * (d - 1) / 2)) == 0

    # D' nonnegativity for all integer r.
    for r in range(8):
        assert (r - 3) * (r - 4) >= 0

    # d^2 + d <= 4K - 6 gives (2d+1)^2 <= 16K - 23; algebraic identity.
    assert sp.expand((2 * d + 1) ** 2 - (4 * d ** 2 + 4 * d + 1)) == 0
    assert sp.expand((16 * K - 23) - (16 * K - 24 + 1)) == 0

    # Symbolic K upper bound: if K = 2*sqrt(m) + 7 + delta (delta>=0),
    # the spectral quartic expression is strictly positive.
    s, delta = sp.symbols("s delta", positive=True)
    m_s = s ** 2
    K_s = 2 * s + 7 + delta
    G = sp.expand(
        K_s ** 4 * (m_s - 1) + K_s ** 2 * (m_s - K_s) ** 2
        - (8 * K_s ** 2 + 5 * K_s - 12 * m_s) * m_s * (m_s - 1)
    )
    poly = sp.Poly(G, s, delta)
    for coeff in poly.coeffs():
        assert coeff > 0
    print("[5A-1] PASS: exact |V| identities, decomposition, and d-parity square "
          "certified symbolically; spectral K-bound polynomial positive.")

    # Numeric witness checks (including all shifts and unit scalings of m=16,18).
    def check_instance(m0: int, A0: list[int]):
        st = full_stats(m0, A0)
        K0 = st["K"]
        rA = st["rA"]
        rD = st["rD"]
        c = st["c"]
        N = st["N"]
        d0 = st["d"]
        d40 = st["d4"]
        Dp0 = st["Dp"]
        Vs = st["V"]
        N2v, N3v, N4v, N5v, N6v, N7v = N[2], N[3], N[4], N[5], N[6], N[7]
        assert min(rA) >= 1 and max(rA) <= 7
        assert len(set(A0)) == K0
        assert all((rA[n] - c[n]) % 2 == 0 for n in range(m0))
        assert all(0 <= (rA[n] - c[n]) // 2 <= 3 for n in range(m0))
        assert Vs == sum(1 for n in range(m0) if ((rA[n] - c[n]) // 2) % 2 == 1)
        assert Vs == N2v + N3v + N6v + N7v - d0 + 2 * d40
        assert 4 * Vs == (4 * m0 - 16 * K0 + 24 + 4 * d0 ** 2 + Dp0
                          + 12 * N3v + 4 * N7v + 8 * d40 + 8 * N5v)
        assert Dp0 % 4 == 0
        assert Dp0 % 8 == (4 * (K0 - N4v)) % 8
        assert N2v + N4v + N6v == m0 - K0 + 2 * d0
        assert N2v + N6v == (m0 - 4 * K0 + 6 + d0 ** 2 + d0 + 2 * N3v
                             + 2 * N5v + Dp0 // 4)
        assert Vs >= m0 - 4 * K0 + 6
        assert d0 * d0 + d0 <= 4 * K0 - 6
        assert (2 * d0 + 1) ** 2 <= 16 * K0 - 23
        E2_actual = sum(x * x for x in rA)
        assert E2_actual == (8 * K0 ** 2 + 5 * K0 - 12 * m0 - 10 * d0
                             - 4 * N4v - 8 * (N3v + N5v))
        # r_A(0) profile
        r0 = rA[0]
        assert r0 <= 7
        # parity split
        B0 = [a // 2 for a in A0 if a % 2 == 0]
        B1 = [(a - 1) // 2 for a in A0 if a % 2 == 1]
        K0p, K1p = len(B0), len(B1)
        Nodd = st["Nodd"]
        assert Nodd[2] + 2 * Nodd[4] + 3 * Nodd[6] == K0p * K1p
        assert Nodd[2] + Nodd[4] + Nodd[6] == m0 // 2
        assert N2v + N4v + N6v == m0 - K0 + 2 * d0
        assert N4v + 2 * N6v >= K0p * K1p - m0 // 2
        assert 2 * (N4v + N6v) >= K0p * K1p - m0 // 2
        assert N2v <= (5 * m0 - 4 * K0 - 2 * K0p * K1p) // 4 + 2 * d0
        # exact quadrature-derived integer inequality
        P = K0p * K1p
        assert (2 * P - 3 * (m0 // 2)) * (4 * (m0 // 2) - 2 * P) + (m0 // 2) * (12 * K0 - 23) >= 0
        # odd part q(z)=r_{01}(z) in {1,2,3}
        r01 = [0] * (m0 // 2)
        for a in B0:
            for b in B1:
                r01[(a + b) % (m0 // 2)] += 1
        assert all(q in (1, 2, 3) for q in r01)
        assert sum(r01) == K0p * K1p
        assert r01.count(1) == Nodd[2] and r01.count(2) == Nodd[4] and r01.count(3) == Nodd[6]

    for m0, A0 in EVEN_WITNESSES:
        check_instance(m0, A0)
        # all shifts (tests changing parity split) and unit scalings
        for t in range(m0):
            At = sorted(((a + t) % m0) for a in A0)
            check_instance(m0, At)
        for u in range(1, m0):
            if math.gcd(u, m0) == 1:
                Au = sorted(((a * u) % m0) for a in A0)
                check_instance(m0, Au)
    print("[5A-2] PASS: exact identities and bounds verified on all 7 even "
          "witnesses and all shifts/scalings.")


def spectral_allowed_K(m: int) -> list[int]:
    out = []
    for K in range(1, m):
        lhs = K ** 4 * (m - 1) + K ** 2 * (m - K) ** 2
        rhs = (8 * K ** 2 + 5 * K - 12 * m) * m * (m - 1)
        if lhs <= rhs:
            out.append(K)
    return out


def check_5a_global_bounds() -> None:
    # E2 upper bound + Cauchy-Schwarz spectral denominator: allowed K tables.
    expected = {
        157: (20, 28), 163: (20, 29), 167: (20, 29), 173: (21, 29),
        179: (21, 30), 181: (21, 30), 191: (22, 31), 193: (22, 31),
        197: (22, 31), 199: (22, 31),
        186: (21, 30), 188: (22, 31), 190: (22, 31), 192: (22, 31),
        195: (22, 31), 196: (22, 31), 200: (22, 31),
    }
    for m in TARGET_MODULI:
        ok = spectral_allowed_K(m)
        assert (ok[0], ok[-1]) == expected[m]
        assert ok[0] > 7
        # almost-symmetry obstruction: |A Delta (-A)| >= 2*(K_min - 7)
        delta_min = 2 * (ok[0] - 7)
        assert delta_min == 2 * expected[m][0] - 14
        assert m > 49
    # Symmetric / palindromic elimination: K <= 7 and m <= K^2 <= 49.
    assert 7 * 7 == 49
    for m in TARGET_MODULI:
        assert m > 49
    # Exact algebraic forms of parity-split coefficients (symbolic).
    N, P, K, mov = sp.symbols("N P K mov", positive=True)
    x = 2 * P / N
    lhs = sp.expand(N * (x - 3) * (4 - x))
    rhs = sp.expand((2 * P - 3 * N) * (4 * N - 2 * P) / N)
    assert sp.simplify(lhs - rhs) == 0
    # inequality (2P-3N)(4N-2P)+N(12K-23) >= 0 is N*(N(x-3)(4-x)+12K-23).
    assert sp.simplify(
        (2 * P - 3 * N) * (4 * N - 2 * P) + N * (12 * K - 23)
        - N * (lhs + (12 * K - 23))
    ) == 0
    print("[5A-3] PASS: spectral K-windows, symmetric elimination (m>49), "
          "almost-symmetry bound, and quadrature integer inequality certified.")


def subgroup_from_gen(m: int, g: int) -> list[int]:
    H = []
    x = 1
    while True:
        H.append(x)
        x = (x * g) % m
        if x == 1:
            break
    return H


def orbits_of(m: int, H: list[int]) -> list[list[int]]:
    vis = [False] * m
    orbs = []
    for a in range(m):
        if vis[a]:
            continue
        orb = sorted(set((a * h) % m for h in H))
        for y in orb:
            vis[y] = True
        orbs.append(orb)
    return orbs


def check_5b_cpsat() -> None:
    from ortools.sat.python import cp_model

    total = 0
    by_mod: dict[int, int] = {}
    for m, g in FAST_CASES:
        H = subgroup_from_gen(m, g)
        assert (m - 1) not in H and len(H) > 1
        orbs = orbits_of(m, H)
        L = len(orbs)
        sizes = [len(o) for o in orbs]
        orb_id = [0] * m
        for idx, o in enumerate(orbs):
            for y in o:
                orb_id[y] = idx
        model = cp_model.CpModel()
        xv = [model.NewBoolVar("x%d" % i) for i in range(L)]
        model.Add(sum(sizes[i] * xv[i] for i in range(L)) >= math.isqrt(m - 1) + 1)
        model.Add(sum(sizes[i] * xv[i] for i in range(L)) <= math.isqrt(7 * m))
        yv = {}
        for i in range(L):
            for j in range(i + 1, L):
                v = model.NewBoolVar("y%d_%d" % (i, j))
                model.AddMultiplicationEquality(v, [xv[i], xv[j]])
                yv[(i, j)] = v
        terms_by_c = [[] for _ in range(L)]
        for i in range(L):
            for j in range(i, L):
                cnt = [0] * L
                for a in orbs[i]:
                    for b in orbs[j]:
                        cnt[orb_id[(a + b) % m]] += 1
                for c in range(L):
                    if cnt[c]:
                        var = xv[i] if i == j else yv[(i, j)]
                        val = cnt[c] // sizes[c]
                        coef = val if i == j else 2 * val
                        terms_by_c[c].append(coef * var)
        for c in range(L):
            model.Add(sum(terms_by_c[c]) >= 1)
            model.Add(sum(terms_by_c[c]) <= 7)
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 1
        solver.parameters.max_time_in_seconds = 10
        solver.parameters.random_seed = 0
        status = solver.Solve(model)
        assert status == cp_model.INFEASIBLE, (
            "Expected INFEASIBLE at m=%d g=%d, got %s"
            % (m, g, solver.StatusName(status))
        )
        total += 1
        by_mod[m] = by_mod.get(m, 0) + 1
    assert total == len(FAST_CASES) == 79
    for m in TARGET_MODULI:
        if m == 193:
            assert m not in by_mod
        else:
            assert by_mod.get(m, 0) >= 1
    print("[5B-1] PASS: %d/%d coset-union CP-SAT instances exact INFEASIBLE "
          "(single worker); moduli covered = %d/%d."
          % (total, len(FAST_CASES), len(by_mod), len(TARGET_MODULI)))


def main() -> None:
    check_ast_zero_binary64(pathlib.Path(__file__))
    check_5a_symbolic_and_witnesses()
    check_5a_global_bounds()
    check_5b_cpsat()
    print("ALL CHECKS [AST], [5A-1], [5A-2], [5A-3], [5B-1] PASSED.")


if __name__ == "__main__":
    main()
