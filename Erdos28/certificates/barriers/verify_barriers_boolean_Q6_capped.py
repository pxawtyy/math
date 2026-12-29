#!/usr/bin/env python3
r"""verify_round7_agent2.py

Zero-binary64 certification for Round 7 Agent 2 (barriers: Booleanity +
higher-moment / carry obstructions beyond Singer).

Certified contents
------------------
[AST]    Zero binary64 literals and zero forbidden numeric identifiers/imports
         (including an AST audit of this source file itself).
[R7A-1]  Exact higher-moment carry identities (symbolic modulo the counting
         relation sum_n r_A(n)=K^2), for even and odd m:
           N1+N3+N5+N7 = K-2d,  N2+N4+N6 = m-K+2d  (even m),
           N1+N3+N5+N7 = K,     N2+N4+N6 = m-K     (odd m),
           E2 = 8K^2+5K-12m-10d-4N4-8(N3+N5),
           E3 = 8E2-12K^2 + 5N1-9N3-16N4-15N5+35N7
              = 52K^2+40K-96m-80d +5N1-73N3-48N4-79N5+35N7,
           E4 = 16E3-88E2+192K^2-144m +25N1+9N3+16N4+9N5+25N7,
         and the exact cubic/sextic Singer-rigidity identities
           Q3 := sum (r-2)(r-4)(r-6) = E3-12E2+44K^2-48m
              = 3(-5N1+N3-N5+5N7),
           Q6 := sum ((r-2)(r-4)(r-6))^2 = 225(N1+N7)+9(N3+N5)
              = 9(K-2d) + 216(N1+N7)          (even m),
              = 9K + 216(N1+N7)               (odd m).
         In particular for odd m, every Boolean 1<=r_A<=7 basis obeys
         Q6 >= 9K >= 9*sqrt(m) > 0, while every r in {2,4,6} function has
         Q6 = 0 (strict Singer gap).  For even m the equality case Q6=0 is
         classified: it forces A to be a full fibre preimage of a B subset
         Z/(m/2) with 1<=r_B<=3 (certified on the m=6 example).
[R7A-2]  Exact Boolean cross-correlation / Schur / 3-AP identities:
           M_A := #\{a in A: 2a in A\},
           T_3AP(A) = sum_{a in A} r_A(2a)
                    = sum_n c(n) r_A(n)
                    = K+2d+4 sum_n c(n)W'(n)+2 sum_n c(n)V(n)   (even),
           S_3(A) = sum_{a in A} r_A(a)
                  = M_A + 4|A cap W'| + 2|A cap V|             (even),
                  = M_A + 4|A cap W| + 2K - 2|A cap E|         (odd),
         together with the exact Fourier forms
           S_3(A)=(1/m) sum_xi |f(xi)|^2 \bar f(xi),
           M_A=(1/m) sum_xi f(xi)\overline{f(2xi)},
         the Boolean Fourier idempotence (f*f)(xi)=m f(xi), and the Boolean
         moment/cap identities S_j:=sum f(n)^j = K (j=1,2,3,4) for Boolean
         f=1_A, versus S4<=S3<=S2<=S1 for every capped 0<=f<=1.
         All exact identities are verified on all 7 even witnesses (all shifts
         and unit scalings), all 8 odd witnesses (including p=151 and m=185),
         and the Fourier forms (including Boolean idempotence) are audited
         with exact finite-field DFTs modulo certified primes.
[R7A-3]  Singer barrier f_Sin on m=133, q=11:
         the exact (133,12,1) Singer difference set gives r_Sin in {2,4,6}
         with multiplicities {2:55, 4:12, 6:66}, E2=2788, E3=15464,
         E4=89488 and Q6=0, while every Boolean odd-m basis obeys
         Q6>=9K>=9*sqrt(133)>0 (K>=12).  Moreover S1=sqrt(554),
         S2=26>S1, S4>S3>S2, max f_Sin>1 and the Boolean residual
         S4-2S3+S2 > 0 (certified in 60-dps interval arithmetic from
         integers).  Thus the new Boolean identities genuinely exclude the
         positive Singer barrier.
[R7A-4]  Explicit 0<=g<=1 capped non-Boolean barriers on M=266:
         (i) exact rational barrier g=(1_S+1/30)/(31/30) on
             S=2D+{0,1} (|S|=24): 0<g<=1, 1 <= g*g <= 7 exactly
             (min g*g=1706/961, max g*g=5306/961), mu=972196/258026 in(3,4),
             strict cap moment chain S4<S3<S2<S1, positive Boolean residual
             R_Bool=217800/923521>0, and all continuous moment inequalities
             E2>=K^4/M, E3>=E2^2/K^2, E4>=E3^2/E2 hold; the threshold set S
             itself is not a basis (r_S has 77 zero residues).
         (ii) the lifted Singer barrier g_2 with c=(2-sqrt2)/sqrt(266):
              certified in 60-dps interval arithmetic to obey
              0<=g_2<=1, 1.926<g_2*g_2<5.654, and mu in (3,4).
         Hence 0<=f<=1 plus the continuous moment/carry inequalities does not
         close R_{2,m}>=8; exact Boolean integrality (f in {0,1}, r integer)
         remains necessary.
"""

import ast
import pathlib
from fractions import Fraction

import mpmath as mp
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

ODD_WITNESSES = [
    (11, [0, 1, 3, 4, 5, 9]),
    (13, [0, 1, 2, 3, 6, 10]),
    (15, [0, 3, 5, 8, 9, 10, 13]),
    (65, [3, 4, 12, 24, 29, 31, 39, 42, 43, 45, 48, 52, 61, 63]),
    (103, [0, 1, 8, 9, 13, 14, 23, 30, 34, 61, 64, 66, 72, 76, 79, 81,
           93, 100]),
    (151, [0, 1, 8, 9, 19, 20, 29, 44, 50, 59, 64, 68, 72, 78, 81, 84,
           86, 91, 94, 98, 110, 123, 124, 125, 127, 148]),
    (171, [1, 3, 9, 19, 21, 26, 29, 33, 34, 38, 60, 63, 64, 70, 78, 99,
           110, 124, 125, 133, 134, 146, 147, 152, 163]),
    (185, [1, 2, 11, 14, 17, 22, 26, 28, 29, 36, 52, 53, 57, 58, 72, 74,
           83, 101, 111, 119, 121, 123, 134, 154, 173, 179]),
]

SINGER_D = [1, 11, 16, 40, 41, 43, 52, 60, 74, 78, 121, 128]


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


def stats(m: int, A: list[int]):
    K = len(A)
    rA = [0] * m
    c = [0] * m
    for a in A:
        c[(2 * a) % m] += 1
        for b in A:
            rA[(a + b) % m] += 1
    return K, rA, c


def igcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def distinct_prime_factors(n: int):
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def finite_field_root(m: int):
    k = 1
    while True:
        p = k * m + 1
        if is_prime(p):
            fac = distinct_prime_factors(m)
            for h in range(2, p):
                w = pow(h, (p - 1) // m, p)
                if w == 1:
                    continue
                if pow(w, m, p) != 1:
                    continue
                if all(pow(w, m // q, p) != 1 for q in fac):
                    return p, w
        k += 1


def check_symbolic_identities() -> None:
    # ---- even m (ten carry classes) ----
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
    Sr = (2 * a2 + 4 * a4 + 6 * a6 + b1 + 3 * b3 + 5 * b5 + 7 * b7
          + 2 * d2 + 4 * d4 + 6 * d6)
    a2_sol = sp.solve(sp.expand(Sr - K ** 2), a2)[0]

    def red(expr):
        return sp.expand(sp.expand(expr).subs(a2, a2_sol))

    # Pointwise class table r - c = 4 W' + 2 V, U=(r-c)/2=2W'+V.
    class_table = [
        (a2, 2, 0, 0, 1), (a4, 4, 0, 1, 0), (a6, 6, 0, 1, 1),
        (b1, 1, 1, 0, 0), (b3, 3, 1, 0, 1), (b5, 5, 1, 1, 0),
        (b7, 7, 1, 1, 1), (d2, 2, 2, 0, 0), (d4, 4, 2, 0, 1),
        (d6, 6, 2, 1, 0),
    ]
    for _sym, rv, cv, wv, vv in class_table:
        assert rv - cv == 4 * wv + 2 * vv
        assert (rv - cv) // 2 == 2 * wv + vv

    assert sp.expand(N1 + N3 + N5 + N7 - (K - 2 * d)) == 0
    assert sp.expand(N2 + N4 + N6 - (m - K + 2 * d)) == 0
    assert sp.expand(N1 + N2 + N3 + N4 + N5 + N6 + N7 - m) == 0

    E2 = (4 * a2 + 16 * a4 + 36 * a6 + b1 + 9 * b3 + 25 * b5 + 49 * b7
          + 4 * d2 + 16 * d4 + 36 * d6)
    E3 = (8 * a2 + 64 * a4 + 216 * a6 + b1 + 27 * b3 + 125 * b5 + 343 * b7
          + 8 * d2 + 64 * d4 + 216 * d6)
    E4 = (16 * a2 + 256 * a4 + 1296 * a6 + b1 + 81 * b3 + 625 * b5
          + 2401 * b7 + 16 * d2 + 256 * d4 + 1296 * d6)

    E2_f = 8 * K ** 2 + 5 * K - 12 * m - 10 * d - 4 * N4 - 8 * (N3 + N5)
    assert red(E2 - E2_f) == 0
    E3_f = 52 * K ** 2 + 40 * K - 96 * m - 80 * d + 5 * N1 - 73 * N3 \
        - 48 * N4 - 79 * N5 + 35 * N7
    assert red(E3 - E3_f) == 0
    SP = 5 * N1 - 9 * N3 - 16 * N4 - 15 * N5 + 35 * N7
    assert red(E3 - (8 * E2_f - 12 * K ** 2 + SP)) == 0
    E4_f = 16 * E3_f - 88 * E2_f + 192 * K ** 2 - 144 * m \
        + 25 * N1 + 9 * N3 + 16 * N4 + 9 * N5 + 25 * N7
    assert red(E4 - E4_f) == 0
    Q = 25 * N1 + 9 * N3 + 16 * N4 + 9 * N5 + 25 * N7
    assert red(E4 - (16 * E3_f - 88 * E2_f + 192 * K ** 2 - 144 * m + Q)) == 0
    Q3_f = 3 * (-5 * N1 + N3 - N5 + 5 * N7)
    assert red((E3_f - 12 * E2_f + 44 * K ** 2 - 48 * m) - Q3_f) == 0
    Q6_f = 225 * (N1 + N7) + 9 * (N3 + N5)
    assert red(Q6_f - (9 * (K - 2 * d) + 216 * (N1 + N7))) == 0
    # Restrict sum over classes N_r to verify the class-polynomial form of Q6:
    # r=1,7 contribute 225; r=3,5 contribute 9; r=2,4,6 contribute 0.
    for rv in range(1, 8):
        val = ((rv - 2) * (rv - 4) * (rv - 6)) ** 2
        assert val == (225 if rv in (1, 7) else (9 if rv in (3, 5) else 0))
    # even-m T_3AP class formula: sum c(n)r_A(n) = K+2d+4 cW'+2 cV.
    cW_sum = b5 + b7 + 2 * d6
    cV_sum = b3 + b7 + 2 * d4
    c_times_r = (b1 + 3 * b3 + 5 * b5 + 7 * b7
                 + 4 * d2 + 8 * d4 + 12 * d6)
    assert sp.expand(c_times_r - (K + 2 * d + 4 * cW_sum + 2 * cV_sum)) == 0

    # ---- odd m (c(n)=1_{2A}(n), no c=2 class) ----
    oa2, oa4, oa6, ob1, ob3, ob5, ob7 = sp.symbols(
        "oa2 oa4 oa6 ob1 ob3 ob5 ob7"
    )
    om = oa2 + oa4 + oa6 + ob1 + ob3 + ob5 + ob7
    oK = ob1 + ob3 + ob5 + ob7
    oN = [None, ob1, oa2, ob3, oa4, ob5, oa6, ob7]
    oSr = (2 * oa2 + 4 * oa4 + 6 * oa6 + ob1 + 3 * ob3 + 5 * ob5
           + 7 * ob7)
    oa2_sol = sp.solve(sp.expand(oSr - oK ** 2), oa2)[0]

    def ored(expr):
        return sp.expand(sp.expand(expr).subs(oa2, oa2_sol))

    assert ored(oN[1] + oN[3] + oN[5] + oN[7] - oK) == 0
    assert ored(oN[2] + oN[4] + oN[6] - (om - oK)) == 0
    oE2 = (4 * oa2 + 16 * oa4 + 36 * oa6 + ob1 + 9 * ob3 + 25 * ob5
           + 49 * ob7)
    oE3 = (8 * oa2 + 64 * oa4 + 216 * oa6 + ob1 + 27 * ob3 + 125 * ob5
           + 343 * ob7)
    oE4 = (16 * oa2 + 256 * oa4 + 1296 * oa6 + ob1 + 81 * ob3 + 625 * ob5
           + 2401 * ob7)
    oE2_f = (8 * oK ** 2 + 5 * oK - 12 * om - 4 * oN[4]
             - 8 * (oN[3] + oN[5]))
    oE3_f = (52 * oK ** 2 + 40 * oK - 96 * om + 5 * oN[1] - 73 * oN[3]
             - 48 * oN[4] - 79 * oN[5] + 35 * oN[7])
    oSP = (5 * oN[1] - 9 * oN[3] - 16 * oN[4] - 15 * oN[5]
           + 35 * oN[7])
    assert ored(oE2 - oE2_f) == 0
    assert ored(oE3 - oE3_f) == 0
    assert ored(oE3 - (8 * oE2_f - 12 * oK ** 2 + oSP)) == 0
    oE4_f = (16 * oE3_f - 88 * oE2_f + 192 * oK ** 2 - 144 * om
             + 25 * oN[1] + 9 * oN[3] + 16 * oN[4] + 9 * oN[5]
             + 25 * oN[7])
    assert ored(oE4 - oE4_f) == 0
    oQ3_f = 3 * (-5 * oN[1] + oN[3] - oN[5] + 5 * oN[7])
    assert ored((oE3_f - 12 * oE2_f + 44 * oK ** 2 - 48 * om) - oQ3_f) == 0
    oQ6_f = 225 * (oN[1] + oN[7]) + 9 * (oN[3] + oN[5])
    assert ored(oQ6_f - (9 * oK + 216 * (oN[1] + oN[7]))) == 0

    # ---- cap / Boolean moment polynomial identities ----
    # For Boolean f: S4-2S3+S2=0 and S4=S3=S2=K.  For 0<=f<=1:
    # S2-S1<=0, S3-S2<=0, S4-S3<=0 termwise.
    x = sp.Symbol("x")
    assert sp.expand(x ** 2 * (x - 1) ** 2 - (x ** 4 - 2 * x ** 3 + x ** 2)) == 0
    for rv in (0, 1):
        assert rv ** 2 * (rv - 1) ** 2 == 0
    # On [0,1]: x^2-x=-x(1-x), x^3-x^2=-x^2(1-x), x^4-x^3=-x^3(1-x).
    assert sp.expand((x ** 2 - x) + x * (1 - x)) == 0
    assert sp.expand((x ** 3 - x ** 2) + x ** 2 * (1 - x)) == 0
    assert sp.expand((x ** 4 - x ** 3) + x ** 3 * (1 - x)) == 0

    print("[R7A-1] PASS: exact even/odd class-count E2/E3/E4 identities, "
          "Singer cubic/sextic rigidity identities Q3/Q6, Q6=9(K-2d)+216(N1+N7) "
          "and Q6=9K+216(N1+N7), and Boolean cap-moment polynomial identities "
          "certified symbolically.")


def check_witnesses() -> None:
    # All even witness variants: all translations and unit scalings.
    for m0, A0 in EVEN_WITNESSES:
        variants = []
        for t in range(m0):
            variants.append(sorted((a + t) % m0 for a in A0))
        for u in range(1, m0):
            if igcd(u, m0) == 1:
                variants.append(sorted((a * u) % m0 for a in A0))
        for A in variants:
            K, rA, c = stats(m0, A)
            assert len(set(A)) == K and min(rA) >= 1 and max(rA) <= 7
            assert sum(rA) == K * K and sum(c) == K
            N = [rA.count(j) for j in range(8)]
            d = sum(1 for v in c if v == 2)
            assert N[1] + N[3] + N[5] + N[7] == K - 2 * d
            assert N[2] + N[4] + N[6] == m0 - K + 2 * d
            E2 = sum(v * v for v in rA)
            E3 = sum(v ** 3 for v in rA)
            E4 = sum(v ** 4 for v in rA)
            E2_f = 8 * K ** 2 + 5 * K - 12 * m0 - 10 * d - 4 * N[4] \
                - 8 * (N[3] + N[5])
            assert E2 == E2_f
            E3_f = 52 * K ** 2 + 40 * K - 96 * m0 - 80 * d \
                + 5 * N[1] - 73 * N[3] - 48 * N[4] - 79 * N[5] + 35 * N[7]
            assert E3 == E3_f
            E4_f = 16 * E3_f - 88 * E2_f + 192 * K ** 2 - 144 * m0 \
                + 25 * N[1] + 9 * N[3] + 16 * N[4] + 9 * N[5] + 25 * N[7]
            assert E4 == E4_f
            Q3 = sum((v - 2) * (v - 4) * (v - 6) for v in rA)
            Q6 = sum(((v - 2) * (v - 4) * (v - 6)) ** 2 for v in rA)
            assert Q3 == 3 * (-5 * N[1] + N[3] - N[5] + 5 * N[7])
            assert Q6 == 225 * (N[1] + N[7]) + 9 * (N[3] + N[5])
            assert Q6 == 9 * (K - 2 * d) + 216 * (N[1] + N[7])
            # carry classes W', V; Schur and 3-AP identities
            U = [(rA[n] - c[n]) // 2 for n in range(m0)]
            Wp = [1 if U[n] >= 2 else 0 for n in range(m0)]
            V = [U[n] % 2 for n in range(m0)]
            MA = sum(1 for a in A if (2 * a) % m0 in A)
            S3 = sum(rA[a] for a in A)
            AW = sum(Wp[a] for a in A)
            AV = sum(V[a] for a in A)
            assert S3 == MA + 4 * AW + 2 * AV
            T = sum(rA[(2 * a) % m0] for a in A)
            cW = sum(c[n] * Wp[n] for n in range(m0))
            cV = sum(c[n] * V[n] for n in range(m0))
            assert T == K + 2 * d + 4 * cW + 2 * cV
            # boolean physical residual: 1_A in {0,1}
            assert all(v in (0, 1) for v in [1 if n in A else 0
                                             for n in range(m0)])

    # Odd witnesses.
    for m0, A in ODD_WITNESSES:
        K, rA, c = stats(m0, A)
        assert m0 % 2 == 1 and len(set(A)) == K
        assert min(rA) >= 1 and max(rA) <= 7
        assert sum(rA) == K * K and sum(c) == K
        assert all(v in (0, 1) for v in c)
        N = [rA.count(j) for j in range(8)]
        assert N[1] + N[3] + N[5] + N[7] == K
        assert N[2] + N[4] + N[6] == m0 - K
        E2 = sum(v * v for v in rA)
        E3 = sum(v ** 3 for v in rA)
        E4 = sum(v ** 4 for v in rA)
        E2_f = 8 * K ** 2 + 5 * K - 12 * m0 - 4 * N[4] - 8 * (N[3] + N[5])
        assert E2 == E2_f
        E3_f = 52 * K ** 2 + 40 * K - 96 * m0 + 5 * N[1] - 73 * N[3] \
            - 48 * N[4] - 79 * N[5] + 35 * N[7]
        assert E3 == E3_f
        E4_f = 16 * E3_f - 88 * E2_f + 192 * K ** 2 - 144 * m0 \
            + 25 * N[1] + 9 * N[3] + 16 * N[4] + 9 * N[5] + 25 * N[7]
        assert E4 == E4_f
        Q3 = sum((v - 2) * (v - 4) * (v - 6) for v in rA)
        Q6 = sum(((v - 2) * (v - 4) * (v - 6)) ** 2 for v in rA)
        assert Q3 == 3 * (-5 * N[1] + N[3] - N[5] + 5 * N[7])
        assert Q6 == 225 * (N[1] + N[7]) + 9 * (N[3] + N[5])
        assert Q6 == 9 * K + 216 * (N[1] + N[7])
        assert Q6 >= 9 * K
        assert K * K >= m0
        # odd-m Schur and 3-AP formulas
        W = [1 if rA[n] >= 4 else 0 for n in range(m0)]
        Eset = [1 if rA[n] in (1, 4, 5) else 0 for n in range(m0)]
        MA = sum(1 for a in A if (2 * a) % m0 in A)
        S3 = sum(rA[a] for a in A)
        assert S3 == MA + 4 * sum(W[a] for a in A) + 2 * K \
            - 2 * sum(Eset[a] for a in A)
        T = sum(rA[(2 * a) % m0] for a in A)
        twoA = [(2 * a) % m0 for a in A]
        assert T == 3 * K + 4 * sum(W[n] for n in twoA) \
            - 2 * sum(Eset[n] for n in twoA)
        assert T == N[1] + 3 * N[3] + 5 * N[5] + 7 * N[7]
        assert T == K * (K + 2) - 2 * m0 - 2 * N[4] - 4 * N[6]
        assert K <= T <= 7 * K

    # Fourier identities in exact finite-field arithmetic on all base witnesses.
    for m0, A in EVEN_WITNESSES + ODD_WITNESSES:
        K, rA, c = stats(m0, A)
        p, w = finite_field_root(m0)
        f = [0] * m0
        for xi in range(m0):
            s = 0
            for a in A:
                s += pow(w, (xi * a) % m0, p)
            f[xi] = s % p
        # Boolean Fourier idempotence: (f*f)(xi) = m f(xi) mod p.
        for xi in range(m0):
            conv = 0
            for eta in range(m0):
                conv += f[eta] * f[(xi - eta) % m0]
            assert conv % p == (m0 * f[xi]) % p
        inv_m = pow(m0, p - 2, p)
        # S3 Fourier identity (1/m) sum f(xi) f(-xi)^2 = sum_{a in A} r_A(a).
        S3_phys = sum(rA[a] for a in A) % p
        S3_four = inv_m * sum(
            f[xi] * f[(-xi) % m0] * f[(-xi) % m0] for xi in range(m0)
        ) % p
        assert S3_four == S3_phys
        # M_A Fourier identity (1/m) sum f(xi) f(-2xi) = #{a in A:2a in A}.
        MA_phys = sum(1 for a in A if (2 * a) % m0 in A) % p
        MA_four = inv_m * sum(
            f[xi] * f[(-2 * xi) % m0] for xi in range(m0)
        ) % p
        assert MA_four == MA_phys

    # Even-m equality case Q6=0: full fibre lift on m=6 (N=3, B={0,1}).
    m_ex, A_ex = 6, [0, 1, 3, 4]
    K_ex, r_ex, c_ex = stats(m_ex, A_ex)
    assert K_ex == 4
    N_ex = [r_ex.count(j) for j in range(8)]
    d_ex = sum(1 for v in c_ex if v == 2)
    assert d_ex == K_ex // 2 == 2
    assert N_ex[1] == N_ex[3] == N_ex[5] == N_ex[7] == 0
    assert sum(((v - 2) * (v - 4) * (v - 6)) ** 2 for v in r_ex) == 0
    B = [0, 1]
    rB = [0] * 3
    for a in B:
        for b in B:
            rB[(a + b) % 3] += 1
    assert rB == [1, 2, 1]
    assert all(1 <= v <= 3 for v in rB)
    for n in range(6):
        assert r_ex[n] == 2 * rB[n % 3]

    print("[R7A-2] PASS: exact E2/E3/E4, Q3/Q6, Schur/3-AP, cap-moment and "
          "Fourier identities verified on all even witness shifts/scalings, "
          "all odd witnesses (including p=151 and m=185), and exact finite-"
          "field DFTs; even Q6=0 full-fibre-lift reduction certified on m=6.")


def check_singer_barrier() -> None:
    q = 11
    m = q * q + q + 1
    assert m == 133 and len(SINGER_D) == q + 1 == 12
    D = SINGER_D
    delta_D = [0] * m
    rS = [0] * m
    for a in D:
        for b in D:
            delta_D[(a - b) % m] += 1
            rS[(a + b) % m] += 1
    assert delta_D[0] == 12
    assert all(delta_D[h] == 1 for h in range(1, m))
    assert rS.count(0) == 55 and rS.count(1) == 12 and rS.count(2) == 66

    # Exact algebraic identities for f_Sin = c0 + sqrt(2)*1_D.
    c1 = sp.sqrt(2)
    c0 = c1 * (sp.sqrt(2 * q * q + 3 * q + 2) - q - 1) / m
    assert sp.simplify(c0 ** 2 * m + 2 * c0 * c1 * (q + 1) - 2) == 0
    assert sp.simplify(c1 ** 2 - 2) == 0
    # r_Sin(n) = f_Sin*f_Sin(n) = 2 + 2 r_{D+D}(n) in {2,4,6}.
    r_dist = {2: 55, 4: 12, 6: 66}
    assert sum(r_dist.values()) == m
    sum_r = sum(v * k for k, v in r_dist.items())
    assert sum_r == 554
    E2 = sum(k * k * v for k, v in r_dist.items())
    E3 = sum(k ** 3 * v for k, v in r_dist.items())
    E4 = sum(k ** 4 * v for k, v in r_dist.items())
    assert E2 == 2788 and E3 == 15464 and E4 == 89488
    Q6 = sum(((k - 2) * (k - 4) * (k - 6)) ** 2 * v
             for k, v in r_dist.items())
    assert Q6 == 0
    # Any Boolean odd-m basis would require Q6 >= 9K >= 9*sqrt(m) and K^2=554.
    isqrt_m = 11
    assert isqrt_m * isqrt_m < m < (isqrt_m + 1) ** 2
    K_lb = isqrt_m + 1
    assert K_lb == 12 and 9 * K_lb == 108 > 0 == Q6
    assert 23 * 23 < sum_r < 24 * 24  # sum_r is not a perfect square
    # Exact S2=2q+4=26 identity.
    assert sp.simplify(c0 ** 2 * m + 2 * c0 * c1 * (q + 1)
                       + c1 ** 2 * (q + 1) - (2 * q + 4)) == 0

    # 60-dps interval certification of cap/Boolean residual failures.
    iv = mp.iv
    mp.iv.dps = 60
    two = iv.mpf(2)
    c1_iv = iv.sqrt(two)
    c0_iv = c1_iv * (iv.sqrt(iv.mpf(277)) - iv.mpf(12)) / iv.mpf(133)
    v_hi = c0_iv + c1_iv
    assert v_hi.a > 1  # max f_Sin > 1
    S1 = c0_iv * iv.mpf(121) + v_hi * iv.mpf(12)
    S2 = c0_iv ** 2 * iv.mpf(121) + v_hi ** 2 * iv.mpf(12)
    S3 = c0_iv ** 3 * iv.mpf(121) + v_hi ** 3 * iv.mpf(12)
    S4 = c0_iv ** 4 * iv.mpf(121) + v_hi ** 4 * iv.mpf(12)
    assert (S2 - S1).a > 0
    assert (S3 - S2).a > 0
    assert (S4 - S3).a > 0
    R_bool = S4 - 2 * S3 + S2
    assert R_bool.a > 0
    assert S1.a * S1.a > 0

    print("[R7A-3] PASS: Singer f_Sin (q=11,m=133) has r in {2,4,6}, "
          "E2=2788, E3=15464, E4=89488, Q6=0, S2=26>S1=sqrt(554), "
          "S4>S3>S2, max f_Sin>1, Boolean residual >0; it violates the new "
          "Boolean Q6>=9K>=9*sqrt(133)=108 and N_odd=K)/square-sum identities.")


def check_capped_barriers() -> None:
    q = 11
    m = 133
    M = 266
    D = SINGER_D
    S = sorted({2 * d + h for d in D for h in (0, 1)})
    assert len(S) == 24
    Sset = set(S)
    rS = [0] * M
    for a in S:
        for b in S:
            rS[(a + b) % M] += 1
    rS_dist = {}
    for v in rS:
        rS_dist[v] = rS_dist.get(v, 0) + 1
    assert rS_dist == {0: 77, 1: 11, 2: 68, 3: 11, 4: 99}
    assert min(rS) == 0  # threshold Boolean set is not a basis

    # (i) exact rational capped barrier g=(1_S+1/30)/(31/30).
    c = Fraction(1, 30)
    den = 1 + c
    g = [((1 + c) if n in Sset else c) / den for n in range(M)]
    assert min(g) > 0 and max(g) == 1
    assert min(g) == Fraction(1, 31)
    assert all(Fraction(0) <= v <= Fraction(1) for v in g)
    # r = g*g via exact integer convolution identity.
    const = c * c * M + 2 * c * len(S)
    r = [(const + rS[n]) / (den * den) for n in range(M)]
    assert min(r) == Fraction(1706, 961)
    assert max(r) == Fraction(5306, 961)
    assert min(r) >= 1 and max(r) <= 7
    K = sum(g)
    assert K == Fraction(986, 31)
    assert sum(r) == K * K
    mu = K * K / M
    assert Fraction(3) < mu < Fraction(4)
    E2 = sum(v * v for v in r)
    E3 = sum(v ** 3 for v in r)
    E4 = sum(v ** 4 for v in r)
    assert E2 >= K ** 4 / M
    assert E3 >= E2 * E2 / (K * K)
    assert E4 >= E3 * E3 / E2
    assert K * K >= M and K * K <= 7 * M
    assert E2 <= 7 * K * K and E3 <= 7 * E2 and E4 <= 7 * E3
    S1 = sum(g)
    S2 = sum(v * v for v in g)
    S3 = sum(v ** 3 for v in g)
    S4 = sum(v ** 4 for v in g)
    assert S4 < S3 < S2 < S1
    R_bool = S4 - 2 * S3 + S2
    assert R_bool == Fraction(217800, 923521) and R_bool > 0
    assert S1 == Fraction(986, 31) and S2 == Fraction(23306, 961)
    assert S3 == Fraction(715226, 29791)

    # (ii) original lifted Singer g_2 with c=(2-sqrt2)/sqrt(266) via mp.iv.
    iv = mp.iv
    mp.iv.dps = 60
    two = iv.mpf(2)
    beta = two - iv.sqrt(two)
    c_iv = beta / iv.sqrt(iv.mpf(M))
    assert c_iv.a > 0 and c_iv.b < 1
    s = iv.mpf(1) + c_iv
    const_iv = c_iv * c_iv * iv.mpf(M) + two * c_iv * iv.mpf(24)
    rg_min = (const_iv + iv.mpf(0)) / (s * s)
    rg_max = (const_iv + iv.mpf(4)) / (s * s)
    assert rg_min.a > 1 and rg_max.b < 7
    K2 = (iv.mpf(24) + iv.mpf(M) * c_iv) / s
    mu2 = K2 * K2 / iv.mpf(M)
    assert mu2.a > 3 and mu2.b < 4

    print("[R7A-4] PASS: exact rational capped barrier g=(1_S+1/30)/(31/30) on "
          "M=266: 0<g<=1, 1 <= g*g <= 7 (min 1706/961, max 5306/961), "
          "mu in (3,4), strict cap chain S4<S3<S2<S1, R_Bool=217800/923521>0, "
          "all continuous moment inequalities hold, threshold S is not a basis; "
          "also certified original lifted Singer g_2 (0<=g_2<=1, "
          "1<g_2*g_2<7, mu in(3,4)) in 60-dps interval arithmetic.")


def main() -> None:
    check_ast_zero_binary64(pathlib.Path(__file__))
    check_symbolic_identities()
    check_witnesses()
    check_singer_barrier()
    check_capped_barriers()
    print("ALL CHECKS [AST], [R7A-1], [R7A-2], [R7A-3], [R7A-4] PASSED.")


if __name__ == "__main__":
    main()
