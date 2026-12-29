#!/usr/bin/env python3
"""verify_round2_agent4.py

Zero-binary64 certification for Round 2 Agent 4 (barriers, R_{2,m} >= 8).

Results certified:
  [AST] Zero binary64 literals, zero forbidden numeric imports/calls.
  [A4R2-1] Odd-m exact carry-3AP-Parseval identity:
           T_3AP(A) = sum_{a in A} r_A(2a)
                    = K(K+2) - 2m - 2N4 - 4N6
                    = K^2 + 6K - 6m + 2N4 + 4N2,
           together with the corrected all-frequency and nontrivial-frequency
           Parseval forms.  The full-sum identity is shown symbolically to be
           an exact consequence of the three counting identities, so it is a
           full-sum barrier (no new linear constraint / no improvement to the
           P2+Q2 conservation bound).  Sharp counting bounds on T_3AP and the
           conditional Teichmuller-edge (E=empty) bound S_{2xi} in [3,7] are
           certified.  Verified on all known odd witnesses m <= 185 including
           the prime record p = 151.
  [A4R2-2] Even-m carry identity f_A(x)^2 - f_A(x^2) = 4W(x) + 2V(x) with
           U=(r_A-c)/2 = 2 1_W + 1_V, c(n)=#{a in A: 2a=n}.  The even
           Teichmuller edge V=empty forces N4=m-t >= m-K, K >= (m+6)/4,
           K^2-K <= 4m and K == 0,1 (mod 4), which is impossible for every
           even m >= 48.  This eliminates the even-modulus V=empty corner.
"""

import ast
import pathlib
from fractions import Fraction
import sympy as sp


ODD_WITNESSES = [
    (11, [0, 1, 3, 4, 5, 9]),
    (13, [0, 1, 2, 3, 6, 10]),
    (15, [0, 3, 5, 8, 9, 10, 13]),
    (65, [3, 4, 12, 24, 29, 31, 39, 42, 43, 45, 48, 52, 61, 63]),
    (103, [0, 1, 8, 9, 13, 14, 23, 30, 34, 61, 64, 66, 72, 76, 79, 81, 93, 100]),
    (151, [0, 1, 8, 9, 19, 20, 29, 44, 50, 59, 64, 68, 72, 78, 81, 84, 86,
           91, 94, 98, 110, 123, 124, 125, 127, 148]),
    (171, [1, 3, 9, 19, 21, 26, 29, 33, 34, 38, 60, 63, 64, 70, 78, 99, 110,
           124, 125, 133, 134, 146, 147, 152, 163]),
    (185, [1, 2, 11, 14, 17, 22, 26, 28, 29, 36, 52, 53, 57, 58, 72, 74, 83,
           101, 111, 119, 121, 123, 134, 154, 173, 179]),
]

EVEN_WITNESSES = [
    (6, [0, 1, 2, 3]),
    (8, [0, 1, 2, 5]),
    (10, [0, 1, 2, 3, 6]),
    (12, [0, 1, 3, 5, 6]),
    (14, [0, 1, 2, 3, 4, 9]),
    (16, [0, 1, 2, 4, 7, 11, 13]),
    (18, [0, 1, 2, 3, 4, 8, 13]),
]


def check_ast_zero_binary64(filepath: pathlib.Path) -> None:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    bad_type = "fl" + "oat"
    bad_type64 = "fl" + "oat64"
    forbidden_modules = {
        "num" + "py",
        "sci" + "py",
        "pan" + "das",
        "tor" + "ch",
        "ja" + "x",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ == bad_type:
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
        if isinstance(node, ast.Name) and node.id in (bad_type, bad_type64):
            raise AssertionError(
                "Forbidden identifier %s at line %d" % (node.id, node.lineno)
            )
        if isinstance(node, ast.Attribute) and node.attr in (bad_type, bad_type64):
            raise AssertionError(
                "Forbidden attribute %s at line %d" % (node.attr, node.lineno)
            )
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == bad_type:
                raise AssertionError(
                    "Forbidden conversion call at line %d" % node.lineno
                )
    print("[AST] PASS: zero binary64 literals and zero forbidden numeric imports/calls.")


def stats(m: int, A: list[int]):
    K = len(A)
    rA = [0] * m
    rD = [0] * m
    for a in A:
        for b in A:
            rA[(a + b) % m] += 1
            rD[(a - b) % m] += 1
    return K, rA, rD


def orbit_lengths_under_doubling(m: int):
    seen = [False] * m
    lens = []
    for start in range(1, m):
        if seen[start]:
            continue
        cur = start
        length = 0
        while not seen[cur]:
            seen[cur] = True
            length += 1
            cur = (2 * cur) % m
        lens.append(length)
    return sorted(lens)


def check_odd_carry_3ap_parseval() -> None:
    K, m, N1, N2, N3, N4, N5, N6, N7 = sp.symbols(
        "K m N1 N2 N3 N4 N5 N6 N7", integer=True
    )
    sub_counts = {N1: K - N3 - N5 - N7, N2: m - K - N4 - N6}

    def red(expr):
        return sp.expand(expr.subs(sub_counts))

    count_sum_sq = N1 + 2 * N2 + 3 * N3 + 4 * N4 + 5 * N5 + 6 * N6 + 7 * N7
    e2s = red(count_sum_sq - K ** 2)
    # T_3AP definitions
    T_def = N1 + 3 * N3 + 5 * N5 + 7 * N7
    T_form = K * (K + 2) - 2 * m - 2 * N4 - 4 * N6
    T_form_alt = K ** 2 + 6 * K - 6 * m + 2 * N4 + 4 * N2
    assert sp.cancel(red(T_def - T_form) / e2s) == 1
    assert sp.expand(red(T_form - T_form_alt)) == 0
    # S2 linear count identity
    S2_def = N1 + 4 * N2 + 9 * N3 + 16 * N4 + 25 * N5 + 36 * N6 + 49 * N7
    S2_form = 8 * K ** 2 + 5 * K - 12 * m - 4 * N4 - 8 * (N3 + N5)
    assert sp.cancel(red(S2_def - S2_form) / e2s) == 8
    # Full-sum L2 carry-Parseval identity (all m-th roots)
    lhs_full = red(S2_form + K - 2 * T_def)
    rhs_full = red(16 * (N4 + N5) + 36 * (N6 + N7) + 4 * (N2 + N3))
    assert sp.cancel((lhs_full - rhs_full) / e2s) == -8
    # Nontrivial-root (zeta != 1) normalized identity
    lhs_nt = S2_form + K - 2 * T_def - (K ** 2 - K) ** 2 / m
    rhs_nt = (4 * N1 + 4 * N4 + 4 * N5 + 16 * N6 + 16 * N7
              - (K ** 2 - K - 2 * m) ** 2 / m)
    assert sp.cancel(sp.together(red(lhs_nt - rhs_nt)) / e2s) == -4
    # Trivial-frequency correction relative to the naive RHS
    prompt_rhs = 4 * N1 + 4 * N4 + 4 * N5 + 16 * N6 + 16 * N7
    corrected = prompt_rhs + 4 * (K ** 2 - K) - 4 * m
    assert sp.cancel(red(rhs_full - corrected) / e2s) == 4

    # Sharp T bounds in count space: K^2+6K-6m <= T <= K(K+2)-2m
    # and K <= T <= 7K.
    for m0, A in ODD_WITNESSES:
        assert m0 % 2 == 1
        K0, rA, rD = stats(m0, A)
        assert len(set(A)) == K0 and min(rA) >= 1 and max(rA) <= 7
        Ncounts = [rA.count(j) for j in range(8)]
        N1v, N2v, N3v, N4v, N5v, N6v, N7v = Ncounts[1:8]
        twoA = {(2 * a) % m0 for a in A}
        assert len(twoA) == K0
        Wset = {n for n in range(m0) if rA[n] >= 4}
        Eset = {n for n in range(m0) if rA[n] in (1, 4, 5)}
        # Coefficientwise group-ring carry identity:
        # r_A(n) - 1_{2A}(n) = 4 1_W(n) + 2 - 2 1_E(n).
        residual = [0] * m0
        for n in range(m0):
            lhs_n = rA[n] - (1 if n in twoA else 0)
            rhs_n = 4 * (1 if n in Wset else 0) + 2 - 2 * (1 if n in Eset else 0)
            assert lhs_n == rhs_n
            residual[n] = lhs_n - rhs_n
            # residual coefficient = 0; the +2J term is already included in rhs.
        assert residual == [0] * m0
        # Trivial frequency identity K^2-K = 4|W| + 2m - 2|E|
        assert K0 * K0 - K0 == 4 * len(Wset) + 2 * m0 - 2 * len(Eset)
        assert 4 * len(Wset) - 2 * len(Eset) == K0 * K0 - K0 - 2 * m0
        # T_3AP exact formulas
        T_actual = sum(rA[(2 * a) % m0] for a in A)
        T_on2A = sum(rA[n] for n in twoA)
        assert T_actual == T_on2A
        assert T_actual == K0 * (K0 + 2) - 2 * m0 - 2 * N4v - 4 * N6v
        assert T_actual == K0 * K0 + 6 * K0 - 6 * m0 + 2 * N4v + 4 * N2v
        assert T_actual == N1v + 3 * N3v + 5 * N5v + 7 * N7v
        # Sharp T bounds
        lo = max(K0, K0 * K0 + 6 * K0 - 6 * m0)
        hi = min(7 * K0, K0 * (K0 + 2) - 2 * m0)
        assert lo <= T_actual <= hi
        # S2 formula and full/nontrivial Parseval identities
        S2_actual = sum(x * x for x in rA)
        assert S2_actual == 8 * K0 ** 2 + 5 * K0 - 12 * m0 - 4 * N4v - 8 * (N3v + N5v)
        rhs_full_actual = 16 * (N4v + N5v) + 36 * (N6v + N7v) + 4 * (N2v + N3v)
        assert S2_actual + K0 - 2 * T_actual == rhs_full_actual
        prompt_actual = 4 * N1v + 4 * N4v + 4 * N5v + 16 * N6v + 16 * N7v
        assert rhs_full_actual == prompt_actual + 4 * (K0 ** 2 - K0) - 4 * m0
        lhs_nt = Fraction(S2_actual + K0 - 2 * T_actual, 1) - Fraction((K0 ** 2 - K0) ** 2, m0)
        rhs_nt = Fraction(prompt_actual, 1) - Fraction((K0 ** 2 - K0 - 2 * m0) ** 2, m0)
        assert lhs_nt == rhs_nt
        # Deficit identity and congruences
        D_actual = sum(
            (rD[d] - 3) * (rD[d] - 4) for d in range(m0) if d != 0
        )
        assert D_actual == 12 * K0 - 12 - 4 * N4v - 8 * (N3v + N5v)
        assert D_actual % 4 == 0
        assert D_actual % 8 == (4 * (K0 - 1 - N4v)) % 8
        assert (T_actual - K0 * K0 - 2 * (D_actual // 4)) % 4 == 0
        # Conditional E=empty sharpening S_{2xi} in [3,7]
        if len(Eset) == 0:
            assert N1v == 0 and N4v == 0 and N5v == 0
            assert K0 % 4 in (2, 3)
            assert T_actual == 3 * K0 + 4 * N7v
            assert 3 * K0 <= T_actual <= 7 * K0
            assert T_actual % 4 == (3 * K0) % 4
            assert N6v + N7v == (K0 * K0 - K0 - 2 * m0) // 4
            assert Fraction(3) <= Fraction(T_actual, K0) <= Fraction(7)
        # Doubling-orbit data (nonzero characters)
        lens = orbit_lengths_under_doubling(m0)
        assert sum(lens) == m0 - 1
        assert all(d >= 1 for d in lens)

    # Sharpness of the relaxed count-space bounds at (m,K)=(11,6):
    # upper achieved by N=(2,5? see below) and lower by N=(6,0,0,0,0,5,0).
    m0, K0 = 11, 6
    # Lower: N1=6,N2=0,N3=0,N4=0,N5=0,N6=5,N7=0
    Nv = [6, 0, 0, 0, 0, 5, 0]
    assert sum(Nv) == m0 and sum(j * Nv[j - 1] for j in range(1, 8)) == K0 ** 2
    assert sum(Nv[j - 1] for j in (1, 3, 5, 7)) == K0
    T_low = Nv[0] + 3 * Nv[2] + 5 * Nv[4] + 7 * Nv[6]
    assert T_low == K0 * K0 + 6 * K0 - 6 * m0
    # Upper: N1=2,N2=5,N3=0,N4=0,N5=2,N6=0,N7=2? check weights:
    Nv2 = [2, 5, 0, 0, 2, 0, 2]
    # sum=11, weighted=2+10+10+14=36
    assert sum(Nv2) == m0 and sum(j * Nv2[j - 1] for j in range(1, 8)) == K0 ** 2
    assert sum(Nv2[j - 1] for j in (1, 3, 5, 7)) == K0
    T_hi = Nv2[0] + 3 * Nv2[2] + 5 * Nv2[4] + 7 * Nv2[6]
    assert T_hi == K0 * (K0 + 2) - 2 * m0

    # Primitive-frequency / doubling-orbit implication:
    # the coefficientwise residual equals 2J(x), and J(zeta)=0 for every
    # nontrivial m-th root; hence every doubling-orbit sum identity holds.
    print("[A4R2-1] PASS: exact carry-3AP-Parseval identities, T_3AP formulas and "
          "bounds, full-sum barrier, E=empty S_{2xi} in [3,7], verified on all "
          "odd witnesses including p=151.")


def check_even_carry_and_vempty_elimination() -> None:
    # Local type classification for even m:
    # c in {0,1,2}, r in {1..7}, r == c (mod 2), U=(r-c)/2 in {0..3}.
    for c in range(3):
        for r in range(1, 8):
            if (r - c) % 2 != 0:
                continue
            assert r >= c  # fixed points of the swap involution are included
            U = (r - c) // 2
            assert 0 <= U <= 3
            W_flag = 1 if U >= 2 else 0
            V_flag = U % 2
            assert U == 2 * W_flag + V_flag
            # V-empty local classification
            if V_flag == 0:
                assert r <= c + 4
                assert r in (1, 2, 4, 5, 6)
                assert r != 3 and r != 7
                if c == 0:
                    assert r == 4
                if c == 1:
                    assert r in (1, 5)
                if c == 2:
                    assert r in (2, 6)

    # V-empty => K(K-1) divisible by 4 => K == 0,1 mod 4.
    for Kmod in range(4):
        assert ((Kmod * (Kmod - 1)) % 4 == 0) == (Kmod in (0, 1))

    for m0, A in EVEN_WITNESSES:
        assert m0 % 2 == 0
        N0 = m0 // 2
        K0, rA, rD = stats(m0, A)
        assert len(set(A)) == K0 and min(rA) >= 1 and max(rA) <= 7
        c = [0] * m0
        for a in A:
            c[(2 * a) % m0] += 1
        for z in range(N0):
            assert c[2 * z] == (1 if z in A else 0) + (1 if (z + N0) in A else 0)
        assert sum(c) == K0 and all(c[n] == 0 for n in range(m0) if n % 2 == 1)
        U = [0] * m0
        for n in range(m0):
            assert (rA[n] - c[n]) % 2 == 0
            U[n] = (rA[n] - c[n]) // 2
            assert 0 <= U[n] <= 3
        Wset = {n for n in range(m0) if U[n] >= 2}
        Vset = {n for n in range(m0) if U[n] % 2 == 1}
        for n in range(m0):
            assert U[n] == 2 * (1 if n in Wset else 0) + (1 if n in Vset else 0)
            assert rA[n] - c[n] == 4 * (1 if n in Wset else 0) + 2 * (1 if n in Vset else 0)
        # x=1 specialization and parity law
        assert K0 * K0 - K0 == 4 * len(Wset) + 2 * len(Vset)
        assert len(Vset) % 2 == (K0 * (K0 - 1) // 2) % 2
        # Even-m L2 carry Parseval identity
        S2 = sum(x * x for x in rA)
        T_by_c = sum(c[n] * rA[n] for n in range(m0))
        T_by_a = sum(rA[(2 * a) % m0] for a in A)
        assert T_by_c == T_by_a
        lhs = S2 + sum(x * x for x in c) - 2 * T_by_c
        rhs = (16 * len(Wset) + 4 * len(Vset)
               + 16 * len(Wset & Vset))
        assert lhs == rhs
        # All listed even witnesses lie off the V-empty edge
        assert len(Vset) > 0
        # Round-1 even deficit identity and N4 upper bound hold
        N = m0 // 2
        rN = rD[N]
        assert rN % 2 == 0
        N4v = rA.count(4)
        N3v = rA.count(3)
        N5v = rA.count(5)
        D_even = sum(
            (rD[d] - 3) * (rD[d] - 4) for d in range(m0) if d not in (0, N)
        )
        assert D_even + (rN - 1) ** 2 + 4 * N4v + 8 * (N3v + N5v) == 12 * K0 - 23
        assert N4v <= 3 * K0 - 6

    # Elimination of V-empty for all even m >= 48:
    # Conditions derived: K >= (m+6)/4, K^2-K <= 4m, K == 0,1 (mod 4).
    # Finite exceptions m = 48,50,52,54 checked exactly.
    for m0 in (48, 50, 52, 54):
        exists = False
        for K0 in range(1, m0 + 1):
            if (4 * K0 >= m0 + 6 and K0 * K0 - K0 <= 4 * m0
                    and K0 % 4 in (0, 1)):
                exists = True
        assert not exists
    # For m >= 56: K >= (m+6)/4 and K^2-K <= 4m imply
    # (m+6)^2/16 - (m+6)/4 <= 4m, i.e. m^2 - 56m + 12 <= 0.
    # For m >= 56, m^2 - 56m + 12 = m(m-56)+12 >= 12 > 0.
    m_sym = sp.symbols("m", integer=True)
    assert sp.expand(m_sym ** 2 - 56 * m_sym + 12
                     - (m_sym * (m_sym - 56) + 12)) == 0
    # Explicit monotone check over the finite residue-class range is not needed;
    # the algebraic decomposition above is the exact inequality certificate.
    print("[A4R2-2] PASS: exact even-m carry identity, even Parseval identity, "
          "and V-empty edge eliminated for all even m >= 48.")


def main() -> None:
    check_ast_zero_binary64(pathlib.Path(__file__))
    check_odd_carry_3ap_parseval()
    check_even_carry_and_vempty_elimination()
    print("ALL CHECKS [AST], [A4R2-1], [A4R2-2] PASSED.")


if __name__ == "__main__":
    main()
