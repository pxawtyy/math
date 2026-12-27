#!/usr/bin/env python3
"""
Exact zero-float64 verifier for Frente Viva 1 (R_{2,m} >= 8 in Z/mZ, barriers.tex):
  [AST]  Zero float64 literals / float() calls in certification path.
  [F1-1] Even-m (m = 2N) tighter deficit identity (12K - 23), bilateral parity balance,
         exact quadrature locking max E_w[cos^2 psi] = (2 - sqrt(3))/4 at x = 2*sqrt(3),
         exact even-sum cross-identity 2*sum r0*r1 = 6*K0*K1 - 6*N + D_od + 2*N4_odd,
         and concrete witness verification on m = 16.
  [F1-2] Coupled (A, S, T) non-flatness ratio sqrt(1 + (mu-3)(4-mu)/mu) and
         exact Hadamard/Paley endpoint lower bound N_4 >= (3/10)*K - O(1).
  [F1-3] Unconditional all-m cyclic (m, K, lam) DS elimination for lam not in {3, 4}, m > 175
         (and ZERO for lam >= 7), plus Turyn Subgroup-Descent (1475, 67, 3) -> (25, 9, 3).
  [F1-4] Bilateral Box Barrier Theorem:
         (a) Paley Square-Root Barrier f_0: exact D_4 Galois criterion for all primes p > 3;
         (b) Positive Singer Barrier f_Sin = c0(q) + sqrt(2)*1_D (m = q^2+q+1):
             exact A0 = 2, ||f||_2^2 = 2q + 4, boolean residual (6 - 4*sqrt(2))*q + O(1),
             and mu-interval [(3+sqrt(5))/2, (15-sqrt(29))/2] strictly containing [3, 4].
  [F1-5] Base-b Cross Sparse Mod-4 Barrier A_cross in Z/(b^2)Z (odd b in [5..19]):
         exact |A_cross| = 2b - 1, |W(A_cross)| <= 3b - 2 < (3/2)*K < 4K, E_2 > b^3.
"""
import ast
import math
import sympy as sp


def check_ast_zero_float(src_text):
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("Forbidden float() call")
    return True


def verify_f1_1_even_m():
    N1, N2e, N2o, N3, N4e, N4o, N5, N6e, N6o, N7 = sp.symbols(
        "N1 N2e N2o N3 N4e N4o N5 N6e N6o N7", integer=True
    )
    rDm2 = sp.symbols("rDm2", integer=True)
    S0 = N1 + N2e + N2o + N3 + N4e + N4o + N5 + N6e + N6o + N7
    S1 = N1 + 2*(N2e + N2o) + 3*N3 + 4*(N4e + N4o) + 5*N5 + 6*(N6e + N6o) + 7*N7
    S2 = N1 + 4*(N2e + N2o) + 9*N3 + 16*(N4e + N4o) + 25*N5 + 36*(N6e + N6o) + 49*N7
    K = (N1 + N3 + N5 + N7) + rDm2
    D_def = sp.expand((S2 - S1) - 7*(S1 - K) + 12*(S0 - 1))
    assert sp.expand(D_def + 4*(N4e + N4o) + 8*(N3 + N5) - (12*K - 12 - 5*rDm2)) == 0
    assert sp.expand((rDm2 - 3)*(rDm2 - 4) + 5*rDm2 - ((rDm2 - 1)**2 + 11)) == 0

    x, N = sp.symbols("x N", positive=True)
    K0K1 = x * N / 2
    assert sp.simplify(14*K0K1 - 12*N - 4*K0K1**2 / N - N*(x - 3)*(4 - x)) == 0
    ratio = (x - 3)*(4 - x) / ((x - 2)*(6 - x))
    crits = [c for c in sp.solve(sp.diff(ratio, x), x) if c.is_real and 3 <= c <= 4]
    assert crits == [2*sp.sqrt(3)]
    assert sp.simplify(ratio.subs(x, 2*sp.sqrt(3)) - (2 - sp.sqrt(3))/4) == 0

    K0, K1, Ded, Dod = sp.symbols("K0 K1 Ded Dod", integer=True)
    Ks = K0 + K1
    E_B = Ks**2 + 7*(K0**2 + K1**2) - 8*K0*K1 - 6*N - 7*Ks + 12 + Ded + 2*N4o
    S_even2 = 8*(K0**2 + K1**2) - 12*N + 5*(Ks - rDm2) - 4*N4e - 8*(N3 + N5)
    deficit_sub = {Ded: 12*Ks - 12 - 5*rDm2 - Dod - 4*N4e - 4*N4o - 8*(N3 + N5)}
    cross_even = sp.expand((S_even2 - E_B).subs(deficit_sub))
    assert sp.expand(cross_even - (6*K0*K1 - 6*N + Dod + 2*N4o)) == 0

    # Concrete witness check (m = 16, K = 7)
    m_w, A_w = 16, [0, 1, 2, 4, 7, 11, 13]
    rA = [0]*m_w
    rD = [0]*m_w
    for a in A_w:
        for b in A_w:
            rA[(a + b) % m_w] += 1
            rD[(a - b) % m_w] += 1
    assert min(rA) >= 1 and max(rA) <= 7
    Nw = m_w // 2
    B0 = [a // 2 for a in A_w if a % 2 == 0]
    B1 = [(a - 1) // 2 for a in A_w if a % 2 == 1]
    r00 = [0]*Nw
    r11 = [0]*Nw
    for a in B0:
        for b in B0:
            r00[(a + b) % Nw] += 1
    for a in B1:
        for b in B1:
            r11[(a + b) % Nw] += 1
    cross_val = 2 * sum(r00[j] * r11[(j - 1) % Nw] for j in range(Nw))
    D_od = sum((rD[2*d + 1] - 3)*(rD[2*d + 1] - 4) for d in range(Nw))
    N4_o = sum(1 for j in range(Nw) if rA[2*j + 1] == 4)
    assert cross_val == 6*len(B0)*len(B1) - 6*Nw + D_od + 2*N4_o
    D_tot = sum((rD[d] - 3)*(rD[d] - 4) for d in range(1, m_w))
    assert D_tot + 4*rA.count(4) + 8*(rA.count(3) + rA.count(5)) == 12*len(A_w) - 12 - 5*rD[Nw]
    print("[F1-1] PASS")


def verify_f1_2_ast_and_hadamard():
    alpha = sp.Symbol("alpha", positive=True)
    mu = 2 + 4*alpha
    ratio2 = sp.simplify((4*alpha*(1 - alpha))**2 / (alpha*(1 - alpha)*mu))
    assert sp.simplify(ratio2 - (1 + (mu - 3)*(4 - mu)/mu)) == 0
    assert ratio2.subs(alpha, sp.Rational(3, 8)) == sp.Rational(15, 14)

    a1, a3, a4, a5, a7, t = sp.symbols("a1 a3 a4 a5 a7 t", positive=True)
    c = (2*a4 + a3 - a1 + a7 - a5) / 2
    m_s = t**2
    S_sz = (m_s - 1) / 2
    K2_s = 4*t**2 + 4*c*t
    LHS = (6 - K2_s / m_s) * S_sz + (a7 - a5)*2*t
    RHS = (t / 2) * (2*t + c - 4)
    diff_t = sp.expand(sp.series(LHS - RHS, t, sp.oo, 1).removeO())
    coeff_t = sp.expand(diff_t.coeff(t, 1))
    coeff_sub = sp.simplify(coeff_t.subs({a1: 1 - a3 - a5 - a7}))
    target = sp.Rational(13, 4) - sp.Rational(5, 2)*a4 - sp.Rational(5, 2)*a3 - 2*a5 - sp.Rational(1, 2)*a7
    assert sp.simplify(coeff_sub - target) == 0
    assert (sp.Rational(13, 4) - sp.Rational(5, 2)) / sp.Rational(5, 2) == sp.Rational(3, 10)
    print("[F1-2] PASS")


def verify_f1_3_cyclic_ds():
    expected_max_m = {1: 3, 2: 67, 5: 175, 6: 23}
    for lam, exp_m in expected_max_m.items():
        K_max = (12 * lam) // ((lam - 3)*(lam - 4))
        best_m = 0
        for K_val in range(lam + 1, K_max + 1):
            if (K_val * (K_val - 1)) % lam == 0:
                best_m = max(best_m, (K_val * (K_val - 1)) // lam + 1)
        assert best_m == exp_m
    lam_s = sp.Symbol("lam", integer=True)
    assert sp.expand((lam_s - 3)*(lam_s - 4) - 12) == sp.expand((lam_s - 7)*lam_s)
    # Turyn Subgroup-Descent witness (1475, 67, 3) -> (25, 9, 3), killed by Mann
    assert 67 * 66 == 3 * (1475 - 1) and 1475 == 25 * 59
    assert (67 - 58) == 9 and 9 * 8 == 3 * (25 - 1) and pow(2, 2, 5) == 4
    print("[F1-3] PASS")


def verify_f1_4_bilateral_box_barrier():
    p = sp.Symbol("p", integer=True, positive=True)
    for sign in (-1, +1):
        b = 4 * (1 + sign * p)
        disc_c4 = sp.factor(b * (16 - 4*b))
        assert sp.simplify(disc_c4 + 64 * p * (p + sign)) == 0
    for pv in list(sp.primerange(5, 150)):
        bv = 4*(1 - pv) if pv % 4 == 1 else 4*(1 + pv)
        assert bv * (16 - 4*bv) < 0
        assert bv < 0 or math.isqrt(bv)**2 != bv

    q = sp.Symbol("q", positive=True)
    m_q = q**2 + q + 1
    c1 = sp.sqrt(2)
    c0 = sp.sqrt(2) * (sp.sqrt(2*q**2 + 3*q + 2) - q - 1) / m_q
    assert sp.simplify(c0**2 * m_q + 2*c0*c1*(q + 1)) == 2
    assert sp.simplify(c0**2 * (m_q - q - 1) + (c0 + c1)**2 * (q + 1)) == 2*q + 4
    L1_ser = sp.series(c0 * m_q + c1 * (q + 1), q, sp.oo, 1).removeO()
    assert sp.simplify(L1_ser - (2*q + sp.Rational(3, 2))) == 0
    res_ser = sp.series(
        c0**2*(c0 - 1)**2*(m_q - q - 1) + (c0 + c1)**2*(c0 + c1 - 1)**2*(q + 1),
        q, sp.oo, 0
    ).removeO()
    assert sp.simplify(res_ser.coeff(q, 1) - (6 - 4*sp.sqrt(2))) == 0
    mu_lo = (3 + sp.sqrt(5)) / 2
    mu_hi = (15 - sp.sqrt(29)) / 2
    assert sp.simplify(mu_lo - sp.sqrtdenest(sp.sqrt(mu_lo))) == 1
    assert sp.simplify(mu_hi + sp.sqrtdenest(sp.sqrt(mu_hi))) == 7
    assert sp.simplify(3 - mu_lo) > 0 and sp.simplify(mu_hi - 4) > 0
    print("[F1-4] PASS")


def verify_f1_5_base_b_cross_mod4():
    for b in [5, 7, 9, 11, 13, 15, 17, 19]:
        m = b * b
        A = sorted(set(range(b)) | {j * b for j in range(1, b)})
        K = len(A)
        assert K == 2*b - 1
        uA = [0] * m
        for i in range(K):
            for j in range(i + 1, K):
                uA[(A[i] + A[j]) % m] += 1
        for q_dig in range(2, b):
            for r_dig in range(1, b):
                assert uA[q_dig * b + r_dig] == 1
        W_cnt = sum(1 for v in uA if v % 2 == 0)
        assert W_cnt <= 3*b - 2 and 2 * W_cnt < 3 * K
        rA = [0] * m
        for a in A:
            for a2 in A:
                rA[(a + a2) % m] += 1
        assert sum(v * v for v in rA) > b**3
    print("[F1-5] PASS")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_zero_float(fh.read())
    print("[AST]  PASS")
    verify_f1_1_even_m()
    verify_f1_2_ast_and_hadamard()
    verify_f1_3_cyclic_ds()
    verify_f1_4_bilateral_box_barrier()
    verify_f1_5_base_b_cross_mod4()
    print("ALL CHECKS [AST], [F1-1]..[F1-5] PASSED.")
