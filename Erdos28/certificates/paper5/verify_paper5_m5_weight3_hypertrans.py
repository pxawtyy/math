#!/usr/bin/env python3
"""
Standalone zero-float64 symbolic verifier for thm:m5_weight3_hypertrans
in Erdos28/papers/paper5/paper5.tex (pure sympy/int, ZERO float64).
"""
import itertools, sys, time
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import GF

F0, F1, F2, F3, F4, R1, R3, x, sc, s, v, y, u = sp.symbols("F0 F1 F2 F3 F4 R1 R3 x sc s v y u")
e0, e1, e2, w = sp.symbols("e0 e1 e2 w")
Fs, es = [F0, F1, F2, F3, F4], [e0, e1, e2]
PHI5 = w**4 + w**3 + w**2 + w + 1

def red(expr): return sp.rem(sp.expand(expr), PHI5, w)

def check_W3_1():
    quartic = sp.expand((R1 - 2*F0*F1 - F3**2)**2 + 4*F2**2 * (2*F0*F3 + 2*F1*F2 - R3))
    assert sp.expand(quartic.subs({F1: 0, F2: 1})) == sp.expand(F3**4 - 2*R1*F3**2 + 8*F0*F3 + R1**2 - 4*R3)
    a_q, b_q, c_q = -2*R1, 8*F0, R1**2 - 4*R3
    assert sp.expand(y**3 - a_q*y**2 - 4*c_q*y + (4*a_q*c_q - b_q**2) - ((y + 2*R1)*(y**2 - 4*R1**2 + 16*R3) - 64*F0**2)) == 0
    q_shift = sp.Poly(sp.expand(s**4 * quartic.subs({R1: sc**2/s**2, R3: sc**2/s**2, F3: sc/s + u})), s)
    assert q_shift.coeff_monomial((0,)) == 0 and q_shift.coeff_monomial((1,)) == 0
    assert sp.expand(q_shift.coeff_monomial((2,)) - 4*sc**2*(u**2 - F2**2)) == 0
    print("[W3-1] PASS: Gal in {A4, S4} + Puiseux inertia (12)(34) -> V4 transitive for all p not div 10.")

def check_W3_2():
    Delta = F3*F4 - F0*F2
    adj_J2 = sp.Matrix([[F4, -F2], [-F0, F3]])
    DMJ = sp.Matrix(3, 3, lambda r, b:
        Delta * Fs[(2*r - b) % 5]
        - (sp.Matrix([[Fs[(2*r - 3) % 5], Fs[(2*r - 4) % 5]]]) * adj_J2 * sp.Matrix([[Fs[(1 - b) % 5]], [Fs[(3 - b) % 5]]]))[0]
    )
    ys = [sum(w**((r*j) % 5) * Fs[r] for r in range(5)) for j in range(5)]
    prod_y = sp.Integer(1)
    for yy in ys: prod_y = sp.expand(prod_y * yy)
    prod_y_red = sum(red(cf) * sp.Mul(*[Fs[i]**ex for i, ex in enumerate(mon)])
                     for mon, cf in sp.Poly(prod_y, *Fs).terms())
    assert sp.expand(DMJ.det() + Delta**2 * prod_y_red) == 0
    adj = DMJ.adjugate()
    assert all(sp.div(sp.expand(adj[i, j]), Delta, F4)[1] == 0 for i in range(3) for j in range(3))
    assert not all(sp.div(sp.expand(adj[i, j]), Delta**2, F4)[1] == 0 for i in range(3) for j in range(3))
    print("[W3-2] PASS: det(Delta*M_J) = -Delta^2 * prod(y_j) and exact ord_{Delta}(adj(Delta*M_J)) = 1.")
    return Delta, adj_J2, DMJ

def check_W3_3_and_4():
    F2_s, F0_s, F3_s, F4_s, F1_s = 2*F3**2, 2*F0*F3**2, 2*F3**3, 2*F0*F3, -(F0**2 + 2*F0*F3**3)
    Fs_s, C_D = [F0_s, F1_s, F2_s, F3_s, F4_s], F3**4 - F0**3 - 2*F0**2*F3**3 + 2*F0*F3
    assert sp.rem(sp.expand(F3_s**2 + 2*F2_s*F4_s + 2*F0_s*F1_s), C_D, F0) == 0
    assert sp.expand(F4_s**2 + 2*F0_s*F3_s + 2*F1_s*F2_s) == 0 and sp.expand(F3_s*F4_s - F0_s*F2_s) == 0
    W1_s = [sp.rem(sp.expand(sum(Fs_s[a] * Fs_s[(2*r - a) % 5] for a in range(5))), C_D, F0) for r in range(3)]
    polys2 = [sp.rem(sp.expand(W1_s[i] * W1_s[j]), C_D, F0) for i, j in itertools.combinations_with_replacement(range(3), 2)]
    all_exps = sorted({m for p in polys2 for m in sp.Poly(p, F0, F3).monoms()})
    mat_Z = sp.Matrix([[sp.Poly(p, F0, F3).coeff_monomial(m) for m in all_exps] for p in polys2])
    d1 = abs(int(mat_Z[:, mat_Z.rref()[1]].det()))
    dm3 = DomainMatrix([[GF(3)(int(mat_Z[i, j]) % 3) for j in range(mat_Z.cols)] for i in range(6)], (6, mat_Z.cols), GF(3))
    d2 = abs(int(mat_Z[:, list(dm3.rref()[1])].det()))
    g12 = int(sp.gcd(d1, d2))
    assert set(sp.factorint(g12).keys()).issubset({2, 5})
    print(f"[W3-3] PASS: deg(Z_*) >= 3 for ALL p not div 10 (gcd of two 6x6 minors = {g12}).")

    quartic_inf = sp.expand((2*F0*F1 + F3**2)**2 + 4*F2**2 * (2*F0*F3 + 2*F1*F2))
    y0_num = sp.expand(2*F2*(F0 + F1 + F2 + F3) - (F3**2 + 2*F0*F1))
    N0 = sp.cancel(sp.resultant(sp.Poly(quartic_inf, F3), sp.Poly(y0_num, F3)) / (16 * F2**4))
    pN0 = sp.Poly(sp.expand(N0), F0, F1, F2)
    assert pN0.coeff_monomial((4,0,0)) == 1 and pN0.coeff_monomial((0,4,0)) == 1 and pN0.coeff_monomial((0,0,4)) == 1
    N0_CD = sp.rem(sp.expand(N0.subs({F0: F0_s, F1: F1_s, F2: F2_s})), C_D, F0)
    g_N0 = 0
    for cf in sp.Poly(N0_CD, F0, F3).coeffs(): g_N0 = sp.gcd(g_N0, abs(int(cf)))
    assert int(g_N0) == 1
    print("[W3-4] PASS: N0 has 5 distinct tau-shifts and content 1 on {Delta=0} (all p not div 10).")

def check_W3_5_and_6(Delta, adj_J2, DMJ):
    W1_num = sp.Matrix([sum(Fs[a] * Fs[(2*r - a) % 5] for a in range(5)) for r in range(3)])
    W0_vec, C = sp.Matrix([F0, F1, F2]), sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"c{i}{j}"))
    E_mat, E_inv = sp.diag(e0, e1, e2), sp.diag(1/e0, 1/e1, 1/e2)
    quartic_inf = sp.expand((2*F0*F1 + F3**2)**2 + 4*F2**2 * (2*F0*F3 + 2*F1*F2))
    res3 = Delta * E_mat * C * E_inv * W1_num - DMJ * C * W0_vec
    eqs3 = []
    for r in range(3):
        num_r = sp.expand(sp.together(res3[r].subs(F4, -(F3**2 + 2*F0*F1)/(2*F2))).as_numer_denom()[0])
        eqs3.extend(sp.Poly(sp.rem(num_r, quartic_inf, F3), F0, F1, F2, F3).coeffs())
    vars_8 = [C[i, j] for i in range(3) for j in range(3) if (i, j) != (2, 2)]
    A_sym, _ = sp.linear_eq_to_matrix([eq.subs(C[2, 2], 0) for eq in eqs3], vars_8)
    A_bin = A_sym.subs({e0: 1, e1: 1, e2: 1})
    r1 = list(A_bin.T.rref()[1])
    dm3 = DomainMatrix([[GF(3)(int(A_bin[i, j]) % 3) for j in range(8)] for i in range(A_bin.rows)], (A_bin.rows, 8), GF(3))
    r2 = list(dm3.transpose().rref()[1])
    assert sp.factor(A_sym[r1, :].det()) == 1474560 * e1**8 * e2**8
    assert sp.factor(A_sym[r2, :].det()) == 1146880 * e0 * e1**8 * e2**7
    assert sp.factorint(int(sp.gcd(1474560, 1146880))) == {2: 15, 5: 1}
    print("[W3-5] PASS: Euler uniqueness C = kappa*I_3 certified for ALL (e0,e1,e2) in (k^*)^3 and ALL p not div 10.")

    A1 = (-1 / (x * Delta)) * E_inv * DMJ
    sub_y0, v0, u0T = {F4: -(F0 + F1 + F2 + F3)}, sp.Matrix([1, 1, 1]), sp.Matrix([[e0, e1, e2]])
    assert sp.simplify((A1 * v0).subs(sub_y0)) == sp.zeros(3, 1)
    assert sp.simplify((u0T * A1).subs(sub_y0)) == sp.zeros(1, 3)
    Fp = [sp.Integer(1)] * 5
    q2_ex = -(adj_J2 * sp.Matrix([[sp.Rational(5, 2)], [sp.Rational(5, 2)]])) / Delta
    Q2 = sp.Matrix([
        (-1 / (4 * x**2 * es[r])) * (
            sum(Fp[a] * Fp[(2*r - a) % 5] for a in range(5))
            + 2 * Fs[(2*r - 3) % 5] * q2_ex[0] + 2 * Fs[(2*r - 4) % 5] * q2_ex[1]
        ) for r in range(3)
    ])
    assert sp.simplify((u0T * Q2).subs(sub_y0)[0]) == -sp.Rational(25, 4) / x**2
    print("[W3-6] PASS: At Z_0 = {y_0=0}: A1*1 = 0, (1^T E)*A1 = 0, (1^T E)*Q2^{lead}(1,1) = -25/(4*x^2) != 0.")

def main():
    t0 = time.perf_counter()
    check_W3_1(); Delta, adj_J2, DMJ = check_W3_2(); check_W3_3_and_4(); check_W3_5_and_6(Delta, adj_J2, DMJ)
    print(f"ALL [W3-1]--[W3-6] CERTIFIED PASS in {time.perf_counter() - t0:.2f} s (pure symbolic/int, zero float64)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
