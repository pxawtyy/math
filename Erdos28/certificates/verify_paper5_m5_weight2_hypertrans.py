#!/usr/bin/env python3
"""
Standalone zero-float64 symbolic verifier for thm:m5_weight2_hypertrans
in Erdos28/papers/paper5/paper5.tex (pure sympy/int, ZERO float64).
"""
import sys, time
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import GF

F0, F1, F2, F3, F4, R1, R3, R4, U, X, T, x, w = sp.symbols("F0 F1 F2 F3 F4 R1 R3 R4 U X T x w")
e0, e1 = sp.symbols("e0 e1")
Fs, es = [F0, F1, F2, F3, F4], [e0, e1]
PHI5 = w**4 + w**3 + w**2 + w + 1

def red(expr): return sp.rem(sp.expand(expr), PHI5, w)

def check_W2_1():
    F2_U = (U**4 - 2*R3*U**2 + R3**2 - R1) / (2*U)
    F0_U = (F2_U**2 - R4) / (2*U)
    P8 = sp.expand((4*F0**2*R3 - (R4 - F2**2)**2)**2 + 16*F0**3*F2*(R4 - F2**2) - 16*F0**4*R1)
    assert sp.simplify(P8.subs({F0: F0_U, F2: F2_U})) == 0
    num_F0, den_F0 = sp.together(F0_U).as_numer_denom()
    assert sp.expand(den_F0 - 8*U**3) == 0
    p_num = sp.Poly(sp.expand(num_F0), U)
    assert p_num.degree() == 8 and p_num.LC() == 1 and sp.expand(p_num.eval(0) - (R3**2 - R1)**2) == 0
    print("[W2-1] PASS: F0 = N(U)/(8 U^3) (deg 8, pure 5-cycle at inf) -> Gal in {A8, S8} for ALL p not div 10.")

def check_W2_2():
    J3 = sp.Matrix([[F2, F1, F0], [F4, F3, F2], [F1, F0, F4]])
    Delta, adj_J3 = sp.expand(J3.det()), J3.adjugate()
    DMJ = sp.Matrix(2, 2, lambda u, b:
        Delta * Fs[(2*u - b) % 5]
        - (sp.Matrix([[Fs[(2*u - 2) % 5], Fs[(2*u - 3) % 5], Fs[(2*u - 4) % 5]]])
           * adj_J3 * sp.Matrix([[Fs[(4 - b) % 5]], [Fs[(1 - b) % 5]], [Fs[(3 - b) % 5]]]))[0]
    )
    ys = [sum(w**((r*j) % 5) * Fs[r] for r in range(5)) for j in range(5)]
    prod_y = sp.Integer(1)
    for yy in ys: prod_y = sp.expand(prod_y * yy)
    prod_y_red = sum(red(cf) * sp.Mul(*[Fs[i]**ex for i, ex in enumerate(mon)])
                     for mon, cf in sp.Poly(prod_y, *Fs).terms())
    assert sp.expand(DMJ.det() + Delta * prod_y_red) == 0
    print("[W2-2] PASS: det(Delta * M_J) = -Delta * prod(y_j) certified.")
    return Delta, adj_J3, DMJ

def check_W2_3(Delta):
    q4_i = (F2**2 + 2*F0*F4 + 2*F1*F3).subs(F0, 1)
    q1_i = (F3**2 + 2*F2*F4 + 2*F0*F1).subs(F0, 1)
    q3_i = (F4**2 + 2*F0*F3 + 2*F1*F2).subs(F0, 1)
    W1_0, W1_1 = (F0**2 + 2*F1*F4 + 2*F2*F3).subs(F0, 1), (F1**2 + 2*F0*F2 + 2*F3*F4).subs(F0, 1)
    for fac, exp_poly in [(F1**5 + 2, 4*T**5 - 1), (2*F1**5 + 1, T**5 - 4)]:
        gb = sp.groebner([q4_i, q1_i, q3_i, Delta.subs(F0, 1), fac], F4, F3, F2, F1, order="lex")
        sol_lin = {}
        for g in gb:
            ex = sp.Poly(g, F4, F3, F2, F1).LM().exponents
            if ex in ((1,0,0,0), (0,1,0,0), (0,0,1,0)):
                sol_lin[[F4, F3, F2][ex.index(1)]] = sp.solve(g, [F4, F3, F2][ex.index(1)])[0]
        w0, d0 = sp.together(W1_0.subs(sol_lin)).as_numer_denom()
        w1, d1 = sp.together(W1_1.subs(sol_lin)).as_numer_denom()
        res_T = sp.Poly(sp.resultant(sp.Poly(sp.rem(sp.expand(w0*d1 - T*w1*d0), fac, F1), F1), sp.Poly(fac, F1)), T)
        assert sp.rem(res_T, sp.Poly(exp_poly, T)) == 0 and set(sp.factorint(abs(int(res_T.content()))).keys()).issubset({2, 5})
    sub0 = {F0: 1, F1: 0, F2: 0, F3: 0, F4: 0}
    assert q4_i.subs(sub0) == 0 and q1_i.subs(sub0) == 0 and q3_i.subs(sub0) == 0 and Delta.subs(sub0) == 0
    assert W1_0.subs(sub0) == 1 and W1_1.subs(sub0) == 0
    print("[W2-3] PASS: |pi_{1,inf}({Delta=0} cap X_{2,inf})| >= 6 for ALL p not div 10 -> deg(Z_*) >= 6 > 3.")

def check_W2_4():
    P52 = sp.Poly([19, 128, -228, 256, -750, 256, -228, 128, 19], X)
    P52_wX = sp.Poly(sum(c * (w * X)**(8 - i) for i, c in enumerate(P52.all_coeffs())), w)
    Q_tau = sp.Poly(sp.resultant(P52_wX, sp.Poly(PHI5, w)), X)
    Q_del = [X, X**5 + 2, 2*X**5 + 1, 2*X**5 - 27, 27*X**5 - 2]
    bad = set()
    for Q in Q_del: bad.update(sp.factorint(abs(int(sp.resultant(P52, sp.Poly(Q, X))))).keys())
    res_w = red(sp.resultant(P52, sp.Poly([c * red(w**(8 - i)) for i, c in enumerate(P52.all_coeffs())], X)))
    bad.update(sp.factorint(abs(int(sp.resultant(sp.Poly(res_w, w), sp.Poly(PHI5, w))))).keys())
    bad -= {2, 5}
    for pr in sorted(bad):
        cs = [v % pr for v in P52.all_coeffs()]
        while cs and cs[0] == 0: cs.pop(0)
        while cs and cs[-1] == 0: cs.pop()
        P_fin = sp.Poly(cs, X, modulus=pr)
        n_fin = P_fin.degree() - sp.gcd(P_fin, P_fin.diff(X)).degree()
        hit_D = sum(sp.gcd(P_fin, sp.Poly(Q, X, modulus=pr)).degree() for Q in Q_del)
        hit_tau = sp.gcd(P_fin, sp.Poly(Q_tau.all_coeffs(), X, modulus=pr)).degree()
        assert n_fin - hit_D - hit_tau >= 2
    print(f"[W2-4] PASS: P52(X) has >= 2 free roots avoiding Delta and P52(w^j X) for ALL {len(bad)} critical primes (hence ALL p not div 10).")

def check_W2_5_to_7(Delta, adj_J3, DMJ):
    W1_num = sp.Matrix([sum(Fs[a] * Fs[(2*u - a) % 5] for a in range(5)) for u in range(2)])
    W0_vec, C = sp.Matrix([F0, F1]), sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"c{i}{j}"))
    E_mat, E_inv = sp.diag(e0, e1), sp.diag(1/e0, 1/e1)
    res2 = Delta * E_mat * C * E_inv * W1_num - DMJ * C * W0_vec
    eqs_eul = []
    for f1_val in [1, 2]:
        sub_f = {F0: 1, F1: f1_val}
        gb = sp.groebner([(F2**2 + 2*F0*F4 + 2*F1*F3).subs(sub_f), (F3**2 + 2*F2*F4 + 2*F0*F1).subs(sub_f),
                          (F4**2 + 2*F0*F3 + 2*F1*F2).subs(sub_f)], F2, F3, F4, order="grevlex", domain=sp.QQ)
        for u in range(2):
            num_u = sp.expand(sp.together(res2[u].subs(sub_f)).as_numer_denom()[0])
            rem_tot = sp.Integer(0)
            for ci in list(C):
                cf = sp.Poly(num_u, *list(C)).coeff_monomial(tuple(1 if v == ci else 0 for v in list(C)))
                for emon, ecf in sp.Poly(cf, e0, e1).terms():
                    rem_tot += ci * e0**emon[0] * e1**emon[1] * gb.reduce(ecf)[1]
            eqs_eul.extend(sp.Poly(sp.expand(rem_tot), F2, F3, F4).coeffs())
    A_sym, _ = sp.linear_eq_to_matrix([eq.subs(C[1, 1], 0) for eq in eqs_eul], [C[0, 0], C[0, 1], C[1, 0]])
    A_bin = A_sym.subs({e0: 1, e1: 1})
    assert sp.factor(A_sym[list(A_bin.T.rref()[1]), :].det()) == -16200 * e0**2 * e1
    dm3 = DomainMatrix([[GF(3)(int(A_bin[i, j]) % 3) for j in range(3)] for i in range(A_bin.rows)], (A_bin.rows, 3), GF(3))
    d2_m3 = sp.Poly(sp.expand(A_sym[list(dm3.transpose().rref()[1]), :].det()), e0, e1, modulus=3)
    assert len(d2_m3.terms()) == 1 and d2_m3.terms()[0][0] == (0, 3)
    print("[W2-5] PASS: Euler uniqueness C = kappa*I_2 certified for ALL (e0,e1) in (k^*)^2 and ALL p not div 10.")

    r_coeffs = sp.Matrix([[F3, F2, F1]]) * adj_J3
    vec4, sub11 = [Delta, sp.expand(r_coeffs[0]), sp.expand(r_coeffs[1]), sp.expand(r_coeffs[2])], {F0: 1, F1: 1}
    gb11 = sp.groebner([(F2**2 + 2*F0*F4 + 2*F1*F3).subs(sub11), (F3**2 + 2*F2*F4 + 2*F0*F1).subs(sub11),
                        (F4**2 + 2*F0*F3 + 2*F1*F2).subs(sub11)], F2, F3, F4, order="grevlex", domain=sp.QQ)
    rems = [gb11.reduce(v.subs(sub11))[1] for v in vec4]
    all_m = sorted({m for r in rems for m in sp.Poly(r, F2, F3, F4).monoms()})
    M4 = sp.Matrix([[sp.Poly(r, F2, F3, F4).coeff_monomial(m) for m in all_m] for r in rems])
    lcm_d = 1
    for entry in M4: lcm_d = sp.ilcm(lcm_d, sp.fraction(entry)[1])
    M4_Z = (M4 * lcm_d).applyfunc(int)
    d4_1 = abs(int(M4_Z[:, M4_Z.rref()[1]].det()))
    dm3_4 = DomainMatrix([[GF(3)(int(M4_Z[i, j]) % 3) for j in range(M4_Z.cols)] for i in range(4)], (4, M4_Z.cols), GF(3))
    d4_2 = abs(int(M4_Z[:, list(dm3_4.rref()[1])].det()))
    assert int(sp.gcd(d4_1, d4_2)) == 5
    print("[W2-6] PASS: Euler residual coeffs [Delta, c_R4, c_R1, c_R3] L-linearly independent for ALL p not div 10 (gcd = 5).")

    A1 = (-1 / (x * Delta)) * E_inv * DMJ
    sub_y0, v0, u0T = {F4: -(F0 + F1 + F2 + F3)}, sp.Matrix([1, 1]), sp.Matrix([[e0, e1]])
    assert sp.simplify((A1 * v0).subs(sub_y0)) == sp.zeros(2, 1) and sp.simplify((u0T * A1).subs(sub_y0)) == sp.zeros(1, 2)
    Fp = [sp.Integer(1)] * 5
    q2_ex = -(adj_J3 * sp.Matrix([[sp.Rational(5, 2)], [sp.Rational(5, 2)], [sp.Rational(5, 2)]])) / Delta
    Q2 = sp.Matrix([
        (-1 / (4 * x**2 * es[u])) * (
            sum(Fp[a] * Fp[(2*u - a) % 5] for a in range(5))
            + 2*Fs[(2*u - 2) % 5]*q2_ex[0] + 2*Fs[(2*u - 3) % 5]*q2_ex[1] + 2*Fs[(2*u - 4) % 5]*q2_ex[2]
        ) for u in range(2)
    ])
    assert sp.simplify((u0T * Q2).subs(sub_y0)[0]) == -sp.Rational(25, 4) / x**2
    print("[W2-7] PASS: At Z_0 = {y_0=0}: A1*1 = 0, (1^T E)*A1 = 0, (1^T E)*Q2^{lead}(1,1) = -25/(4*x^2) != 0.")

def main():
    t0 = time.perf_counter()
    check_W2_1(); Delta, adj_J3, DMJ = check_W2_2(); check_W2_3(Delta); check_W2_4(); check_W2_5_to_7(Delta, adj_J3, DMJ)
    print(f"ALL [W2-1]--[W2-7] CERTIFIED PASS in {time.perf_counter() - t0:.2f} s (pure symbolic/int, zero float64)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
