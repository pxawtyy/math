#!/usr/bin/env python3
"""
Standalone zero-float64 symbolic verifier for thm:m5_all_trdeg_and_tower and
thm:m5_weight4_hypertrans in Erdos28/papers/paper5/paper5.tex (pure sympy/int, ZERO float64).
"""
import sys, time
import sympy as sp

w, X = sp.symbols("w X")
PHI5 = w**4 + w**3 + w**2 + w + 1

def red(expr): return sp.rem(sp.expand(expr), PHI5, w)
def norm_Q5(expr): return int(sp.resultant(sp.Poly(red(expr), w), sp.Poly(PHI5, w)))

def check_M5_1():
    c0, c1, c2 = sp.symbols("c0 c1 c2")
    for M in [5, 7, 11, 13]:
        for u in range(1, M):
            for v in range(u + 1, M):
                Sc = [0, u, v]; idx = {val: i for i, val in enumerate(Sc)}; cs = [c0, c1, c2]
                eqs = [sp.expand(sum(cs[idx[b]] * cs[idx[(2*a - b) % M]] for b in Sc if (2*a - b) % M in idx)) for a in Sc]
                assert sp.solve(eqs, cs, dict=True) == [{c0: 0, c1: 0, c2: 0}]
                for eq in eqs:
                    assert set(abs(int(cf)) for cf in sp.Poly(eq, c0, c1, c2).coeffs()).issubset({1, 2})
    print("[M5-1] PASS: Lambda_0 cap X_{w,inf} = empty (triangular, all p not div 2M) for |S^c| <= 3.")

def check_M5_2():
    for M in [5, 7, 11, 13, 19]:
        n = M - 1
        assert abs(int(sp.Matrix(n, n, lambda i, j: -1 - (1 if i + j == n - 1 else 0)).det())) == M
    print("[M5-2] PASS: Quadric Q_j^inf = -J - 1*1^T has |det| = M (full rank M-1 for all p not div 2M).")

def check_M5_3():
    y1, y2, y3, y4 = sp.symbols("y1 y2 y3 y4"); y_all = [0, y1, y2, y3, y4]
    S, Sc = [0, 1, 2], [3, 4]
    M5 = sp.Matrix(5, 5, lambda r, c: red(w**((-2*Sc[r]*c) % 5)) * y_all[c] if r < 2 else red(w**((-S[r-2]*c) % 5)))
    terms = [(mon, red(c)) for mon, c in sp.Poly(sp.expand(M5.det()), y1, y2, y3, y4).terms() if red(c) != 0]
    assert len(terms) == 6 and all(max(mon) == 1 and sum(mon) == 2 and norm_Q5(c) == 625 for mon, c in terms)
    print("[M5-3] PASS: M=5, w=3 Jacobian at Z_0 has 6 off-diagonal terms, all Norm = 5^4.")

def check_M5_4():
    y1, y2, y3, y4 = sp.symbols("y1 y2 y3 y4"); y_all = [0, y1, y2, y3, y4]
    t1, t2, t3, t4, a1, a2, a3, a4 = sp.symbols("t1 t2 t3 t4 a1 a2 a3 a4")
    prod8 = sp.Integer(1)
    for e2 in (1, -1):
        for e3 in (1, -1):
            for e4 in (1, -1): prod8 *= (a1 + e2*a2 + e3*a3 + e4*a4)
    P8_t = sum(c * t1**(m[0]//2) * t2**(m[1]//2) * t3**(m[2]//2) * t4**(m[3]//2)
               for m, c in sp.Poly(sp.expand(prod8), a1, a2, a3, a4).terms())
    exp_prim = [19, 128, -228, 256, -750, 256, -228, 128, 19]
    for S2 in ([0, 1], [0, 2]):
        u1, u2 = S2; Sc2 = [a for a in range(5) if a not in S2]
        M5_2 = sp.Matrix(5, 5, lambda r, c: red(w**((-2*Sc2[r]*c) % 5)) * y_all[c] if r < 3 else red(w**((-S2[r-3]*c) % 5)))
        terms2 = [(mon, red(c)) for mon, c in sp.Poly(sp.expand(M5_2.det()), y1, y2, y3, y4).terms() if red(c) != 0]
        assert len(terms2) == 4
        zs = [red(w**((2*u1*j) % 5) - w**((2*u2*j) % 5)) for j in range(1, 5)]
        cm = {mon.index(0): c for mon, c in terms2}
        t_jac = []
        for j in range(4):
            pr = sp.Integer(1)
            for k in range(4):
                if k != j: pr = red(pr * zs[k])
            t_jac.append(red(cm[j]**2 * pr))
        assert sp.factorint(abs(norm_Q5(red(P8_t.subs({t1: t_jac[0], t2: t_jac[1], t3: t_jac[2], t4: t_jac[3]}))))) == {2: 16, 5: 44}
        t_X = [red((w**((-u1*j) % 5) - X * w**((-u2*j) % 5))**2 * zs[j-1]) for j in range(1, 5)]
        cX = [red(c) for c in sp.Poly(sp.expand(P8_t.subs({t1: t_X[0], t2: t_X[1], t3: t_X[2], t4: t_X[3]})), X).all_coeffs()]
        assert all(sp.Poly(c, w).degree() <= 0 for c in cX) and [int(c) for c in cX] == [-5 * v for v in exp_prim]
    disc_Z = int(sp.discriminant(sp.Poly(exp_prim, X), X))
    assert sp.factorint(abs(disc_Z)) == {2: 64, 5: 14, 11: 2, 29: 4} and sp.factorint(exp_prim[0]) == {19: 1}
    for p_ex, exp_dist in [(11, 7), (19, 8), (29, 6)]:
        cs = [v % p_ex for v in exp_prim]; n_inf = 0
        while cs and cs[0] == 0: cs.pop(0); n_inf += 1
        Pp = sp.Poly(cs, X, modulus=p_ex); gp = sp.gcd(Pp, Pp.diff(X))
        assert (Pp.degree() - gp.degree()) + (1 if n_inf > 0 else 0) == exp_dist
    print("[M5-4] PASS: M=5, w=2 (both orbits): |pi_0(Z_0)| in {6,7,8} > 5 for ALL p not div 10.")

def check_M5_5_to_7():
    F0, F1, F2, F3, F4, x = sp.symbols("F0 F1 F2 F3 F4 x")
    e0, e1, e2, e3 = sp.symbols("e0 e1 e2 e3")
    Fs, es = [F0, F1, F2, F3, F4], [e0, e1, e2, e3]
    FMJ = sp.Matrix(4, 4, lambda u, b: F4 * Fs[(2*u - b) % 5] - Fs[(2*u - 4) % 5] * Fs[(3 - b) % 5])

    ys = [sum(w**((u * j) % 5) * Fs[u] for u in range(5)) for j in range(5)]
    prod_y = sp.Integer(1)
    for y in ys: prod_y = sp.expand(prod_y * y)
    prod_y_red = sum(red(c) * sp.Mul(*[Fs[i]**e for i, e in enumerate(mon)])
                     for mon, c in sp.Poly(prod_y, *Fs).terms())
    assert sp.expand(FMJ.det() + F4**3 * prod_y_red) == 0
    adj = FMJ.adjugate()
    assert all(sp.div(sp.expand(adj[i, j]), F4**2, F4)[1] == 0 for i in range(4) for j in range(4))
    assert not all(sp.div(sp.expand(adj[i, j]), F4**3, F4)[1] == 0 for i in range(4) for j in range(4))
    print("[M5-5] PASS: det(F4*M_J) = -F4^3 * prod(y_j) and exact ord_{F4}(adj(F4*M_J)) = 2 certified.")

    W1_num = sp.Matrix([sum(Fs[a] * Fs[(2*u - a) % 5] for a in range(5)) for u in range(4)])
    W0_vec = sp.Matrix([F0, F1, F2, F3])
    C = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"c{i}{j}"))
    E_mat, E_inv = sp.diag(e0, e1, e2, e3), sp.diag(1/e0, 1/e1, 1/e2, 1/e3)
    res = F4 * E_mat * C * E_inv * W1_num - FMJ * C * W0_vec
    eqs = []
    for u in range(4):
        rem = sp.rem(sp.expand(sp.together(res[u]).as_numer_denom()[0]), F4**2 + 2*F0*F3 + 2*F1*F2, F4)
        eqs.extend(sp.Poly(rem, *Fs).coeffs())
    sol = sp.solve(eqs, list(C))
    for i in range(4):
        for j in range(4):
            if (i, j) != (3, 3):
                assert sol[C[i, j]] == (C[3, 3] if i == j else 0)
    print("[M5-6] PASS: Unique Euler linear solution C = kappa * I_4 certified for arbitrary nonzero (e0,e1,e2,e3).")

    A1 = (-1 / (x * F4)) * E_inv * FMJ
    sub_y0, v0, u0T = {F4: -(F0 + F1 + F2 + F3)}, sp.Matrix([1, 1, 1, 1]), sp.Matrix([[e0, e1, e2, e3]])
    assert sp.simplify((A1 * v0).subs(sub_y0)) == sp.zeros(4, 1)
    assert sp.simplify((u0T * A1).subs(sub_y0)) == sp.zeros(1, 4)
    F4_p = -(F3 + F2 + F1 + F0) / F4
    Fp = [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(1), F4_p]
    Q2_vec = sp.Matrix([
        (-1 / (4 * x**2 * es[u])) * (
            sum(Fp[a] * Fp[(2*u - a) % 5] for a in range(5))
            - (Fs[(2*u - 4) % 5] / F4) * (Fp[4]**2 + 2*Fp[0]*Fp[3] + 2*Fp[1]*Fp[2])
        )
        for u in range(4)
    ])
    assert sp.simplify((u0T * Q2_vec).subs(sub_y0)[0]) == -sp.Rational(25, 4) / x**2
    print("[M5-7] PASS: At Z_0 = {y_0=0}: A1*1 = 0, (1^T E)*A1 = 0, (1^T E)*Q2^{lead}(1,1) = -25/(4*x^2) != 0 (all p not div 10).")

def main():
    t0 = time.perf_counter()
    check_M5_1(); check_M5_2(); check_M5_3(); check_M5_4(); check_M5_5_to_7()
    print(f"ALL [M5-1]--[M5-7] CERTIFIED PASS in {time.perf_counter() - t0:.2f} s (pure symbolic/int, zero float64)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
