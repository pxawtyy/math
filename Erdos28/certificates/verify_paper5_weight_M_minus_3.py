#!/usr/bin/env python3
"""
Exact zero-float64 symbolic certificate verifier for:
  - Lemma lem:universal_fourier_euler (Cauchy-Binet, Euler uniqueness, residual)
  - Corollary cor:odd_prime_3ap_free_trdeg
  - Theorem thm:odd_prime_weight_M_minus_3_hypertrans
in Erdos28/papers/paper5/paper5.tex.
"""
import sys
import time
from itertools import permutations
import sympy as sp


def main() -> int:
    t0 = time.time()

    # [M3-1] Universal Lemma A (Cauchy-Binet Vandermonde factorization for k=3)
    x, y = sp.symbols("x y")
    z_ab = [(0, 0), (1, 0), (0, 1)]
    perms3 = list(permutations([0, 1, 2]))
    sgn3 = [1, -1, -1, 1, 1, -1]
    r_trip = [1, 2, 3]
    cb_direct = 0
    for sig, sg in zip(perms3, sgn3):
        exps_ab = [
            (2 * z_ab[i][0] - z_ab[sig[i]][0], 2 * z_ab[i][1] - z_ab[sig[i]][1])
            for i in range(3)
        ]
        for pi in perms3:
            ea = sum(-exps_ab[i][0] * r_trip[pi[i]] for i in range(3))
            eb = sum(-exps_ab[i][1] * r_trip[pi[i]] for i in range(3))
            cb_direct += sg * (x**ea) * (y**eb)

    V2 = sp.Matrix(
        3,
        3,
        lambda i, j: (x ** (-2 * z_ab[int(i)][0] * (int(j) + 1)))
        * (y ** (-2 * z_ab[int(i)][1] * (int(j) + 1))),
    )
    V1 = sp.Matrix(
        3,
        3,
        lambda i, j: (x ** (z_ab[int(i)][0] * (int(j) + 1)))
        * (y ** (z_ab[int(i)][1] * (int(j) + 1))),
    )
    cb_vand = V2.det() * V1.det()
    assert sp.simplify(cb_direct - cb_vand) == 0
    expected = (
        -((x - 1) ** 2)
        * (x + 1)
        * ((x - y) ** 2)
        * (x + y)
        * ((y - 1) ** 2)
        * (y + 1)
        / (x**5 * y**5)
    )
    assert sp.simplify(cb_vand - expected) == 0
    print("[M3-1] PASS: Cauchy-Binet Vandermonde factorization verified (k=3 symbolic).")

    # [M3-2] Universal Lemma B (Fourier convolution identity & S - S^c = F_M \ {0})
    for M in [5, 7, 11, 13, 17, 19]:
        for k in range(1, M):
            Sc = set(range(k))
            S = set(range(k, M))
            diffs = {(u - a) % M for u in S for a in Sc}
            assert diffs == set(range(1, M))

    M = 7
    F_syms = sp.symbols(f"F0:{M}")
    v_syms = sp.symbols(f"v0:{M}")
    om = sp.Symbol("om")
    y_syms = [sum(om ** ((u * r) % M) * F_syms[u] for u in range(M)) for r in range(M)]
    vh_syms = [sum(om ** ((u * r) % M) * v_syms[u] for u in range(M)) for r in range(M)]
    for r in range(M):
        lhs = sum(
            om ** ((2 * u * r) % M)
            * sum(F_syms[(2 * u - b) % M] * v_syms[b] for b in range(M))
            for u in range(M)
        )
        rhs = y_syms[r] * vh_syms[r]
        rem = sp.rem(sp.Poly(sp.expand(lhs - rhs), om), sp.Poly(om**7 - 1, om))
        assert rem == 0
    print("[M3-2] PASS: Universal Fourier Euler identity & S - S^c = F_M\\{0} verified.")

    # [M3-3] Step 1 (Luroth parametrizations & M >= 11 clean-ordering coverage)
    F0, F1, R0, R2, Rm2, A1, A2, A3 = sp.symbols("F0 F1 R0 R2 Rm2 A1 A2 A3")

    # Case A (3-AP S^c = {-1, 0, 1})
    F0_A = (R2 - F1**2) / 2
    Fm1_A = (R0 - F0_A**2) / (2 * F1)
    t_A = sp.cancel((Rm2 - Fm1_A**2) / (2 * F1))
    num_A, den_A = sp.fraction(t_A)
    assert sp.Poly(num_A, F1).degree() == 8 and sp.Poly(den_A, F1).degree() == 3
    assert sp.simplify(sp.Poly(num_A, F1).TC() + (4 * R0 - R2**2) ** 2) == 0
    assert sp.simplify(t_A.subs(F1, -F1) + t_A) == 0

    # Case B (3-AP-free, M >= 11)
    F2_B = (A1 - F1**2) / 2
    F3_B = (A2 - F2_B**2) / 2
    t_B = sp.cancel((A3 - F3_B**2) / (2 * F1))
    num_B, den_B = sp.fraction(t_B)
    assert sp.Poly(num_B, F1).degree() == 8 and sp.Poly(den_B, F1).degree() == 1
    assert sp.simplify(sp.Poly(num_B, F1).TC() - (64 * A3 - (A1**2 - 4 * A2) ** 2)) == 0
    assert sp.simplify(t_B.subs(F1, -F1) + t_B) == 0

    c = sp.Symbol("c")
    non3ap = {
        sp.Rational(0),
        sp.Rational(1),
        sp.Rational(2),
        sp.Rational(1, 2),
        sp.Rational(-1),
    }
    forb_sets = []
    for z1, z2, z3 in [
        (sp.Integer(0), sp.Integer(1), c),
        (sp.Integer(1), sp.Integer(0), c),
        (c, sp.Integer(0), sp.Integer(1)),
    ]:
        u1, u2, u3 = 2 * z1 - z2, 2 * z2 - z3, 2 * z3 - z1
        eqs = [
            u3 - u1,
            u3 - u2,
            u2 + z1 - 2 * z1,
            u2 + z3 - 2 * z1,
            u1 + z1 - 2 * z2,
            u1 + z2 - 2 * z2,
            u3 + z2 - 2 * z3,
            u3 + z3 - 2 * z3,
            u3 + u1 - 2 * z3,
            u3 + u2 - 2 * z3,
            2 * u3 - 2 * z3,
        ]
        for tgt in (2 * z1 - u3, 2 * z2 - u3):
            for s in (z1, z2, z3, u1, u2, u3):
                eqs.append(tgt - s)
        fs = set()
        for eq in eqs:
            eq = sp.expand(eq)
            assert eq != 0
            for sol in sp.solve(eq, c):
                if sol not in non3ap:
                    fs.add(sol)
        forb_sets.append(fs)

    common_primes = set()
    for a in forb_sets[0]:
        for b in forb_sets[1]:
            for d in forb_sets[2]:
                g1 = sp.gcd(sp.numer(a - b), sp.numer(a - d))
                for pf in sp.factorint(int(abs(g1))).keys():
                    common_primes.add(pf)
    assert all(pf <= 7 for pf in common_primes)

    # Case M = 7, S^c = {0, 1, 3}
    F1_7 = (A1 - F0**2) / 2
    F3_7 = (A2 - F1_7**2) / 2
    t_7 = sp.cancel((A3 - 2 * F0 - F3_7**2) / (2 * F1_7))
    num_7, den_7 = sp.fraction(t_7)
    assert sp.Poly(num_7, F0).degree() == 8 and sp.Poly(den_7, F0).degree() == 2
    assert sp.simplify(t_7 - t_7.subs(F0, -F0) + 4 * F0 / (A1 - F0**2)) == 0
    print(
        f"[M3-3] PASS: Step 1 Luroth parametrizations & M>=11 clean-perm covering (common primes={sorted(common_primes)})."
    )

    # [M3-4] Step 2 (4x3 Vandermonde corank-1 & character non-proportionality)
    U_A = sp.Matrix(4, 4, lambda i, j: x ** ([0, -1, -2, 1][int(j)] * int(i)))
    D4 = sp.diag(1, 1, -1, -1)
    V_B = sp.Matrix(3, 4, lambda i, j: x ** ([-1, 0, 1, -2][int(j)] * (int(i) + 4)))
    C2_AB = sp.Matrix(
        4,
        3,
        lambda i, j: (x ** (-2 * (int(j) + 4)) - x ** (-2 * int(i)))
        * (x ** (int(j) + 4) - x ** int(i)),
    )
    assert sp.simplify(U_A * D4 * V_B.T - C2_AB) == sp.zeros(4, 3)

    det_UA = sp.factor(U_A.det())
    det_VB3 = sp.factor(V_B[:, :3].det())
    for M_test in [5, 7, 11, 13, 17, 19]:
        p_test = M_test + 1
        while not (sp.isprime(p_test) and (p_test - 1) % M_test == 0):
            p_test += M_test
        om_t = pow(sp.primitive_root(p_test), (p_test - 1) // M_test, p_test)
        assert int(sp.numer(det_UA).subs(x, om_t)) % p_test != 0
        assert int(sp.numer(det_VB3).subs(x, om_t)) % p_test != 0

    for M_test in sp.primerange(7, 100):
        base_set = {1 % M_test, 0, (-1) % M_test, (-2) % M_test}
        for c_val in range(2, M_test):
            c_set = {c_val % M_test, 0, (-c_val) % M_test, (-2 * c_val) % M_test}
            assert base_set != c_set
    print("[M3-4] PASS: Step 2 4x3 Vandermonde corank-1 & character non-proportionality certified.")

    # [M3-5] Step 2 auxiliary: good pair {u1, u2} subset S & base point P_u
    for M_test in sp.primerange(7, 50):
        for c_val in range(2, M_test):
            Sc = {0, 1, c_val}
            S = [u for u in range(M_test) if u not in Sc]
            two_Sc = {(2 * z) % M_test for z in Sc}
            assert any(
                ((u1 + u2) % M_test) not in two_Sc
                for i, u1 in enumerate(S)
                for u2 in S[i + 1 :]
            )
            z1, z2, z3 = 0, 1, c_val
            M1 = {(2 * z1 - z2) % M_test, (2 * z2 - z3) % M_test, (2 * z3 - z1) % M_test}
            M2 = {(2 * z1 - z3) % M_test, (2 * z3 - z2) % M_test, (2 * z2 - z1) % M_test}
            assert any((not M1.issubset({u})) and (not M2.issubset({u})) for u in S)
    print("[M3-5] PASS: Step 2 good pair {u1, u2} & base point P_u verified for all primes 7 <= M < 50.")

    # [M3-6] Step 3 F_2-annihilator weight-2 support bound (<= 4 coordinates)
    M_test = 7
    wt2_vecs = [((1 << i) | (1 << j)) for i in range(M_test) for j in range(i + 1, M_test)]
    max_supp = 0
    for i, v1 in enumerate(wt2_vecs):
        for v2 in wt2_vecs[i + 1 :]:
            span = {0, v1, v2, v1 ^ v2}
            union_mask = 0
            for v in span:
                if v.bit_count() == 2:
                    union_mask |= v
            max_supp = max(max_supp, union_mask.bit_count())
    assert max_supp == 4
    print("[M3-6] PASS: Step 3 F_2-annihilator weight-2 support bound (<= 4 vertices) certified.")

    # [M3-7] Base-point freedom Lambda_0 cap X_{w,inf} = empty for all size-3 orbits in M = 7, 11
    for M_test, Sc_list in [(7, [{0, 1, 2}, {0, 1, 3}]), (11, [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}])]:
        for Sc in Sc_list:
            Sc_l = sorted(Sc)
            Fs = sp.symbols("a0:3")
            fmap = {Sc_l[i]: Fs[i] for i in range(3)}
            eqs_lam = [
                sum(
                    fmap[b] * fmap[d]
                    for b in Sc_l
                    for d in Sc_l
                    if (b + d) % M_test == (2 * a) % M_test
                )
                for a in Sc_l
            ]
            sols = sp.solve(eqs_lam, Fs, dict=True)
            assert all(all(s[v] == 0 for v in Fs) for s in sols)
    print("[M3-7] PASS: Lambda_0 cap X_{w,inf} = empty certified for all size-3 orbits in M=7, 11.")

    print(f"\nALL [M3-1]--[M3-7] CERTIFIED PASS in {time.time() - t0:.2f} s (zero float64).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
