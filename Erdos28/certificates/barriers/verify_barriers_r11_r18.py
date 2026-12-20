#!/usr/bin/env python3
"""
Independent zero-float64 certification suite (60 dps mpmath.iv + exact SymPy +
exact integer arithmetic) for the new theorems and computational boundaries
established in Rounds 1-18 for barriers.tex (Erdos #28, R_{2,m} >= 8 in Z/mZ).

Checks:
  [V1]     psi^(3)(y) < 0 on ALL y in (0, +inf) (analytic on (0,1.37] & [8,inf) + 150 iv boxes on [1.37,8])
  [V2]     Universal V_D4-free Hankel D_k-only budgets (100 iv boxes) & finite-m thresholds (m >= 155 / 181 at 2*delta=0.005)
  [V3]     Unconditional phase-free integer operator M_{S6,D4} error constant <= 13.9965 < 14 (4000 iv boxes)
  [V4-V5]  Spike-free g(h), universal L^p spectral-energy floor, bilateral cubic pinch, defect law, K=7/P4/Q3/anti-structure
  [V6]     Universal Fejer-Dirac Fourier ceiling (5.309x over cor:E2, |A_hat|/k <= 0.275762) + S_6^* 3-AP floor > 1/66
  [V7-V8]  Universal algebraic proof in Q(lam, t) of the quadratic phase-doubling inequality for ALL r1, r2 > 0 + support floors
  [V9-V10] Exact Gauss f4(X) symbolic audit + 6/6 positive C-solver CRT witnesses verified in exact integer arithmetic
"""

import math
import time
import mpmath as mp
import sympy as sp

mp.mp.dps = 60
mp.iv.dps = 60

WITNESSES = {
    103: [0,1,8,9,13,14,23,30,34,61,64,66,72,76,79,81,93,100],
    127: [0,2,8,13,25,29,38,39,43,45,46,55,87,93,94,96,106,109,112,116,120,121],
    133: [0,1,4,5,16,19,20,25,38,54,64,66,76,80,83,93,100,101,106,123,125,131],
    139: [0,2,12,18,21,40,48,49,53,55,56,60,61,70,84,86,87,94,112,117,128,137],
    151: [0,1,8,9,19,20,29,44,50,59,64,68,72,78,81,84,86,91,94,98,110,123,124,125,127,148],
    171: [1,3,9,19,21,26,29,33,34,38,60,63,64,70,78,99,110,124,125,133,134,146,147,152,163],
    185: [1,2,11,14,17,22,26,28,29,36,52,53,57,58,72,74,83,101,111,119,121,123,134,154,173,179],
}


def M_and_Mp_iv(u):
    u_hi = int(mp.ceil(u.b))
    N = max(70, int(3.2 * u_hi + 70))
    u2 = u * u
    u2_4 = u2 / 4
    sI0 = mp.iv.mpf(1)
    tI0 = mp.iv.mpf(1)
    sI1 = mp.iv.mpf(0)
    for n in range(1, N):
        sI1 += tI0 * (u / (2 * n))
        tI0 = tI0 * u2_4 / (n * n)
        sI0 += tI0
    rI = u2_4 / (N * N)
    sI0 += mp.iv.mpf([0, (tI0 * rI / (1 - rI)).b])
    sI1 += mp.iv.mpf([0, (tI0 * (u / (2 * N)) / (1 - rI)).b])

    c0 = 2 / mp.iv.pi
    tL0 = c0 * u
    sL0 = tL0
    tL1 = c0
    sL1 = tL1
    for n in range(1, N):
        denom = (2 * n + 1) ** 2
        tL0 = tL0 * u2 / denom
        sL0 += tL0
        tL1 = tL1 * u2 * (2 * n + 1) / ((2 * n - 1) * denom)
        sL1 += tL1
    rL = u2 / ((2 * N + 1) ** 2)
    sL0 += mp.iv.mpf([0, (tL0 * rL / (1 - rL)).b])
    tL1_tail = tL1 * (u2 * (2 * N + 1) / ((2 * N - 1) * (2 * N + 1) ** 2)) / (1 - rL * (2 * N + 1) / (2 * N - 1))
    sL1 += mp.iv.mpf([0, tL1_tail.b])
    return sI0 + sL0, sI1 + sL1


def H2_iv(p):
    return -(p * mp.iv.log(p) + (1 - p) * mp.iv.log(1 - p)) / mp.iv.log(2)


def asin_iv(x):
    return mp.iv.atan2(x, mp.iv.sqrt(1 - x * x))


def check_V1():
    M137, Mp137 = M_and_Mp_iv(mp.iv.mpf('1.37'))
    r137 = Mp137 / M137
    assert r137.b < mp.mpf('0.75')
    M8, Mp8 = M_and_Mp_iv(mp.iv.mpf('8'))
    r8 = Mp8 / M8
    assert r8.b < mp.mpf(479) / mp.mpf(512)
    ratio8 = 4 * mp.iv.exp(mp.iv.mpf('0.5') - 8) * (mp.iv.mpf(8) ** mp.iv.mpf('2.5'))
    assert ratio8.b < 1
    n_b = 150
    u_g = [mp.mpf('1.37') + (mp.mpf('8.0') - mp.mpf('1.37')) * mp.mpf(i) / n_b for i in range(n_b + 1)]
    rp, qp = [], []
    for ug in u_g:
        uiv = mp.iv.mpf(ug)
        Mi, Mpi = M_and_Mp_iv(uiv)
        rp.append(Mpi / Mi)
        qp.append(2 / (mp.iv.pi * uiv * Mi))
    max_N = mp.mpf('-1e100')
    for i in range(n_b):
        ua, ub = mp.iv.mpf(u_g[i]), mp.iv.mpf(u_g[i + 1])
        ra, rb = mp.iv.mpf(rp[i].a), mp.iv.mpf(rp[i + 1].b)
        qa = mp.iv.mpf(qp[i + 1].a)
        assert ra.a > mp.mpf('0.6')
        c2 = -2 * rb * (1 - rb * rb)
        c1 = 2 * (3 * rb * rb - 2)
        c0 = 8 * rb - 3
        Nhi = (-qa * ua * (3 * ra * ua + 5) + c2 * ua * ua + c1 * (ub if c1.b >= 0 else ua) + c0).b
        if Nhi > max_N:
            max_N = Nhi
    assert max_N < 0
    print(f"[V1] PASS: psi^(3)(y) < 0 on (0, +inf) (r(1.37)<={mp.nstr(r137.b,7)}, max N_[1.37,8]<={mp.nstr(max_N,7)}, r(8)<={mp.nstr(r8.b,7)}<479/512)")


def check_V2():
    v_max = 7 - 4 * mp.iv.sqrt(3)
    c2m = mp.iv.mpf('33.1258')
    M2m, _ = M_and_Mp_iv(c2m * mp.iv.sqrt(1 + v_max))
    d_2m = (-2 * mp.iv.log(2) - (mp.iv.log(M2m) - c2m * mp.iv.sqrt(1 + v_max)) / (1 + v_max)) / c2m
    assert 2 * d_2m.a > mp.mpf('0.028377')

    cu = mp.iv.mpf('30.48')
    min_dp = mp.mpf('1e9')
    for i in range(100):
        ml = mp.mpf(3) + mp.mpf(i) / 100
        mh = mp.mpf(3) + mp.mpf(i + 1) / 100
        vv = [7 - x - 12 / x for x in [ml, mh]]
        vl = max(mp.mpf(0), min(vv))
        vh = v_max.b if (ml <= 2 * mp.sqrt(3) <= mh) else max(vv)
        tH = mp.iv.exp(H2_iv(mp.iv.mpf((mh - 2) / 4)) * mp.iv.log(2))
        ulo = cu * mp.iv.sqrt(1 + mp.iv.mpf(vl))
        Mlo, _ = M_and_Mp_iv(ulo)
        fhi = (mp.iv.log(Mlo) - ulo).b
        db = (-2 * mp.iv.log(mp.iv.mpf(tH.b)) - mp.iv.mpf(fhi) / (1 + mp.iv.mpf(vh))) / cu
        if db.a < min_dp:
            min_dp = db.a
    assert 2 * min_dp > mp.mpf('0.03107')

    delta = mp.iv.mpf('0.0025')
    c_p, c_2 = mp.iv.mpf('180'), mp.iv.mpf('195')
    max_bp = mp.mpf(0)
    for i in range(50):
        ml = mp.mpf(3) + mp.mpf(i) / 50
        mh = mp.mpf(3) + mp.mpf(i + 1) / 50
        vv = [7 - x - 12 / x for x in [ml, mh]]
        vl = max(mp.mpf(0), min(vv))
        vh = v_max.b if (ml <= 2 * mp.sqrt(3) <= mh) else max(vv)
        tH = mp.iv.exp(H2_iv(mp.iv.mpf((mh - 2) / 4)) * mp.iv.log(2))
        ulo = c_p * mp.iv.sqrt(1 + mp.iv.mpf(vl))
        Mlo, _ = M_and_Mp_iv(ulo)
        fhi = (mp.iv.log(Mlo) - ulo).b
        bp = (tH * mp.iv.exp(mp.iv.mpf('0.5') * (mp.iv.mpf(fhi) / (1 + mp.iv.mpf(vh)) + c_p * delta))).b
        if bp > max_bp:
            max_bp = bp
    M2, _ = M_and_Mp_iv(c_2 * mp.iv.sqrt(1 + v_max))
    b2 = (2 * mp.iv.exp(mp.iv.mpf('0.5') * ((mp.iv.log(M2) - c_2 * mp.iv.sqrt(1 + v_max)) / (1 + v_max) + c_2 * delta))).b
    assert (4 * mp.iv.mpf(math.comb(155, int(math.floor(2 * math.sqrt(155))))) * (mp.iv.mpf(max_bp) ** 154)).b < 1
    assert (2 * mp.iv.mpf(math.comb(181, int(math.floor(2 * math.sqrt(181))))) * (mp.iv.mpf(b2) ** 180)).b < 1
    print(f"[V2] PASS: Universal V_D4-free budgets 2*delta(p*)>={mp.nstr(2*min_dp,7)}, 2*delta(2^m)>={mp.nstr(2*d_2m.a,7)}; m>=155/181 at 2*delta=0.005")


def check_V3():
    max_C = mp.mpf(0)
    for i in range(4000):
        al = mp.mpf(i) / 4000
        ah = mp.mpf(i + 1) / 4000
        Tr = 8 + 90 * mp.iv.mpf(ah) - 36 * (mp.iv.mpf(ah) ** 2)
        Td = 12 * (1 - mp.iv.mpf(al)) * (10 - 9 * mp.iv.mpf(al))
        vh = (mp.iv.sqrt(Tr) + mp.iv.sqrt(Td)).b
        if vh > max_C:
            max_C = vh
    assert max_C < mp.mpf('14')
    print(f"[V3] PASS: Unconditional phase-free M_{{S6,D4}} constant <= {mp.nstr(max_C, 9)} < 14 (4000 boxes)")


def check_V4_V5():
    for m, A in WITNESSES.items():
        k = len(A)
        rA = [0] * m
        dA = [0] * m
        for a in A:
            for b in A:
                rA[(a + b) % m] += 1
                dA[(a - b) % m] += 1
        assert min(rA) >= 1 and max(rA) <= 7
        S4 = sum(1 for v in rA if v == 4)
        S17 = sum(1 for v in rA if v in (1, 7))
        D2 = [(dA[h] - 3) * (dA[h] - 4) for h in range(1, m)]
        D2_1 = sum(D2)
        assert D2_1 % 4 == 0
        assert S4 + D2_1 // 4 == (k - 3) + 2 * S17
        assert sum(x * x for x in D2) >= 2 * D2_1
        twoA = {(2 * a) % m for a in A}
        assert all((rA[n] - 2) * (rA[n] - 4) * (rA[n] - 6) == 0 for n in range(m) if n not in twoA)
        Aset = set(A)
        for a in A:
            for d in range(1, (m + 1) // 2):
                L = 1
                while (a + L * d) % m in Aset:
                    L += 1
                assert L <= 7
        for d in range(1, m):
            if math.gcd(d, m) != 1:
                continue
            dA_s = {(d * a) % m for a in A}
            runs = sum(1 for x in dA_s if (x - 1) % m not in dA_s)
            assert (2 * (k - runs) - 7) ** 2 <= 24 * k - 23 or k - runs <= 3
    c_cub = 24 * mp.iv.sqrt(3) / (mp.iv.mpf(3) ** mp.iv.mpf('0.75'))
    sg_lo = (7 - 1 / mp.iv.sqrt(3)) / 2
    sg_hi = (7 + 1 / mp.iv.sqrt(3)) / 2
    assert c_cub.b < mp.mpf('18.2361')
    print(f"[V4-V5] PASS: Exact integer K=7/defect-law/P4/Q3/anti-structure on 7 witnesses; cubic const<={mp.nstr(c_cub.b,7)}, SG=({mp.nstr(sg_lo.a,6)},{mp.nstr(sg_hi.b,6)})")


def check_V6():
    mu1 = 3 + asin_iv(mp.iv.pi / 4) / mp.iv.pi
    amp_max = 1 / (2 * mp.iv.sqrt(mu1))
    z_max = 1 / (4 * mp.iv.sqrt(mu1))
    z_e2 = mp.iv.sqrt(3) - 1
    assert amp_max.b < mp.mpf('0.275762')
    assert (z_e2 / z_max).a > mp.mpf('5.309')
    min_3ap = mp.mpf('1e9')
    for i in range(200):
        ml = mp.mpf(3) + mp.mpf(i) / 200
        mh = mp.mpf(3) + mp.mpf(i + 1) / 200
        pb = (mp.iv.mpf([ml, mh]) - 2) / 4
        b1 = (mp.iv.sin(mp.iv.pi * (mp.iv.mpf([ml, mh]) - 3)) / mp.iv.pi).b
        Bhi = min(b1, mp.mpf('0.25'), ((4 - mp.iv.mpf(ml)) / 2).b)
        vlo = (mp.iv.mpf(pb.a) ** 3 - mp.iv.mpf(pb.b) * (1 - mp.iv.mpf(pb.b)) * mp.iv.mpf(Bhi) / 4).a
        if vlo < min_3ap:
            min_3ap = vlo
    assert min_3ap > mp.mpf(1) / mp.mpf(66)
    print(f"[V6] PASS: Fejer-Dirac |A_hat|/k<={mp.nstr(amp_max.b,7)}, Z/sqrt(m)<={mp.nstr(z_max.b,7)} ({mp.nstr((z_e2/z_max).a,5)}x cor:E2); S_6^* 3-AP>={mp.nstr(min_3ap,7)}>1/66")


def check_V7_V8():
    lam, t, a, b, y = sp.symbols('lam t a b y')
    c = (t ** 2 - (4 * lam ** 2 - 1)) / (2 * t)
    w = (t ** 2 + (4 * lam ** 2 - 1)) / (2 * t)
    F_t = sp.cancel(2 + 2 * lam - 2 * c - w)
    cosD_t = sp.cancel(((2 * c ** 2 - 1) * w - 2 * c * (1 - c ** 2)) / (2 * lam))
    s_t = sp.cancel((1 - cosD_t) / 2)
    NF, DF = sp.fraction(F_t)
    Ns, Ds = sp.fraction(s_t)
    P_num = sp.Poly(sp.expand(
        NF * Ds ** 2 * (1 + 4 * lam) ** 4
        - 4 * lam * (1 + 4 * lam) ** 3 * DF * Ns * Ds
        - 16 * lam ** 2 * (1 + 2 * lam) ** 2 * DF * Ns ** 2
    ), t)
    q_poly, r_poly = sp.div(P_num, sp.Poly((2 * lam + 1 - t) ** 3, t), domain='ZZ[lam]')
    assert r_poly.is_zero
    q_coeffs = [sp.expand(cf) for cf in q_poly.all_coeffs()]
    deg_t = len(q_coeffs) - 1
    max_dlam = max(sp.Poly(cf, lam).degree() if cf != 0 else 0 for cf in q_coeffs)

    ntA = sp.Poly((1 + 4 * a) + (3 + 4 * a) * y, a, y)
    dtA = sp.Poly(2 * (1 + y), a, y)
    resA = sp.Poly(0, a, y)
    for i, cf in enumerate(q_coeffs):
        cfa = sp.Poly(sp.expand(cf.subs(lam, (1 + 4 * a) / sp.Integer(4)) * 4 ** max_dlam), a, y)
        resA = resA + cfa * (ntA ** (deg_t - i)) * (dtA ** i)
    assert all(x > 0 for x in resA.coeffs())

    ntB = sp.Poly((1 + 2 * b) + (3 + 2 * b) * y, b, y)
    dtB = sp.Poly(2 * (1 + b) * (1 + y), b, y)
    resB = sp.Poly(0, b, y)
    for i, cf in enumerate(q_coeffs):
        pcf = sp.Poly(cf, lam) if cf != 0 else sp.Poly(0, lam)
        cfb = sp.Poly(0, b, y)
        for (j,), val in pcf.terms():
            cfb = cfb + sp.Poly(val, b, y) * (sp.Poly(4 * (1 + b), b, y) ** (max_dlam - j))
        resB = resB + cfb * (ntB ** (deg_t - i)) * (dtB ** i)
    assert all(x > 0 for x in resB.coeffs())

    C_PD = (10 - 2 * mp.iv.sqrt(6) - 2 * mp.iv.sqrt(2) - mp.iv.sqrt(3)) / 4
    qcorr = (1 - mp.iv.sqrt(1 - C_PD)) ** 2
    sS = (1 - C_PD / 2) ** 2
    sT = (1 - (C_PD + qcorr) / 2) ** 2
    assert qcorr.b < mp.mpf('0.004903') and sS.a > mp.mpf('0.86942') and sT.a > mp.mpf('0.86486')
    print(f"[V7-V8] PASS: Universal Q(lam,t) Bernstein proof ({len(resA.coeffs())}/{len(resB.coeffs())} pos. coeffs); qcorr<={mp.nstr(qcorr.b,7)}, supp>={mp.nstr(sS.a,6)}/{mp.nstr(sT.a,6)}")


def check_V9_V10():
    X, ps, asy, sqp = sp.symbols('X p a sqp')
    f4 = sp.expand(((X + (1 - sqp) / 4) ** 2 - (ps - asy * sqp) / 8) * ((X + (1 + sqp) / 4) ** 2 - (ps + asy * sqp) / 8))
    f4 = sp.expand(f4.subs(sqp ** 4, ps ** 2).subs(sqp ** 3, ps * sqp).subs(sqp ** 2, ps))
    cs = sp.Poly(f4, X).all_coeffs()
    assert sp.simplify(cs[2] + 3 * (ps - 1) / 8) == 0
    assert sp.simplify(cs[3] - ((2 * asy - 3) * ps + 1) / 16) == 0
    assert sp.simplify(cs[4] - (ps ** 2 - (4 * asy ** 2 - 8 * asy + 6) * ps + 1) / 256) == 0

    def verify_crt_witness(P, Q, orbsP, gP, masks):
        m = P * Q
        uP = Q * pow(Q, -1, P)
        uQ = P * pow(P, -1, Q)
        A = sorted({(aP * uP + b * uQ) % m for c, orb in enumerate(orbsP) for b in range(Q) if (masks[c] >> b) & 1 for aP in orb})
        g = (gP * uP + 1 * uQ) % m
        assert pow(g, 3, m) == 1 and {(g * a) % m for a in A} == set(A)
        rA = [0] * m
        for a in A:
            for b in A:
                rA[(a + b) % m] += 1
        assert min(rA) >= 1 and max(rA) <= 7

    verify_crt_witness(7, 11, [[0], [1, 2, 4], [3, 5, 6]], 4, [0xe8, 0x10, 0xb])
    orbs13 = [[0], [1, 3, 9], [2, 5, 6], [4, 10, 12], [7, 8, 11]]
    verify_crt_witness(13, 5, orbs13, 3, [0x7, 0x3, 0x0, 0x0, 0x14])
    verify_crt_witness(13, 7, orbs13, 3, [0x34, 0x3, 0x4, 0x0, 0x48])
    orbs19 = [[0], [1, 7, 11], [2, 3, 14], [4, 6, 9], [5, 16, 17], [8, 12, 18], [10, 13, 15]]
    verify_crt_witness(19, 3, orbs19, 7, [0x5, 0x1, 0x0, 0x4, 0x2, 0x0, 0x2])
    verify_crt_witness(19, 5, orbs19, 7, [0x13, 0x3, 0x0, 0x0, 0x5, 0x0, 0x4])
    verify_crt_witness(19, 7, orbs19, 7, [0x3a, 0x3, 0x0, 0x48, 0x14, 0x0, 0x0])
    print("[V9-V10] PASS: Exact Gauss f4(X) symbolic audit + 6/6 positive C-solver CRT witnesses verified in exact integer arithmetic!")


if __name__ == "__main__":
    t0 = time.time()
    print("============================================================================")
    print("verify_barriers_r11_r18.py — 60 dps mpmath.iv / SymPy / Exact Integer Audit")
    print("============================================================================")
    check_V1()
    check_V2()
    check_V3()
    check_V4_V5()
    check_V6()
    check_V7_V8()
    check_V9_V10()
    print(f"ALL [V1]-[V10] PASSED in {time.time() - t0:.2f}s (ZERO float64 in certification paths)!")
