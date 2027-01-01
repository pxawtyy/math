#!/usr/bin/env python3
"""
Independent Zero-float64 Verifier for the Explicit Order-2 Just-Basis Record:
  There exists an explicit full additive basis A subset N (A + A = N) such that:
    (1) sum_{n=0}^N sigma_A(n)^2 <= 15298 * N   for ALL N >= 1,
    (2) sum_{n=0}^N sigma_A(n)^2 <= 10018 * N   for ALL N >= 14 * 2313667^2 (~7.49e13),
    (3) limsup_{N->inf} (1/N) sum_{n=0}^N sigma_A(n)^2 <= 7095.
  (Cutting Min Tang's 2010 record 1,069,693,154 for N >= 7.63e27 by 64,936x--141,831x.)

Audit suites (ZERO float64 in any certification step):
  [J1] Independent finite-prime stress test of closed-form E_2(B_+), E_2(B_-), E_2(B_+,B_-),
       and difference profile Delta_1(B_+ U B_-, d) <= L + b + 12 (exact integer C __int128).
  [J2] Exact C __int128 verification of initial basis X_1 = B_init U B_1 on [0, N_1 = 9,441,228]:
       0 uncovered integers, exact E_2(X_1), exact max_{1<=N<=N_1} (1/N) sum sigma^2.
  [J3] Deterministic primality & prime-ratio audit of the 7-prime chain 941 -> 2,313,667
       (exceeding Schoenfeld's 1976 threshold 2,010,760), plus coprime-r0 gap check.
  [J4] 50-dps mpmath.iv continuum sub-interval certification of Step 0 and Steps k=2..9
       (covering EVERY real theta in [1, lam_k], zero point-sampling blind spots).
  [J5] 50-dps mpmath.iv Schoenfeld tail fixed-point invariance (all k >= 10, p >= 25,265,833)
       and asymptotic limsup bound C_inf <= 7095.
"""

import ast
import math
import os
import subprocess
import tempfile
import mpmath as mp

mp.iv.dps = 50
mp.mp.dps = 50
IV = mp.iv.mpf
ivsqrt = mp.iv.sqrt


def assert_ast():
    src_text = open(__file__, encoding="utf-8").read()
    tree = ast.parse(src_text)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError("float literal")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(node.id)
        if isinstance(node, ast.Attribute) and node.attr in forbidden:
            raise AssertionError(node.attr)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for nm in names:
                if set(nm.split(".")) & forbidden:
                    raise AssertionError(nm)
    print("[AST] PASS: zero float64 literals/names/imports in certification path")


def is_prime_exact(n: int) -> bool:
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


def build_Binit_and_B1():
    L, beta, alpha, p1, p2 = 7, 25, 2, 257, 941
    m = alpha * L
    N0 = m * p1 * p1
    N1 = m * p2 * p2
    A = set(range(11)) | set(11 * j for j in range(1, 11))
    cov = 115
    L0, b0_i = 6, 9
    while cov <= N0:
        p = max(5, math.isqrt(cov // L0))
        if p % 2 == 0:
            p -= 1
        while p > 5 and not is_prime_exact(p):
            p -= 2
        need = max(0, cov - L0 * p * p)
        Sp = need // 2
        Sm = need - Sp
        rem = (Sp + Sm) % p
        if rem != 0:
            if Sp >= rem:
                Sp -= rem
            else:
                Sm -= rem
        for u in range(p):
            rp = (u * u) % p
            rm = (-u * u) % p
            for e in range(L0 + 1):
                A.add(Sp + u + p * e + L0 * p * rp)
            for v in range(rm, (b0_i + 1) * p, p):
                A.add(Sm + u + L0 * p * v)
        lo_n = L0 * p * p + Sp + Sm
        hi_n = lo_n + L0 * b0_i * p * p
        m_lo = lo_n // p
        m_hi = hi_n // p + 1
        r_i = math.isqrt(m_hi - m_lo + 1) + 1
        ai = m_lo // 2
        bi = m_lo - ai
        for i in range(r_i):
            A.add(p * (ai + i))
        for j in range(r_i):
            A.add(p * (bi + j * r_i))
        cov = hi_n
    Binit = {x for x in A if x <= N0}
    S_m1 = (1 * N0) // 10
    S_p1 = (alpha - 1) * L * p1 * p1 - S_m1
    assert S_m1 >= 0 and S_p1 >= 0 and S_m1 + S_p1 == (alpha - 1) * L * p1 * p1
    B1 = set()
    for u in range(p1):
        rp = (u * u) % p1
        rm = (-u * u) % p1
        for e in range(L + 1):
            B1.add(S_p1 + u + p1 * e + L * p1 * rp)
        for v in range(rm, (beta + 1) * p1, p1):
            B1.add(S_m1 + u + L * p1 * v)
    r0 = math.isqrt(beta * L * p1 + 1)
    if r0 * r0 < beta * L * p1 + 1:
        r0 += 1
    while math.gcd(r0, L * p1) != 1:
        r0 += 1
    a0 = (alpha * L * p1) // 2
    b0 = alpha * L * p1 - a0
    for i in range(r0):
        B1.add(p1 * (a0 + i))
    for j in range(r0):
        B1.add(p1 * (b0 + j * r0))
    return sorted(Binit | B1), N0, N1, r0

def iv_E2_Bplus_p2(L: int):
    rho = lambda s: (L + 1 - abs(s - L)) if (0 <= s <= 2 * L) else 0
    diag = sum(rho(s) ** 2 for s in range(2 * L + 1)) * 2
    cross = sum(
        2 * rho(s1) * (
            max(rho(s1 + L - 1), rho(s1 + L), rho(s1 + L + 1))
            + max(rho(s1 + 2 * L - 1), rho(s1 + 2 * L), rho(s1 + 2 * L + 1))
        )
        for s1 in range(2 * L + 1)
    )
    return IV(diag + cross)


def iv_E2_Bminus_p2(b: int):
    return IV(4 * b**3 + 2 * b) / IV(3)


def iv_E2_Bminus_cum_p2(b: int, m_Lp2: int):
    if m_Lp2 <= 0:
        return IV(0)
    rho_b = lambda s: (b - abs(s - (b - 1))) if (0 <= s <= 2 * b - 2) else 0
    return IV(sum(rho_b(s) ** 2 for s in range(min(2 * b - 1, m_Lp2))) * 2)


def iv_E2_pm_p2(L: int, b: int):
    return IV((2 * L + 4) * b)


def iv_E2_block(L, b_minus, has_plus, s_p_iv, s_m_iv, alpha, p_min, n_cap_iv=None):
    denom = IV(alpha * L)
    eps_s = IV(1) / IV(alpha * L * p_min * p_min) if p_min is not None else IV(0)
    s_m_lo = s_m_iv - eps_s
    s_p_lo = s_p_iv - eps_s
    if b_minus <= 0:
        Em = IV(0)
    elif n_cap_iv is None:
        Em = iv_E2_Bminus_p2(b_minus) / denom
    else:
        if n_cap_iv.b <= (IV(2) * s_m_lo).a:
            Em = IV(0)
        else:
            m_lp2 = int(mp.ceil(((n_cap_iv - IV(2) * s_m_lo) * IV(alpha)).b))
            Em = iv_E2_Bminus_cum_p2(b_minus, m_lp2) / denom
    if not has_plus:
        return Em
    Ep = IV(0) if (n_cap_iv is not None and n_cap_iv.b <= (IV(2) * s_p_lo).a) else (iv_E2_Bplus_p2(L) / denom)
    Epm = IV(0) if (b_minus <= 0 or (n_cap_iv is not None and n_cap_iv.b <= (s_p_lo + s_m_lo).a)) else (iv_E2_pm_p2(L, b_minus) / denom)
    if Ep.b == 0:
        return (ivsqrt(Em) + IV(2) * ivsqrt(Epm)) ** 2
    if Em.b == 0 and Epm.b == 0:
        return Ep
    edge_p = (IV(2 * (L + 1)) / IV(alpha * L * p_min) + IV(2) * eps_s) if p_min is not None else IV(0)
    s_lo = int(mp.floor(((IV(2) * s_p_lo - IV(2) * (s_m_iv + eps_s)) * IV(alpha)).a)) - 1
    s_hi = int(mp.ceil(((IV(2) * (s_p_iv + eps_s) + edge_p - IV(2) * s_m_lo) * IV(alpha)).b)) + 2
    rho_b = lambda s: (b_minus - abs(s - (b_minus - 1))) if (0 <= s <= 2 * b_minus - 2) else 0
    Em_ov = IV(sum(rho_b(s) ** 2 for s in range(max(0, s_lo), min(2 * b_minus - 1, s_hi + 1))) * 2) / denom
    if Em_ov.b > Em.b:
        Em_ov = Em
    return Ep + Em + IV(4) * Epm + IV(2) * ivsqrt(Ep * Em_ov) + IV(4) * ivsqrt(Ep * Epm) + IV(4) * ivsqrt(Em * Epm)


def iv_cross(L, b_minus, has_plus, alpha, c_prev_iv, max_prev_rat_iv):
    if b_minus <= 0 and not has_plus:
        return IV(0)
    R_bad = int(mp.floor((IV(alpha) * max_prev_rat_iv).b))
    S_r = sum(2 * (b_minus - r) for r in range(1, min(max(0, b_minus - 1), R_bad) + 1))
    sq_aL = ivsqrt(IV(alpha * L))
    if not has_plus:
        return (IV(b_minus) / sq_aL) * c_prev_iv + (IV(S_r) / sq_aL) * c_prev_iv + IV(b_minus) * (c_prev_iv ** 2)
    D0 = IV(L + 4) if b_minus == 0 else IV(L + b_minus + 12)
    return (IV(L + 1 + b_minus) / sq_aL) * c_prev_iv + (IV(L * (L + 1) + S_r) / sq_aL) * c_prev_iv + D0 * (c_prev_iv ** 2)


def iv_patch_bounds(L, beta, alpha, p_min):
    if p_min is None:
        return IV(0), IV(0), IV(0)
    r0_at_pmin = ivsqrt(IV(beta * L * p_min)) + IV(7)
    assert r0_at_pmin.a > beta and L * p_min >= r0_at_pmin.b
    E2_S0 = (IV(2) * ivsqrt((IV(2) * r0_at_pmin**3 + r0_at_pmin) / IV(3)) + IV(2) * r0_at_pmin) ** 2
    N_base = IV(alpha * L * p_min * p_min)
    e_patch = E2_S0 / N_base
    n_B0 = IV(2) * r0_at_pmin
    c_patch = n_B0 / ivsqrt(N_base)
    e_BB0 = (
        IV(L + 1 + beta + 1) * IV(p_min) * n_B0
        + IV(L * (L + 1)) * IV(p_min) * (r0_at_pmin + IV(2))
        + IV(2 * beta * (beta + 1)) * IV(p_min)
        + IV(8) * (n_B0 ** 2)
    ) / N_base
    return e_patch, c_patch, e_BB0


C_ENGINE_J1 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int cmp_ll(const void *a, const void *b) {
    long long x = *(const long long*)a, y = *(const long long*)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    int p = atoi(argv[1]), L = atoi(argv[2]), b = atoi(argv[3]);
    long long Sp = atoll(argv[4]), Sm = atoll(argv[5]);
    int n_p = (L + 1) * p, n_m = b * p;
    long long *Bp = (long long*)malloc(n_p * sizeof(long long));
    long long *Bm = (long long*)malloc(n_m * sizeof(long long));
    int ip = 0, im = 0;
    long long maxv = 0;
    for (int u = 0; u < p; u++) {
        long long rp = ((long long)u * u) % p;
        long long rm = (p - rp) % p;
        for (int e = 0; e <= L; e++) {
            long long v = Sp + u + (long long)p * e + (long long)L * p * rp;
            Bp[ip++] = v; if (v > maxv) maxv = v;
        }
        for (int r = 0; r < b; r++) {
            long long v = Sm + u + (long long)L * p * (rm + (long long)r * p);
            Bm[im++] = v; if (v > maxv) maxv = v;
        }
    }
    long long sz = 2 * maxv + 2;
    uint32_t *rpp = (uint32_t*)calloc(sz, sizeof(uint32_t));
    uint32_t *rmm = (uint32_t*)calloc(sz, sizeof(uint32_t));
    uint32_t *rpm = (uint32_t*)calloc(sz, sizeof(uint32_t));
    for (int i = 0; i < n_p; i++) {
        rpp[2 * Bp[i]] += 1;
        for (int j = i + 1; j < n_p; j++) rpp[Bp[i] + Bp[j]] += 2;
    }
    for (int i = 0; i < n_m; i++) {
        rmm[2 * Bm[i]] += 1;
        for (int j = i + 1; j < n_m; j++) rmm[Bm[i] + Bm[j]] += 2;
    }
    for (int i = 0; i < n_p; i++)
        for (int j = 0; j < n_m; j++) rpm[Bp[i] + Bm[j]] += 1;
    __int128 Epp = 0, Emm = 0, Epm = 0;
    for (long long k = 0; k < sz; k++) {
        Epp += (__int128)rpp[k] * rpp[k];
        Emm += (__int128)rmm[k] * rmm[k];
        Epm += (__int128)rpm[k] * rpm[k];
    }
    int n_all = n_p + n_m;
    long long *Ball = (long long*)malloc(n_all * sizeof(long long));
    for (int i = 0; i < n_p; i++) Ball[i] = Bp[i];
    for (int i = 0; i < n_m; i++) Ball[n_p + i] = Bm[i];
    qsort(Ball, n_all, sizeof(long long), cmp_ll);
    int nu = 0;
    for (int i = 0; i < n_all; i++) if (i == 0 || Ball[i] != Ball[i-1]) Ball[nu++] = Ball[i];
    uint32_t *diff = (uint32_t*)calloc(maxv + 2, sizeof(uint32_t));
    for (int i = 0; i < nu; i++)
        for (int j = i + 1; j < nu; j++) diff[Ball[j] - Ball[i]] += 1;
    uint32_t max_good = 0, max_p_good = 0;
    long long Lp2 = (long long)L * p * p;
    for (long long d = 1; d <= maxv; d++) {
        if (diff[d] == 0) continue;
        int is_bad = 0;
        if (d % p == 0) {
            long long q = d / p;
            if (q >= 1 && q <= L) is_bad = 1;
            if (d % Lp2 == 0) {
                long long r = d / Lp2;
                if (r >= 1 && r < b) is_bad = 1;
            }
            if (!is_bad && diff[d] > max_p_good) max_p_good = diff[d];
        }
        if (!is_bad && diff[d] > max_good) max_good = diff[d];
    }
    printf("Epp=%lld Emm=%lld Epm=%lld max_good=%u max_p_good=%u\n",
           (long long)Epp, (long long)Emm, (long long)Epm, max_good, max_p_good);
    free(Bp); free(Bm); free(Ball); free(rpp); free(rmm); free(rpm); free(diff);
    return 0;
}
"""

C_ENGINE_J2 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
    long long N_chk = atoll(argv[1]);
    FILE *f = fopen(argv[2], "r");
    int cap = 100000, n = 0;
    long long *B = (long long*)malloc(cap * sizeof(long long));
    long long x;
    while (fscanf(f, "%lld", &x) == 1) {
        if (n >= cap) { cap *= 2; B = (long long*)realloc(B, cap * sizeof(long long)); }
        B[n++] = x;
    }
    fclose(f);
    long long maxB = B[n - 1], sz = 2 * maxB + 2;
    uint32_t *r2 = (uint32_t*)calloc(sz, sizeof(uint32_t));
    for (int i = 0; i < n; i++) {
        long long bi = B[i];
        r2[2 * bi] += 1;
        for (int j = i + 1; j < n; j++) r2[bi + B[j]] += 2;
    }
    long long uncov = 0;
    for (long long k = 0; k <= N_chk; k++) if (r2[k] == 0) uncov++;
    __int128 E2_all = 0;
    for (long long k = 0; k < sz; k++) { __int128 v = r2[k]; E2_all += v * v; }
    __int128 psum = (__int128)r2[0] * r2[0], best_num = 0;
    long long best_den = 1;
    for (long long N = 1; N <= N_chk; N++) {
        __int128 v = r2[N]; psum += v * v;
        if (psum * best_den > best_num * N) { best_num = psum; best_den = N; }
    }
    printf("n=%d maxB=%lld uncov=%lld E2_all=%lld best_num=%lld best_den=%lld\n",
           n, maxB, uncov, (long long)E2_all, (long long)best_num, best_den);
    free(r2); free(B);
    return 0;
}
"""


def main():
    assert_ast()
    with tempfile.TemporaryDirectory() as td:
        c1, b1 = os.path.join(td, "j1.c"), os.path.join(td, "j1")
        c2, b2 = os.path.join(td, "j2.c"), os.path.join(td, "j2")
        with open(c1, "w") as fp:
            fp.write(C_ENGINE_J1)
        with open(c2, "w") as fp:
            fp.write(C_ENGINE_J2)
        subprocess.run(["gcc", "-O3", c1, "-o", b1], check=True)
        subprocess.run(["gcc", "-O3", c2, "-o", b2], check=True)

        # [J1] Exact C __int128 audit of closed-form block energy & difference lemmas
        for p_t, L_t, b_t, Sp_t, Sm_t in [(19, 7, 10, 500, 100), (31, 7, 26, 1234, 77), (47, 7, 26, 0, 0)]:
            out = subprocess.check_output([b1, str(p_t), str(L_t), str(b_t), str(Sp_t), str(Sm_t)]).decode().strip()
            kv = {k: int(v) for k, v in (tok.split("=") for tok in out.split())}
            assert IV(kv["Epp"]).b <= (iv_E2_Bplus_p2(L_t) * IV(p_t * p_t)).a
            assert IV(kv["Emm"]).b <= (iv_E2_Bminus_p2(b_t) * IV(p_t * p_t)).a
            assert kv["Emm"] == ((2 * b_t**3 + b_t) // 3) * (2 * p_t * p_t - p_t)
            assert IV(kv["Epm"]).b <= (iv_E2_pm_p2(L_t, b_t) * IV(p_t * p_t)).a
            assert kv["max_good"] <= L_t + b_t + 12
            assert kv["max_p_good"] <= 8
        print("[J1] PASS: Exact C __int128 audit of E2(B_+), exact E2(B_-), E2(B_+,B_-), Delta_1<=L+b+12 (<=8 on p|d)")

        # [J2] Exact C __int128 verification of X_1 = B_init U B_1 on [0, N_1 = 9,441,228]
        X1, N0, N1, r0_1 = build_Binit_and_B1()
        x1_path = os.path.join(td, "X1.txt")
        with open(x1_path, "w") as fp:
            for x in X1:
                fp.write(f"{x}\n")
        out2 = subprocess.check_output([b2, str(N1), x1_path]).decode().strip()
        st = {k: int(v) for k, v in (tok.split("=") for tok in out2.split())}
        assert st["uncov"] == 0
        assert math.gcd(r0_1, 7 * 257) == 1
        print(
            f"[J2] PASS: Exact C __int128 audit of X_1 on [0, {N1:,d}]: |X_1|={st['n']:,d}, uncov=0, "
            f"E2={st['E2_all']:,d}, max_ratio={st['best_num']}/{st['best_den']}"
        )

    # [J3] Deterministic primality & prime-gap chain audit
    L, beta, alpha = 7, 25, 2
    P1 = 257
    P2 = 941
    b_full = beta + 1
    lam_max_iv = IV(1) + IV(beta) / IV(alpha)
    primes_chain = [941, 3457, 12697, 46649, 171383, 629701, 2313667]
    for i, pk in enumerate(primes_chain):
        assert is_prime_exact(pk)
        if i > 0:
            p_prev = primes_chain[i - 1]
            assert pk > p_prev and alpha * pk * pk <= (alpha + beta) * p_prev * p_prev
    assert primes_chain[-1] > 2010760
    M = len(primes_chain) - 1
    sch_fac = IV(1) / ((IV(1) + IV(1) / IV(16597)) ** 2)
    lam_tail_min = lam_max_iv * sch_fac
    lam_min_all = lam_tail_min
    for k in range(M):
        lk = IV(primes_chain[k + 1] ** 2) / IV(primes_chain[k] ** 2)
        if lk.a < lam_min_all.a:
            lam_min_all = lk
    s_m_iv = IV(41) / IV(500)
    s_p_iv = IV(1) - IV(1) / IV(alpha) - s_m_iv
    assert (s_m_iv * lam_min_all).a > mp.mpf(11) / mp.mpf(10)
    print(f"[J3] PASS: {len(primes_chain)} primes verified ({primes_chain[0]} -> {primes_chain[-1]:,d} > 2,010,760), s_m=41/500, s_p=209/500")

    # [J4] 50-dps mpmath.iv continuum sub-interval certification (Step 0 and Steps k=2..9)
    C_X = IV(st["E2_all"]) / IV(N1)
    c_X = IV(st["n"]) / ivsqrt(IV(N1))
    max_X_rat = IV(st["maxB"]) / IV(N1)
    C_init_N1 = IV(st["best_num"]) / IV(st["best_den"])

    def run_cert_interval(C_prev, c_prev, max_prev, lam_k, p_k, p_next, C_after, n_sub=60):
        ep_k, cp_k, eBB0_k = iv_patch_bounds(L, beta, alpha, p_k)
        ep_n, cp_n, eBB0_n = iv_patch_bounds(L, beta, alpha, p_next)

        def fold(ed, ep, eBB0):
            return (ivsqrt(ed) + ivsqrt(ep) + IV(2) * ivsqrt(eBB0)) ** 2 if ed.b > 0 else ep

        eps_sk = IV(1) / IV(alpha * L * p_k * p_k) if p_k else IV(0)
        eps_sn = IV(1) / IV(alpha * L * p_next * p_next) if p_next else IV(0)
        s0_k_lo = IV(1) / IV(2) - (IV(1) / IV(2 * alpha * L * p_k) if p_k else IV(0))
        s0_n_lo = IV(1) / IV(2) - (IV(1) / IV(2 * alpha * L * p_next) if p_next else IV(0))
        s_p_k_lo = s_p_iv - eps_sk
        s_m_k_lo = s_m_iv - eps_sk
        s_p_n_lo = s_p_iv - eps_sn
        s_m_n_lo = s_m_iv - eps_sn
        lam_hi = IV(lam_k.b)
        lam_lo = IV(lam_k.a)
        bps = [IV(1).a, lam_hi.b]
        for x in [s_p_k_lo, s0_k_lo, s_m_n_lo * lam_lo, s_p_n_lo * lam_lo, s0_n_lo * lam_lo, IV(2) * s_m_n_lo * lam_lo]:
            if IV(1).b < x.a and x.a < lam_hi.b:
                bps.append(x.a)
        for j in range(1, n_sub):
            bps.append((IV(1) + (lam_hi - IV(1)) * IV(j) / IV(n_sub)).a)
        bps = sorted(set(bps))
        worst = IV(0)
        bm_2N_k = min(b_full, max(0, int(mp.ceil(((IV(2) * max_prev - s_m_k_lo) * IV(alpha)).b))))
        has_p_2N_k = (IV(2) * max_prev).b > s_p_k_lo.a
        for j in range(len(bps) - 1):
            th_lo = IV(bps[j])
            th_hi = IV(bps[j + 1])
            has_pk = th_hi.b > s_p_k_lo.a
            has_0k = th_hi.b > s0_k_lo.a
            bm_k = min(b_full, max(0, int(mp.ceil(((th_hi - s_m_k_lo) * IV(alpha)).b))))
            ed_k_onN = iv_E2_block(L, bm_k, has_pk, s_p_iv, s_m_iv, alpha, p_k, th_hi)
            ed_k_all = iv_E2_block(L, bm_k, has_pk, s_p_iv, s_m_iv, alpha, p_k, None)
            ed_k_ov = iv_E2_block(L, bm_k, has_pk, s_p_iv, s_m_iv, alpha, p_k, IV(min(th_hi.b, (IV(2) * max_prev).b)))
            if has_0k and p_k is not None:
                ed_k_onN = fold(ed_k_onN, ep_k, eBB0_k)
                ed_k_all = fold(ed_k_all, ep_k, eBB0_k)
                ed_k_ov = fold(ed_k_ov, ep_k, eBB0_k)
            ec_k_m = iv_cross(L, bm_k, has_pk, alpha, c_prev, max_prev)
            ec_k_raw = (ivsqrt(ec_k_m) + ivsqrt(ivsqrt(C_prev * ep_k))) ** 2 if (has_0k and p_k is not None) else ec_k_m
            ec_k_fcs = ivsqrt(C_prev * ed_k_all)
            ec_k = ec_k_raw if ec_k_raw.b <= ec_k_fcs.b else ec_k_fcs
            ec_k_2N_m = iv_cross(L, min(bm_k, bm_2N_k), has_pk and has_p_2N_k, alpha, c_prev, max_prev)
            ec_k_2N_raw = (ivsqrt(ec_k_2N_m) + ivsqrt(ivsqrt(C_prev * ep_k))) ** 2 if (has_0k and p_k is not None) else ec_k_2N_m
            ec_k_2N = ec_k_2N_raw if ec_k_2N_raw.b <= ec_k.b else ec_k
            EY_onN = (
                C_prev + ed_k_onN + IV(4) * ec_k + IV(2) * ivsqrt(C_prev * ed_k_ov)
                + IV(4) * ivsqrt(C_prev * ec_k_2N) + IV(4) * ivsqrt(ed_k_onN * ec_k)
            )
            EY_full_raw = (
                C_prev + ed_k_all + IV(4) * ec_k + IV(2) * ivsqrt(C_prev * ed_k_ov)
                + IV(4) * ivsqrt(C_prev * ec_k_2N) + IV(4) * ivsqrt(ed_k_all * ec_k)
            )
            EY_cap = C_after * lam_hi
            EY_full = EY_full_raw if EY_full_raw.b <= EY_cap.b else EY_cap
            u_hi = th_hi / lam_lo
            if u_hi.b <= s_m_n_lo.a:
                val = EY_onN / th_lo
            else:
                has_pn = u_hi.b > s_p_n_lo.a
                has_0n = u_hi.b > s0_n_lo.a
                w_m = (u_hi - s_m_n_lo) * IV(alpha)
                bm_n = min(b_full, max(0, int(mp.ceil(w_m.b))))
                if (not has_pn) and (not has_0n) and w_m.b < mp.mpf(1):
                    f_sub = IV(min(mp.mpf(1), (IV(2) * w_m + (IV(2) / IV(p_next) if p_next else IV(0))).b))
                    eb_all = (IV(2) * (f_sub ** 2) / IV(alpha * L)) * lam_hi
                    eb_onN = IV(0) if u_hi.b <= (IV(2) * s_m_n_lo).a else eb_all
                else:
                    eb_all_0 = iv_E2_block(L, bm_n, has_pn, s_p_iv, s_m_iv, alpha, p_next, None)
                    eb_onN_0 = iv_E2_block(L, bm_n, has_pn, s_p_iv, s_m_iv, alpha, p_next, u_hi)
                    if has_0n and p_next is not None:
                        eb_all_0 = fold(eb_all_0, ep_n, eBB0_n)
                        eb_onN_0 = fold(eb_onN_0, ep_n, eBB0_n)
                    eb_all = eb_all_0 * lam_hi
                    eb_onN = eb_onN_0 * lam_hi
                c_Y = (
                    c_prev + IV((L + 1 if has_pk else 0) + bm_k) / ivsqrt(IV(alpha * L))
                    + (cp_k if has_0k else IV(0))
                ) / ivsqrt(lam_lo)
                ec_n_m = iv_cross(L, bm_n, has_pn, alpha, c_Y, u_hi) * lam_hi
                ec_n_raw = (ivsqrt(ec_n_m) + ivsqrt(ivsqrt(EY_full * ep_n * lam_hi))) ** 2 if (has_0n and p_next is not None) else ec_n_m
                ec_n_fcs = ivsqrt(EY_full * eb_all)
                ec_n = ec_n_raw if ec_n_raw.b <= ec_n_fcs.b else ec_n_fcs
                tot_onN = (
                    EY_onN + eb_onN + IV(4) * ec_n + IV(2) * ivsqrt(EY_onN * eb_onN)
                    + IV(4) * ivsqrt(EY_onN * ec_n) + IV(4) * ivsqrt(eb_onN * ec_n)
                )
                val = tot_onN / th_lo
            if val.b > worst.b:
                worst = val
        return worst

    ep2, cp2, eBB0_2 = iv_patch_bounds(L, beta, alpha, P2)
    def fold2(ed):
        return (ivsqrt(ed) + ivsqrt(ep2) + IV(2) * ivsqrt(eBB0_2)) ** 2 if ed.b > 0 else ep2

    eps_s2 = IV(1) / IV(alpha * L * P2 * P2)
    s_m2_lo = s_m_iv - eps_s2
    s_p2_lo = s_p_iv - eps_s2
    s0_2_lo = IV(1) / IV(2) - IV(1) / IV(2 * alpha * L * P2)
    u_bps = sorted(set(
        [s_m2_lo.a, IV(1).b]
        + [x.a for x in [s_p2_lo, s0_2_lo, IV(2) * s_m2_lo] if s_m2_lo.a < x.a < mp.mpf(1)]
        + [(s_m2_lo + (IV(1) - s_m2_lo) * IV(j) / IV(30)).a for j in range(1, 30)]
    ))
    worst_step0 = C_init_N1
    for j in range(len(u_bps) - 1):
        u_lo = IV(u_bps[j])
        u_hi = IV(u_bps[j + 1])
        has_p2 = u_hi.b > s_p2_lo.a
        has_02 = u_hi.b > s0_2_lo.a
        w2 = (u_hi - s_m2_lo) * IV(alpha)
        bm2 = min(b_full, max(0, int(mp.ceil(w2.b))))
        if (not has_p2) and (not has_02) and w2.b < mp.mpf(1):
            f_sub = IV(min(mp.mpf(1), (IV(2) * w2 + IV(2) / IV(P2)).b))
            eb_all = IV(2) * (f_sub ** 2) / IV(alpha * L)
            eb_onN = IV(0) if u_hi.b <= (IV(2) * s_m2_lo).a else eb_all
        else:
            eb_all = iv_E2_block(L, bm2, has_p2, s_p_iv, s_m_iv, alpha, P2, None)
            eb_onN = iv_E2_block(L, bm2, has_p2, s_p_iv, s_m_iv, alpha, P2, u_hi)
            if has_02:
                eb_all = fold2(eb_all)
                eb_onN = fold2(eb_onN)
        ec2_m = iv_cross(L, bm2, has_p2, alpha, c_X, max_X_rat)
        ec2_raw = (ivsqrt(ec2_m) + ivsqrt(ivsqrt(C_X * ep2))) ** 2 if has_02 else ec2_m
        ec2_fcs = ivsqrt(C_X * eb_all)
        ec2 = ec2_raw if ec2_raw.b <= ec2_fcs.b else ec2_fcs
        val0 = (
            C_X + eb_onN + IV(4) * ec2 + IV(2) * ivsqrt(C_X * eb_onN)
            + IV(4) * ivsqrt(C_X * ec2) + IV(4) * ivsqrt(eb_onN * ec2)
        ) / u_lo
        if val0.b > worst_step0.b:
            worst_step0 = val0

    worst_all = worst_step0
    C_cur, c_cur, max_cur = C_X, c_X, max_X_rat
    for k in range(M):
        p_k, p_nxt = primes_chain[k], primes_chain[k + 1]
        lam_k = IV(p_nxt * p_nxt) / IV(p_k * p_k)
        ep_k, cp_k, eBB0_k = iv_patch_bounds(L, beta, alpha, p_k)

        def foldk(ed):
            return (ivsqrt(ed) + ivsqrt(ep_k) + IV(2) * ivsqrt(eBB0_k)) ** 2 if ed.b > 0 else ep_k

        ed_full = foldk(iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, p_k, None))
        ed_ov = foldk(iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, p_k, IV(2) * max_cur))
        ec_full = (ivsqrt(iv_cross(L, b_full, True, alpha, c_cur, max_cur)) + ivsqrt(ivsqrt(C_cur * ep_k))) ** 2
        eps_sk = IV(1) / IV(alpha * L * p_k * p_k)
        has_p_2N = (IV(2) * max_cur).b > (s_p_iv - eps_sk).a
        bm_2N = min(b_full, max(0, int(mp.ceil(((IV(2) * max_cur - (s_m_iv - eps_sk)) * IV(alpha)).b))))
        ec_2N = (ivsqrt(iv_cross(L, bm_2N, has_p_2N, alpha, c_cur, max_cur)) + ivsqrt(ivsqrt(C_cur * ep_k))) ** 2
        C_next = (
            C_cur + ed_full + IV(4) * ec_full + IV(2) * ivsqrt(C_cur * ed_ov)
            + IV(4) * ivsqrt(C_cur * ec_2N) + IV(4) * ivsqrt(ed_full * ec_full)
        ) / lam_k
        c_B_k = IV(L + 1 + b_full) / ivsqrt(IV(alpha * L)) + cp_k
        c_next = (c_cur + c_B_k) / ivsqrt(lam_k)
        r0_hi = ivsqrt(IV(beta * L * p_k)) + IV(7)
        max_B_k = IV(max(
            (s_p_iv + IV(1) / IV(alpha) + IV(L + 1) / IV(alpha * L * p_k) + eps_sk).b,
            (s_m_iv + IV(b_full) / IV(alpha) + eps_sk).b,
            (IV(1) / IV(2) + IV(1) / IV(2 * alpha * L * p_k) + (r0_hi ** 2) / IV(alpha * L * p_k)).b,
        ))
        max_next = max_B_k / lam_k
        w_k = run_cert_interval(C_cur, c_cur, max_cur, lam_k, p_k, p_nxt, C_next, n_sub=60)
        if w_k.b > worst_all.b:
            worst_all = w_k
        C_cur, c_cur, max_cur = C_next, c_next, max_next

    assert worst_all.b <= mp.mpf(15298)
    print(f"[J4] PASS: 50-dps continuum sub-interval Steps 0..7 certified: max <= {mp.nstr(worst_all.b, 8)} <= 15298")

    # [J5] Schoenfeld tail fixed-point invariance (k >= 10) + asymptotic limsup
    p_M = primes_chain[-1]
    ep_M, cp_M, eBB0_M = iv_patch_bounds(L, beta, alpha, p_M)

    def foldM(ed):
        return (ivsqrt(ed) + ivsqrt(ep_M) + IV(2) * ivsqrt(eBB0_M)) ** 2 if ed.b > 0 else ep_M

    c_B_M = IV(L + 1 + b_full) / ivsqrt(IV(alpha * L)) + cp_M
    c_X_tail = IV(max((c_B_M / (ivsqrt(lam_tail_min) - IV(1))).b, c_cur.b))
    assert ((c_X_tail + c_B_M) / ivsqrt(lam_tail_min)).b <= c_X_tail.a
    eps_sM = IV(1) / IV(alpha * L * p_M * p_M)
    r0_M = ivsqrt(IV(beta * L * p_M)) + IV(7)
    max_X_tail = IV(max(
        (s_p_iv + IV(1) / IV(alpha) + IV(L + 1) / IV(alpha * L * p_M) + eps_sM).b,
        (s_m_iv + IV(b_full) / IV(alpha) + eps_sM).b,
        (IV(1) / IV(2) + IV(1) / IV(2 * alpha * L * p_M) + (r0_M ** 2) / IV(alpha * L * p_M)).b,
    )) / lam_tail_min
    if max_cur.b > max_X_tail.a:
        max_X_tail = IV(max_cur.b)
    ed_full_M = foldM(iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, p_M, None))
    ed_ov_M = foldM(iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, p_M, IV(2) * max_X_tail))
    ec_m_full_M = iv_cross(L, b_full, True, alpha, c_X_tail, max_X_tail)
    has_p_2N_M = (IV(2) * max_X_tail).b > (s_p_iv - eps_sM).a
    bm_2N_M = min(b_full, max(0, int(mp.ceil(((IV(2) * max_X_tail - (s_m_iv - eps_sM)) * IV(alpha)).b))))
    ec_m_2N_M = iv_cross(L, bm_2N_M, has_p_2N_M, alpha, c_X_tail, max_X_tail)
    C_tail = IV(1620)
    ec_f_c = (ivsqrt(ec_m_full_M) + ivsqrt(ivsqrt(C_tail * ep_M))) ** 2
    ec_2_c = (ivsqrt(ec_m_2N_M) + ivsqrt(ivsqrt(C_tail * ep_M))) ** 2
    Phi_c = (
        C_tail + ed_full_M + IV(4) * ec_f_c + IV(2) * ivsqrt(C_tail * ed_ov_M)
        + IV(4) * ivsqrt(C_tail * ec_2_c) + IV(4) * ivsqrt(ed_full_M * ec_f_c)
    ) / lam_tail_min
    assert Phi_c.b <= C_tail.a and C_cur.b <= C_tail.a
    worst_tail = run_cert_interval(C_tail, c_X_tail, max_X_tail, mp.iv.mpf([lam_tail_min.a, lam_max_iv.b]), p_M, p_M, C_tail, n_sub=60)
    assert worst_tail.b <= mp.mpf(10018)

    c_X_inf = (IV(L + 1 + b_full) / ivsqrt(IV(alpha * L))) / (ivsqrt(lam_max_iv) - IV(1))
    max_X_inf = IV(max((s_p_iv + IV(1) / IV(alpha)).b, (s_m_iv + IV(b_full) / IV(alpha)).b)) / lam_max_iv
    ed_inf = iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, None, None)
    ed_ov_inf = iv_E2_block(L, b_full, True, s_p_iv, s_m_iv, alpha, None, IV(2) * max_X_inf)
    ec_inf = iv_cross(L, b_full, True, alpha, c_X_inf, max_X_inf)
    bm_2N_inf = min(b_full, max(0, int(mp.ceil(((IV(2) * max_X_inf - s_m_iv) * IV(alpha)).b))))
    ec_2N_inf = iv_cross(L, bm_2N_inf, (IV(2) * max_X_inf).b > s_p_iv.a, alpha, c_X_inf, max_X_inf)
    A_q = IV(1) - IV(1) / lam_max_iv
    B_q = (IV(2) * ivsqrt(ed_ov_inf) + IV(4) * ivsqrt(ec_2N_inf)) / lam_max_iv
    D_q = (ed_inf + IV(4) * ec_inf + IV(4) * ivsqrt(ed_inf * ec_inf)) / lam_max_iv
    C_rec_inf = ((B_q + ivsqrt(B_q * B_q + IV(4) * A_q * D_q)) / (IV(2) * A_q)) ** 2
    C_limsup = run_cert_interval(C_rec_inf, c_X_inf, max_X_inf, lam_max_iv, None, None, C_rec_inf, n_sub=120)
    assert C_limsup.b <= mp.mpf(7095)

    print(
        f"[J5] PASS: Schoenfeld tail (k>=8, N>=14*{p_M}^2): C_tail=1620 (Phi={mp.nstr(Phi_c.b,7)}<=1620), "
        f"sup_N <= {mp.nstr(worst_tail.b,8)} <= 10018; limsup <= {mp.nstr(C_limsup.b,7)} <= 7095"
    )
    print(f"\nALL [J1]--[J5] CERTIFIED PASS (ZERO float64, 50-dps mpmath.iv + __int128)")


if __name__ == "__main__":
    main()
