#!/usr/bin/env python3
"""
Independent Zero-Float64 Verifier (50-dps mpmath.iv + exact modular arithmetic)
for the entropy-sharpened lower bound refining Theorem thm:reciprocal_trace_Q1
in Erdos28/papers/paper5/paper5.tex.

Using x_j = alpha_j / mu(w) > 0, sum x_j = D, prod x_j = p^{E_p} / mu(w)^D,
and the elementary inequality 1/x >= 1 - ln(x) (for all x > 0), we obtain:

    Tr_{K_0^+/Q}(beta) >= (p^2 / mu(w)) * (D + D*ln(mu(w)) - E_p*ln(p)),

strictly improving the Jensen lower bound D*p^2 / mu(w) whenever D*ln(mu(w)) > E_p*ln(p).
(The exact two-point minimum min_{1<=k<=D-1} p^{2s}(k/a_k^s + (D-k)/b_k^s) is even sharper.)

Certifies at s = 1 alone (with 50-dps mpmath.iv), reporting both the
closed-form entropy lower bound and the exact two-point Lagrange-Descartes
minimum min_{1<=k<=D-1} p^2*(k/a_k + (D-k)/b_k):
  - (1801, 73):  d=3, r=173, D=300 -> 12/12 eliminated (entropy alone; raises threshold to r >= 174)
  - (1741, 59):  d=4, r=111, D=435 -> 20/20 eliminated at s=1 alone (entropy alone; previously needed s=2)
  - (1877, 137): d=4, r=176, D=469 -> 16/20 (entropy) / 18/20 (two-point min) eliminated, leaving [897, 980]
"""

import sys
import time
import mpmath as mp

mp.mp.dps = 50
mp.iv.dps = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def mult_order(p: int, m: int) -> int:
    o, x = 1, p % m
    while x != 1:
        x = (x * p) % m
        o += 1
    return o


def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def solve_ab_iv(D: int, k: int, mu_iv, log_pEp_iv):
    """Rigorous 50-dps enclosure of the unique (a_k, b_k) with 0 < a_k <= mu <= b_k."""
    k_iv = mp.iv.mpf(k)
    Dk_iv = mp.iv.mpf(D - k)
    D_iv = mp.iv.mpf(D)
    S_iv = D_iv * mu_iv

    def f_iv(b_val):
        a_val = (S_iv - Dk_iv * b_val) / k_iv
        return k_iv * mp.iv.log(a_val) + Dk_iv * mp.iv.log(b_val) - log_pEp_iv

    # Ensure delta0 = D*ln(mu) - E_p*ln(p) > 0 (if == 0, unique solution is a_k = b_k = mu).
    f_mu_iv = f_iv(mu_iv)
    if iv_lo(f_mu_iv) <= 0 and iv_hi(f_mu_iv) >= 0:
        return mu_iv, mu_iv
    assert iv_lo(f_mu_iv) > 0, "Expected AM-GM gap D*ln(mu) > E_p*ln(p)"

    b_lo = iv_lo(mu_iv)
    # Verify left endpoint strictly positive in mp.iv (may need slight nudge left? No, mu_iv already wraps mu;
    # use a rigorous point inside (0, mu] where f > 0 via iv_hi(mu_iv) or iv_lo(mu_iv)).
    # For b_lo = iv_lo(mu_iv), a(b_lo) >= mu, and f is strictly decreasing on (mu, S/(D-k)),
    # while on [S/D, mu] f increases to f(mu) > 0; check iv_lo(f_iv(b_lo)) > 0 directly.
    assert iv_lo(f_iv(mp.iv.mpf(b_lo))) > 0

    hi = iv_hi(S_iv / Dk_iv)
    step = (hi - b_lo) / 2
    b_hi = hi - step
    while True:
        a_iv_t = (S_iv - Dk_iv * mp.iv.mpf(b_hi)) / k_iv
        if iv_lo(a_iv_t) > 0:
            f_hi_iv = f_iv(mp.iv.mpf(b_hi))
            if iv_hi(f_hi_iv) < 0:
                break
        step /= 2
        b_hi = hi - step
    assert iv_hi(f_iv(mp.iv.mpf(b_hi))) < 0

    for _ in range(140):
        mid = (b_lo + b_hi) / 2
        a_iv_m = (S_iv - Dk_iv * mp.iv.mpf(mid)) / k_iv
        if iv_lo(a_iv_m) <= 0:
            b_hi = mid
            continue
        f_mid = f_iv(mp.iv.mpf(mid))
        if iv_lo(f_mid) > 0:
            b_lo = mid
        elif iv_hi(f_mid) < 0:
            b_hi = mid
        else:
            break

    # Rigorously certify bracket endpoints in mp.iv so the unique root lies in [b_lo, b_hi].
    assert iv_lo(f_iv(mp.iv.mpf(b_lo))) > 0
    assert iv_hi(f_iv(mp.iv.mpf(b_hi))) < 0

    b_enc = mp.iv.mpf([b_lo, b_hi])
    a_enc = (S_iv - Dk_iv * b_enc) / k_iv
    assert iv_lo(a_enc) > 0 and iv_hi(a_enc) <= iv_hi(mu_iv) + mp.mpf("1e-40")
    assert iv_lo(b_enc) >= iv_lo(mu_iv) - mp.mpf("1e-40")
    return a_enc, b_enc


def surviving_weights(m: int, p: int, d: int, r: int):
    e = (m - 1) // d
    n = (m - 1) // 2
    lhs_norm = p ** (m - 1 - d * r)
    target_w = pow(p, e - r, m)
    allowed = {target_w} if d % 2 == 1 else {target_w, (m - target_w) % m}
    ws = []
    for w in range(1, m):
        if ((m * w - w * w) ** n) < ((m - 1) ** n) * lhs_norm:
            continue
        if w % d not in (0, 1):
            continue
        if pow(w, e, m) not in allowed:
            continue
        ws.append(w)
    return ws


def trace_s1_enclosure_iv(m: int, p: int, d: int, r: int, w: int):
    """
    Returns (lb_entropy_lo, lb_2pt_lo, ub_hi) enclosing Tr(beta) via:
      - entropy lower bound: (p^2/mu) * (D + D*ln(mu) - E_p*ln(p)) (from 1/x >= 1 - ln x)
      - exact two-point minimum: min_{1<=k<=D-1} p^2 * (k/a_k + (D-k)/b_k)
      - exact two-point maximum: max_{1<=k<=D-1} p^2 * (k/a_k + (D-k)/b_k)
    """
    e = (m - 1) // d
    D = e if d % 2 == 0 else e // 2
    Ep = 2 * (e - r) if d % 2 == 0 else (e - r)
    mu_iv = mp.iv.mpf(m * w - w * w) / mp.iv.mpf(m - 1)
    log_pEp_iv = mp.iv.mpf(Ep) * mp.iv.log(mp.iv.mpf(p))
    p2_iv = mp.iv.mpf(p * p)
    D_iv = mp.iv.mpf(D)

    delta0_iv = D_iv * mp.iv.log(mu_iv) - log_pEp_iv
    lb_jensen_iv = D_iv * p2_iv / mu_iv
    lb_entropy_iv = p2_iv * (D_iv + delta0_iv) / mu_iv
    lb_ent_lo = iv_lo(lb_entropy_iv) if iv_lo(lb_entropy_iv) > iv_lo(lb_jensen_iv) else iv_lo(lb_jensen_iv)

    ub_hi = iv_hi(lb_jensen_iv)
    lb_2pt_lo = None
    for k in range(1, D):
        a_k, b_k = solve_ab_iv(D, k, mu_iv, log_pEp_iv)
        val_iv = p2_iv * (mp.iv.mpf(k) / a_k + mp.iv.mpf(D - k) / b_k)
        vl = iv_lo(val_iv)
        vh = iv_hi(val_iv)
        if lb_2pt_lo is None or vl < lb_2pt_lo:
            lb_2pt_lo = vl
        if vh > ub_hi:
            ub_hi = vh
    # Note: the global min of sum alpha_j^{-1} over the compact set occurs at a 2-point point
    # (or at the unique uniform point alpha_j = mu when E_p*ln(p) = D*ln(mu), ruled out if delta0 > 0).
    assert lb_2pt_lo is not None
    if iv_lo(delta0_iv) <= 0:
        lb_2pt_lo = min(lb_2pt_lo, iv_lo(lb_jensen_iv))
    return lb_ent_lo, lb_2pt_lo, ub_hi


def residue_eliminated(lb_lo, ub_hi, m: int, req_mod: int) -> bool:
    lo_int = int(mp.ceil(lb_lo))
    hi_int = int(mp.floor(ub_hi))
    if lo_int > hi_int:
        return True
    first = lo_int + ((req_mod - lo_int) % m)
    return first > hi_int


def check_pair(m: int, p: int, r: int, expected_total: int, expected_ent: int, expected_2pt: int, expected_alive=None):
    assert is_prime(m) and is_prime(p) and m >= 107 and 4 * p <= m + 1
    d = mult_order(p, m)
    e = (m - 1) // d
    D = e if d % 2 == 0 else e // 2
    n = (m - 1) // 2
    # Confirm r is the exact minimal orbit-graph threshold k:
    assert (4 ** n) * (p ** (m - 1 - d * (r - 1))) > (m + 1) ** n
    assert (4 ** n) * (p ** (m - 1 - d * r)) <= (m + 1) ** n
    # Confirm Q = 1 hypothesis strictly: ((m+1)/4)^n < (m+1) * p^{m-1-dr}
    assert ((m + 1) ** n) < (m + 1) * (4 ** n) * (p ** (m - 1 - d * r))
    # Confirm Vosper and Jacobi fail at r
    assert r <= (m - d) // (2 * d)
    lhs_j = r * (m + 1) - 2 * e
    rhs_j = (e - r) * (e - 2)
    assert lhs_j <= 0 or lhs_j * lhs_j <= m * rhs_j * rhs_j

    ws = surviving_weights(m, p, d, r)
    assert len(ws) == expected_total, (m, p, len(ws), expected_total)

    cache = {}
    killed_ent = 0
    killed_2pt = 0
    alive = []
    for w in ws:
        wm = min(w, m - w)
        if wm not in cache:
            cache[wm] = trace_s1_enclosure_iv(m, p, d, r, w)
        lb_ent_lo, lb_2pt_lo, ub_hi = cache[wm]
        req = (D * pow(p, 2, m) * pow(w, -2, m)) % m
        if residue_eliminated(lb_ent_lo, ub_hi, m, req):
            killed_ent += 1
        if residue_eliminated(lb_2pt_lo, ub_hi, m, req):
            killed_2pt += 1
        else:
            alive.append(w)
    assert killed_ent == expected_ent, (m, p, killed_ent, expected_ent)
    assert killed_2pt == expected_2pt, (m, p, killed_2pt, expected_2pt, alive)
    if expected_alive is not None:
        assert alive == expected_alive, (m, p, alive, expected_alive)
    print(
        f"[RT2] PASS ({m}, {p}) d={d}, r={r}, D={D}: "
        f"{killed_ent}/{len(ws)} (entropy) and {killed_2pt}/{len(ws)} (2-pt min) eliminated at s=1"
        + (f", alive={alive}" if alive else " [FULL THRESHOLD ELIMINATED]")
    )


def main() -> int:
    t0 = time.perf_counter()
    print("[RT2] Verifying entropy and two-point s=1 lower bounds in thm:reciprocal_trace_Q1 (50-dps mpmath.iv, ZERO float64)...")
    check_pair(1801, 73, 173, expected_total=12, expected_ent=12, expected_2pt=12, expected_alive=[])
    check_pair(1741, 59, 111, expected_total=20, expected_ent=20, expected_2pt=20, expected_alive=[])
    check_pair(1877, 137, 176, expected_total=20, expected_ent=16, expected_2pt=18, expected_alive=[897, 980])
    print(f"ALL [RT2] CERTIFIED PASS in {time.perf_counter() - t0:.2f} s (zero float64).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
