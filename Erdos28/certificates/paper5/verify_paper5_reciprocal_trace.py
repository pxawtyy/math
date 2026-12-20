#!/usr/bin/env python3
"""
Independent Zero-Float64 Verifier (50-dps mpmath.iv + exact modular arithmetic)
for Theorem thm:reciprocal_trace_Q1 of Erdos28/papers/paper5/paper5.tex.

Certifies that at the Q = 1 threshold r = k, EVERY surviving H-invariant weight w
is eliminated by the reciprocal-trace obstruction on K_0^+ = Q(zeta_m)^{+/- H}:
  - (307, 17):  d=3, r=24, D=51  -> 6/6  weights eliminated (s=1)
  - (631, 43):  d=3, r=69, D=105 -> 18/18 weights eliminated (s=1)
  - (1657, 71): d=6, r=81, D=276 -> 16/16 weights eliminated (s=1)
  - (1741, 59): d=4, r=111, D=435 -> 20/20 weights eliminated (s in {1, 2})
"""

import math
import time
import mpmath as mp

mp.mp.dps = 50
mp.iv.dps = 50


def mult_order(p, m):
    o, x = 1, p % m
    while x != 1:
        x = (x * p) % m
        o += 1
    return o


def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def solve_ab_iv(D, k, mu_iv, log_pEp_iv):
    """
    Rigorous enclosure of the unique (a_k, b_k) with 0 < a_k <= mu <= b_k satisfying:
        k*a + (D-k)*b = D*mu   and   k*ln(a) + (D-k)*ln(b) = log_pEp.
    Parametrize by b in [mu, D*mu/(D-k)), so a(b) = (D*mu - (D-k)*b)/k is strictly decreasing,
    and f(b) = k*ln(a(b)) + (D-k)*ln(b) - log_pEp is strictly decreasing on (mu, D*mu/(D-k))!
    Wait: check f'(b) = -(D-k)/a + (D-k)/b = (D-k)(a-b)/(ab) < 0 for b > a!
    So bisection with 50-dps interval arithmetic gives a guaranteed rigorous enclosure of (a_k, b_k).
    """
    k_iv = mp.iv.mpf(k)
    Dk_iv = mp.iv.mpf(D - k)
    D_iv = mp.iv.mpf(D)
    S_iv = D_iv * mu_iv

    # If f(mu) < 0, no solution (impossible since D*ln(mu) >= log_pEp by AM-GM).
    lo = iv_lo(mu_iv)
    hi = iv_hi(S_iv / Dk_iv)
    # Find valid right endpoint with f(b) < 0 using mp.mpf
    # f(b) -> -inf as b -> (S/(D-k))^-
    # Shrink slightly from right boundary in a safe loop
    step = (hi - lo) / 2
    b_hi = hi - step
    while True:
        a_test = (iv_hi(S_iv) - (D - k) * b_hi) / k
        if a_test > 0:
            f_hi = k * mp.log(a_test) + (D - k) * mp.log(b_hi) - iv_lo(log_pEp_iv)
            if f_hi < 0:
                break
        step /= 2
        b_hi = hi - step

    b_lo = lo
    # Bisection for 140 iterations -> width < 2^-140 ~ 1e-42
    for _ in range(140):
        mid = (b_lo + b_hi) / 2
        a_iv_m = (S_iv - Dk_iv * mp.iv.mpf(mid)) / k_iv
        if iv_lo(a_iv_m) <= 0:
            b_hi = mid
            continue
        f_mid = k_iv * mp.iv.log(a_iv_m) + Dk_iv * mp.iv.log(mp.iv.mpf(mid)) - log_pEp_iv
        if iv_lo(f_mid) > 0:
            b_lo = mid
        elif iv_hi(f_mid) < 0:
            b_hi = mid
        else:
            break

    b_enc = mp.iv.mpf([b_lo, b_hi])
    a_enc = (S_iv - Dk_iv * b_enc) / k_iv
    assert iv_lo(a_enc) > 0 and iv_hi(a_enc) <= iv_hi(mu_iv) + mp.mpf("1e-40")
    assert iv_lo(b_enc) >= iv_lo(mu_iv) - mp.mpf("1e-40")
    return a_enc, b_enc


def trace_enclosure_iv(m, p, d, r, w, s):
    e = (m - 1) // d
    D = e if d % 2 == 0 else e // 2
    Ep = 2 * (e - r) if d % 2 == 0 else (e - r)
    mu_iv = mp.iv.mpf(m * w - w * w) / mp.iv.mpf(m - 1)
    log_pEp_iv = mp.iv.mpf(Ep) * mp.iv.log(mp.iv.mpf(p))
    p2s_iv = mp.iv.mpf(p ** (2 * s))

    lb_iv = mp.iv.mpf(D) * p2s_iv / (mu_iv ** s)
    ub_hi = iv_hi(lb_iv)
    for k in range(1, D):
        a_k, b_k = solve_ab_iv(D, k, mu_iv, log_pEp_iv)
        val_iv = p2s_iv * (mp.iv.mpf(k) / (a_k ** s) + mp.iv.mpf(D - k) / (b_k ** s))
        vh = iv_hi(val_iv)
        if vh > ub_hi:
            ub_hi = vh
    return iv_lo(lb_iv), ub_hi


def residue_eliminated(lb_lo, ub_hi, m, req_mod):
    """True iff NO integer n with lb_lo <= n <= ub_hi satisfies n == req_mod (mod m)."""
    lo_int = int(mp.ceil(lb_lo))
    hi_int = int(mp.floor(ub_hi))
    if lo_int > hi_int:
        return True
    # Smallest integer >= lo_int congruent to req_mod mod m
    rem = (req_mod - lo_int) % m
    first = lo_int + rem
    return first > hi_int


def surviving_weights(m, p, d, r):
    """Enumerate ALL w in {1..m-1} passing Q=1 AM-GM lower bound, H-invariance mod d, and norm congruence."""
    e = (m - 1) // d
    n = (m - 1) // 2
    lhs_norm = p ** (m - 1 - d * r)
    ws = []
    # For Q = 1, prod_{i=1}^n |P(zeta_m^i)|^2 = p^{m-1-dr}.
    # By AM-GM on the n conjugates: mu(w)^n >= p^{m-1-dr}, where mu(w) = (mw - w^2)/(m-1).
    # For K_0 = Q(zeta_m)^H of degree e, N_{K_0/Q}(P(zeta_m)) = p^{e-r} => w^e == p^{e-r} (mod m).
    # Wait: by H-invariance, w == a_0 (mod d) so w % d in (0, 1).
    target_w = pow(p, e - r, m)
    allowed_norm_mods = {target_w} if d % 2 == 1 else {target_w, (m - target_w) % m}
    for w in range(1, m):
        # AM-GM lower bound from Q = 1: ((m*w - w^2)/(m-1))^n >= p^{m-1-dr}
        num = (m * w - w * w) ** n
        den = ((m - 1) ** n) * lhs_norm
        if num < den:
            continue
        # H-invariance: a_{pj} = a_j => every non-zero orbit mod m has size d, so w == a_0 (mod d)
        if w % d not in (0, 1):
            continue
        # Norm congruence mod m: w^e == +/- p^{e-r} (mod m) (always + when d odd since conjugate pairs multiply > 0)
        if pow(w, e, m) not in allowed_norm_mods:
            continue
        ws.append(w)
    return ws


def check_pair(m, p, r, max_s=2, expected_count=None):
    d = mult_order(p, m)
    e = (m - 1) // d
    D = e if d % 2 == 0 else e // 2
    ws = surviving_weights(m, p, d, r)
    if expected_count is not None:
        assert len(ws) == expected_count, f"({m},{p}): got {len(ws)} weights {ws}, expected {expected_count}"
    # Also check symmetric w <-> m - w pairing: we only need unique mu(w) values
    used_s = set()
    for w in ws:
        killed = False
        for s in range(1, max_s + 1):
            lb_lo, ub_hi = trace_enclosure_iv(m, p, d, r, w, s)
            req = (D * pow(p, 2 * s, m) * pow(w, -2 * s, m)) % m
            if residue_eliminated(lb_lo, ub_hi, m, req):
                used_s.add(s)
                killed = True
                if (m, p) == (307, 17) and w <= 154:
                    print(
                        f"    (307,17) w={w}/{m-w}: Tr(beta) in [{mp.nstr(lb_lo, 8)}, {mp.nstr(ub_hi, 8)}], "
                        f"req == {req} (mod {m}) [KILLED s={s}]"
                    )
                break
        assert killed, f"({m},{p}) r={r} w={w}: NOT eliminated for s <= {max_s}!"
    print(f"  PASS ({m}, {p}) d={d}, r={r}, D={D}: {len(ws)}/{len(ws)} weights eliminated (s in {sorted(used_s)})")


def main():
    t0 = time.time()
    print("[RT1] Verifying Theorem thm:reciprocal_trace_Q1 at 50-dps mpmath.iv (ZERO float64)...")
    # Quick exact check on (307, 17): confirm Q = 1 threshold holds strictly for r = 24
    assert ((307 + 1) // 4) ** 153 < (307 + 1) * (17 ** (306 - 3 * 24))
    check_pair(307, 17, 24, max_s=1, expected_count=6)
    check_pair(631, 43, 69, max_s=1, expected_count=18)
    check_pair(1657, 71, 81, max_s=1, expected_count=16)
    check_pair(1741, 59, 111, max_s=2, expected_count=20)
    print(f"\nALL [RT1] CERTIFIED PASS (ZERO float64, 50-dps mpmath.iv) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
