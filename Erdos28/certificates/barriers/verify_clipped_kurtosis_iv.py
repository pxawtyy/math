"""Verifier for the PD5--PD6 additions in barriers.tex
(Theorem thm:pd5_universal, Lemma lem:bessel_log_d3,
Proposition prop:pd6_sharp, Proposition prop:hankel_duality_clip).

Checks
  [C1] Bessel bound of prop:pd6_sharp(i): with
       t_crit = (sqrt(6)+sqrt(2))/4, the value
       v = inf_{c>0} exp(log I0(c) - c*t_crit) = exp(log I0(c*) - c*t_crit),
       where I1(c*)/I0(c*) = t_crit, is enclosed in mpmath.iv at 40 dps.
       NOTE: mpmath 1.3.0's iv.besseli is broken
       (AttributeError: MPIntervalContext has no attribute nint_distance),
       so I0 and I1 are evaluated here by their positive power series in
       iv arithmetic with an explicit geometric tail enclosure; this is
       still mpmath.iv at 40 dps and every quantity is an iv interval.
  [C2] Clipped-kurtosis model of prop:hankel_duality_clip(ii) over
       mu in [3,4], 0 <= V <= Vmax(mu) = 7 - mu - 12/mu, in mpmath.iv at
       40 dps.  Starting from the prescribed 40 mu-cells x 12 V-slices,
       the mu-grid is doubled (NV kept at 12) until the certified
       suprema (upper endpoints) of kappa4u, the normalized centered
       kappa4c, and the unnormalized centered m4-3*m2^2 are all < 0.
  [C3] Empirical A_185 clipped kurtosis from tab:witnesses, by direct
       DFT in mpmath.mp at 50 dps (diagnostic).  The tex numbers
       -0.8651 (uncentered) and -0.8502 (centered) are the UNNORMALIZED
       fourth cumulants E[g^4]-3(E[g^2])^2 and m4-3*m2^2, exactly as
       for the uncentered +0.2732 in rem:4w_inversion, and those two
       values are asserted to 2e-3.  The standardized (normalized)
       centered excess (m4-3*m2^2)/m2^2 is also computed and printed:
       it equals about -1.0745, i.e. it differs from -0.8502 because
       the tex uses the unnormalized cumulant convention (in the [C2]
       model m2 = 1, so the two conventions coincide there).  This
       definitional discrepancy is reported in the output, not hidden.
  [C4] The two composite examples of thm:pd5_universal(iii), in pure
       integers: (m=21, T={0,1,4,14,16}, A={0,1,2,7,14,15,20}) and
       (m=15, T'={0,5,7,10,11,13,14}, A={0,1,2,3,6}).

No float64 is used anywhere: iv quantities are built from int/str via
mpmath.iv.mpf, the [C3] diagnostic uses mpmath.mp.mpf/mp.mpc built from
int/str, and [C4] is pure int.  There is no float() call and no **0.5
on Python floats.

Run:  python Erdos28/certificates/barriers/verify_clipped_kurtosis_iv.py
"""
from mpmath import iv, mp

PASS = 0


def ok(msg):
    global PASS
    PASS += 1
    print("[PASS]", msg)


def pt(x):
    """Point interval [x, x] in iv from an ivmpf endpoint."""
    return iv.mpf([x, x])


# ===========================================================================
print("=" * 74)
print("[C1] Bessel infimum exp(log I0(c) - c*t_crit) in mpmath.iv, 40 dps")
print("=" * 74)
iv.dps = 40


def besseli01_iv(x):
    """(I0(x), I1(x)) for an iv interval x >= 0, by positive series.

    I0(x) = sum_k z^k/(k!)^2,  I1(x) = (x/2) * sum_k z^k/(k!(k+1)!),
    z = x^2/4.  All terms are >= 0 for x >= 0.  The tail after the last
    included term is enclosed geometrically: subsequent term ratios are
    <= r (decreasing in k), with r bounded by the next ratio computed
    in iv, so tail <= term * r/(1-r); an interval [0, tail_b] overestimate
    is added.
    """
    z = x * x / iv.mpf(4)
    half = iv.mpf("0.5").a
    tiny = iv.mpf("1e-48").a
    # I0
    term = iv.mpf(1)
    s0 = term
    k = 1
    while True:
        term = term * z / iv.mpf(k * k)
        s0 = s0 + term
        r_next = z / iv.mpf((k + 1) * (k + 1))
        if r_next.b < half and term.b < s0.b * tiny:
            r_up = pt(r_next.b)
            tail = term * r_up / (iv.mpf(1) - r_up)
            s0 = s0 + iv.mpf([iv.mpf(0).a, tail.b])
            break
        k += 1
        assert k < 10000
    # I1 (without the x/2 prefactor)
    term = iv.mpf(1)
    s1 = term
    k = 1
    while True:
        term = term * z / iv.mpf(k * (k + 1))
        s1 = s1 + term
        r_next = z / iv.mpf((k + 1) * (k + 2))
        if r_next.b < half and term.b < s1.b * tiny:
            r_up = pt(r_next.b)
            tail = term * r_up / (iv.mpf(1) - r_up)
            s1 = s1 + iv.mpf([iv.mpf(0).a, tail.b])
            break
        k += 1
        assert k < 10000
    return s0, (x / iv.mpf(2)) * s1


tcrit = (iv.sqrt(iv.mpf(6)) + iv.sqrt(iv.mpf(2))) / iv.mpf(4)


def ratio_minus_tcrit(c):
    i0, i1 = besseli01_iv(c)
    return i1 / i0 - tcrit


# Bisection for c* with I1(c*)/I0(c*) = t_crit on [1, 80].
# I1/I0 is strictly increasing (log I0 is strictly convex), f(1) < 0 < f(80).
lo = iv.mpf(1)
hi = iv.mpf(80)
assert ratio_minus_tcrit(lo).b < iv.mpf(0).a
assert ratio_minus_tcrit(hi).a > iv.mpf(0).a
for _ in range(90):
    mid = (lo + hi) / iv.mpf(2)
    if mid.a == lo.a or mid.b == hi.b:
        break
    fm = ratio_minus_tcrit(mid)
    if fm.b < iv.mpf(0).a:
        lo = mid
    elif fm.a > iv.mpf(0).a:
        hi = mid
    else:
        raise AssertionError("bisection sign undecided")
assert ratio_minus_tcrit(lo).b < iv.mpf(0).a
assert ratio_minus_tcrit(hi).a > iv.mpf(0).a
print("  t_crit =", tcrit)
print("  c* bracket = [", lo.a, ",", hi.b, "] width =", hi.b - lo.a)
c_iv = iv.mpf([lo.a, hi.b])
i0_iv, _i1_iv = besseli01_iv(c_iv)
# v = exp(log I0(c*) - c* t_crit); evaluating the iv expression over the
# whole bracket c_iv encloses the value at c* (dependency overestimate
# only shrinks with the bracket width, here ~6e-26).
v_iv = iv.exp(iv.log(i0_iv) - c_iv * tcrit)
print("  v enclosure =", v_iv)
print("  v width =", v_iv.b - v_iv.a)
assert v_iv.b < iv.mpf("0.173214816")
assert v_iv.a > iv.mpf("0.173214814")
sqrtv_iv = iv.sqrt(v_iv)
print("  sqrt(v) =", sqrtv_iv)
assert sqrtv_iv.b < iv.mpf("0.416190839")
assert sqrtv_iv.a > iv.mpf("0.416190838")
two_sqrtv = iv.mpf(2) * sqrtv_iv
print("  2*sqrt(v) =", two_sqrtv, "(< 1: beats the 2^m union bound,")
print("               since 2^m * v^N = (1/sqrt(v)) * (2*sqrt(v))^m -> 0)")
assert two_sqrtv.b < iv.mpf(1).a
ok("[C1] v in [0.173214814, 0.173214816] (enclosure printed above), "
   "sqrt(v) in [0.416190838, 0.416190839], 2*sqrt(v) < 1")

# ===========================================================================
print()
print("=" * 74)
print("[C2] Clipped kurtosis over (mu, V): mu in [3,4], 0 <= V <= 7-mu-12/mu")
print("=" * 74)
iv.dps = 40


def clip_iv(f):
    """Image of an iv interval under clip_2(x) = max(-2, min(2, x))."""
    neg2 = iv.mpf(-2).a
    pos2 = iv.mpf(2).a
    lo_c = min(max(f.a, neg2), pos2)
    hi_c = min(max(f.b, neg2), pos2)
    return iv.mpf([lo_c, hi_c])


def clipped_grid(NMU, NV):
    """Certified suprema (upper endpoints) of kappa4u, kappa4c, kappa4c_unnorm.

    kappa4u = sum_i q_i g_i^4 - 3 (sum_i q_i g_i^2)^2,
    kappa4c = (m4 - 3 m2^2)/m2^2 for the centered moments of g,
    kappa4c_unnorm = m4 - 3 m2^2 (same numerator, NOT divided by m2^2;
    the convention used for the numbers in prop:hankel_duality_clip(ii)),
    over all mu-cells x V-slices, all in iv arithmetic with the
    formulas of the spec.  Vmax_iv.lo is clamped at 0 first: the true
    Vmax(mu) = (mu-3)(4-mu)/mu >= 0 on [3,4], so intersecting the iv
    enclosure with [0, infinity) is still an enclosure.
    """
    sup_u = None
    sup_c = None
    sup_cu = None
    arg_u = None
    arg_c = None
    arg_cu = None
    eps_min_a = None
    zero_a = iv.mpf(0).a
    one = iv.mpf(1)
    for i in range(NMU):
        mu_lo = iv.mpf(3) + iv.mpf(i) / iv.mpf(NMU)
        mu_hi = iv.mpf(3) + iv.mpf(i + 1) / iv.mpf(NMU)
        mu = iv.mpf([mu_lo.a, mu_hi.b])
        vmax0 = iv.mpf(7) - mu - iv.mpf(12) / mu
        vmax = iv.mpf([vmax0.a if vmax0.a > zero_a else zero_a, vmax0.b])
        for j in range(NV):
            frac = iv.mpf([(iv.mpf(j) / iv.mpf(NV)).a,
                           (iv.mpf(j + 1) / iv.mpf(NV)).b])
            V = frac * vmax
            sig = iv.sqrt(mu * (one + V))
            f2 = (iv.mpf(2) - mu) / sig
            f4 = (iv.mpf(4) - mu) / sig
            f6 = (iv.mpf(6) - mu) / sig
            eps = iv.mpf(2) - iv.mpf(2) / iv.sqrt(one + V)
            if eps_min_a is None or eps.a < eps_min_a:
                eps_min_a = eps.a
            q4raw = mu * (vmax - V) / iv.mpf(4)
            assert q4raw.b >= zero_a
            if q4raw.a < zero_a:
                q4 = iv.mpf([zero_a, q4raw.b])
            else:
                q4 = q4raw
            q6 = (mu - iv.mpf(2) - iv.mpf(2) * q4) / iv.mpf(4)
            q2 = one - q4 - q6
            g2 = clip_iv(f2)
            g4 = clip_iv(f4)
            g6 = clip_iv(f6)
            m2u = q2 * g2 ** 2 + q4 * g4 ** 2 + q6 * g6 ** 2
            m4u = q2 * g2 ** 4 + q4 * g4 ** 4 + q6 * g6 ** 4
            ku = m4u - iv.mpf(3) * (m2u ** 2)
            ybar = q2 * g2 + q4 * g4 + q6 * g6
            m2 = (q2 * (g2 - ybar) ** 2 + q4 * (g4 - ybar) ** 2
                  + q6 * (g6 - ybar) ** 2)
            m4 = (q2 * (g2 - ybar) ** 4 + q4 * (g4 - ybar) ** 4
                  + q6 * (g6 - ybar) ** 4)
            assert m2.a > zero_a, (i, j, m2)
            kc_unnorm = m4 - iv.mpf(3) * (m2 ** 2)
            kc = kc_unnorm / (m2 ** 2)
            if sup_u is None or ku.b > sup_u:
                sup_u = ku.b
                arg_u = (i, j)
            if sup_c is None or kc.b > sup_c:
                sup_c = kc.b
                arg_c = (i, j)
            if sup_cu is None or kc_unnorm.b > sup_cu:
                sup_cu = kc_unnorm.b
                arg_cu = (i, j)
    return sup_u, sup_c, sup_cu, arg_u, arg_c, arg_cu, eps_min_a


NV = 12
NMU = 40
sup_u = sup_c = sup_cu = eps_min_a = None
arg_u = arg_c = arg_cu = None
while True:
    sup_u, sup_c, sup_cu, arg_u, arg_c, arg_cu, eps_min_a = clipped_grid(NMU, NV)
    print(f"  grid NMU={NMU} NV={NV}: sup kappa4u_hi = {sup_u} "
          f"at cell {arg_u}; sup kappa4c_hi = {sup_c} at cell {arg_c}; "
          f"sup centered unnormalized kappa4c_unnorm_hi = {sup_cu} "
          f"at cell {arg_cu}; "
          f"min eps lo = {eps_min_a}")
    if sup_u < iv.mpf(0).a and sup_c < iv.mpf(0).a and sup_cu < iv.mpf(0).a:
        break
    NMU *= 2
    assert NMU <= 2560, "clipped-kurtosis grid did not close"
print(f"  certified suprema at NMU={NMU}, NV={NV}: "
      f"kappa4u <= {sup_u}, kappa4c <= {sup_c}")
print(f"  sup centered unnormalized <= {sup_cu} "
      f"(kappa4c_unnorm = m4-3*m2^2, not divided by m2^2)")
assert eps_min_a >= iv.mpf(0).a
assert sup_u < iv.mpf(0).a
assert sup_c < iv.mpf(0).a
assert sup_cu < iv.mpf(0).a
# NOTE: no threshold such as sup < -1/5 or sup < -3/10 is asserted;
# only the certified suprema printed above are claimed.
ok(f"[C2] grid {NMU}x{NV}: sup kappa4u_hi = {sup_u} < 0, "
   f"sup kappa4c_hi = {sup_c} < 0, and "
   f"sup centered unnormalized <= {sup_cu} < 0 (eps >= 0 on every cell)")

# ===========================================================================
print()
print("=" * 74)
print("[C3] A_185 empirical clipped kurtosis (mp at 50 dps, diagnostic)")
print("=" * 74)
mp.dps = 50
M185 = 185
A185 = [1, 2, 11, 14, 17, 22, 26, 28, 29, 36, 52, 53, 57, 58, 72,
        74, 83, 101, 111, 119, 121, 123, 134, 154, 173, 179]
assert len(A185) == 26
# Roots of unity table zeta[t] = exp(2*pi*i*t/m), t = 0..m-1, in mp.
zeta = []
for t in range(M185):
    arg = mp.mpf(2) * mp.pi * mp.mpf(t) / mp.mpf(M185)
    zeta.append(mp.exp(mp.mpc(mp.mpf(0), arg)))
# omega_xi = widehat{1_A}(xi)/|widehat{1_A}(xi)|, xi = 1..m-1
# (convention omega_xi = 1 if the transform vanishes; it does not here).
omega = [mp.mpc(1)]
for xi in range(1, M185):
    s = mp.mpc(0)
    for a in A185:
        s += zeta[(-xi * a) % M185]
    mag = abs(s)
    if mag == 0:
        omega.append(mp.mpc(1))
    else:
        omega.append(s / mag)
# h2(x) = (1/sqrt(m)) sum_{xi=1}^{m-1} omega_xi^2 zeta[x*xi mod m]
h2 = []
max_imag = mp.mpf(0)
for x in range(M185):
    s = mp.mpc(0)
    for xi in range(1, M185):
        s += (omega[xi] ** 2) * zeta[(x * xi) % M185]
    val = s / mp.sqrt(mp.mpf(M185))
    if abs(val.imag) > max_imag:
        max_imag = abs(val.imag)
    h2.append(val.real)
print("  max |Im h2(x)| =", mp.nstr(max_imag, 5))
assert max_imag < mp.mpf("1e-40")
two_mp = mp.mpf(2)
g185 = [max(-two_mp, min(two_mp, v)) for v in h2]
nclip = sum(1 for v in h2 if v > two_mp or v < -two_mp)
print(f"  clipped entries: {nclip} of {M185}")


def mean_pow(vals, p, center):
    return sum((v - center) ** p for v in vals) / mp.mpf(len(vals))


zero_mp = mp.mpf(0)
ku_emp = mean_pow(g185, 4, zero_mp) - mp.mpf(3) * (mean_pow(g185, 2, zero_mp) ** 2)
ybar_emp = mean_pow(g185, 1, zero_mp)
m2_emp = mean_pow(g185, 2, ybar_emp)
m4_emp = mean_pow(g185, 4, ybar_emp)
kc_unnorm_emp = m4_emp - mp.mpf(3) * (m2_emp ** 2)
kc_norm_emp = kc_unnorm_emp / (m2_emp ** 2)
ku_unclipped = (mean_pow(h2, 4, zero_mp)
                - mp.mpf(3) * (mean_pow(h2, 2, zero_mp) ** 2))
print("  A185 uncentered (clipped)   kappa4u = m4 - 3*m2^2 (raw) =",
      mp.nstr(ku_emp, 20))
print("  A185 centered (clipped)     kappa4c = m4c - 3*m2c^2 (unnorm.) =",
      mp.nstr(kc_unnorm_emp, 20))
print("  A185 centered normalized    (m4c - 3*m2c^2)/m2c^2 =",
      mp.nstr(kc_norm_emp, 20))
print("  A185 unclipped uncentered   kappa4u =",
      mp.nstr(ku_unclipped, 20), "(tex rem: +0.2732, diagnostic only)")
tol = mp.mpf("0.002")
print("  |kappa4u - (-0.8651)| =", mp.nstr(abs(ku_emp - mp.mpf("-0.8651")), 5))
print("  |kappa4c(unnorm) - (-0.8502)| =",
      mp.nstr(abs(kc_unnorm_emp - mp.mpf("-0.8502")), 5))
print("  |kappa4c(norm) - (-0.8502)| =",
      mp.nstr(abs(kc_norm_emp - mp.mpf("-0.8502")), 5),
      "<-- normalized excess differs from the tex number;")
print("      the tex -0.8502 is the unnormalized centered cumulant",
      "m4c-3*m2c^2 (consistent with its uncentered convention).")
print("      centered = m4-3*m2^2 (unnormalized), "
      "matching prop:hankel_duality_clip(ii)")
assert abs(ku_emp - mp.mpf("-0.8651")) <= tol
assert abs(kc_unnorm_emp - mp.mpf("-0.8502")) <= tol
ok("[C3] A185 uncentered -0.8651 and centered (unnormalized cumulant) "
   "-0.8502 reproduced to 2e-3; centered = m4-3*m2^2 (unnormalized), "
   "matching prop:hankel_duality_clip(ii); normalized centered excess "
   "printed above differs (definitional note in docstring)")

# ===========================================================================
print()
print("=" * 74)
print("[C4] Composite examples of thm:pd5_universal(iii) (pure ints)")
print("=" * 74)


def diff_counts(m, T):
    """delta_T(d) = |T cap (T-d)| = #{x in T : x+d in T}."""
    Tset = set(T)
    return [sum(1 for x in T if (x + d) % m in Tset) for d in range(m)]


def incidence_counts(m, A, T):
    Tset = set(T)
    return [sum(1 for a in A if (a + x) % m in Tset) for x in range(m)]


# (i) m=21, T={0,1,4,14,16}, A={0,1,2,7,14,15,20}
m21, T21, A21 = 21, [0, 1, 4, 14, 16], [0, 1, 2, 7, 14, 15, 20]
d21 = diff_counts(m21, T21)
lam21 = d21[1]
ok21a = (d21[0] == len(T21) and all(v == lam21 for v in d21[1:])
         and lam21 == 1)
n21 = len(T21) - lam21
ok21b = (n21 == 4 and len(T21) * (m21 - len(T21)) == n21 * (m21 - 1))
s21 = 2
ok21c = (s21 * s21 == n21 and len(A21) * (len(T21) - s21) == m21)
inc21 = incidence_counts(m21, A21, T21)
exp21 = [1 + 2 * (1 if x in set(A21) else 0) for x in range(m21)]
ok21d = inc21 == exp21
print(f"  m=21: delta_T = {d21}")
print(f"  m=21: |(A+x) cap T| = {inc21}")
print(f"  m=21 difference-set/n_T={n21}/divisibility/incidence:",
      "PASS" if (ok21a and ok21b and ok21c and ok21d) else "FAIL")
assert ok21a and ok21b and ok21c and ok21d
ok("[C4](i) m=21: T difference set (lambda=1, n_T=4=2^2), "
   "|(A+x) cap T| = 1 + 2*1_A(x) for all x PASS")

# (ii) m=15, T'={0,5,7,10,11,13,14}, A={0,1,2,3,6}
m15, T15, A15 = 15, [0, 5, 7, 10, 11, 13, 14], [0, 1, 2, 3, 6]
d15 = diff_counts(m15, T15)
lam15 = d15[1]
ok15a = (d15[0] == len(T15) and all(v == lam15 for v in d15[1:])
         and lam15 == 3)
n15 = len(T15) - lam15
ok15b = (n15 == 4 and len(T15) * (m15 - len(T15)) == n15 * (m15 - 1))
inc15 = incidence_counts(m15, A15, T15)
exp15 = [3 - 2 * (1 if x in set(A15) else 0) for x in range(m15)]
ok15c = inc15 == exp15
print(f"  m=15: delta_T' = {d15}")
print(f"  m=15: |(A+x) cap T'| = {inc15}")
print(f"  m=15 difference-set/n_T'={n15}/incidence:",
      "PASS" if (ok15a and ok15b and ok15c) else "FAIL")
assert ok15a and ok15b and ok15c
ok("[C4](ii) m=15: T' difference set (lambda=3, n_T'=4), "
   "|(A+x) cap T'| = 3 - 2*1_A(x) for all x PASS")

print()
print(f"ALL CLIPPED-KURTOSIS CHECKS PASSED ({PASS} groups)")
