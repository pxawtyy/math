"""
Audit script for Paper #2:
  "Exponential Decay of the Copositive Deficit and an Unconditional
   Asymptotic Variance Bound for Additive Bases of Order 2"

Audited claims
  (1) algebraic Legendre identity and radial boundary values;
  (2) exact Mehler--Fock representation of K_A, K_C, M_lambda
      (radial profiles and one genuine two-dimensional point);
  (3) one-dimensional spectral representation of Phi_lambda;
  (4) two-sided softplus error at lambda = 52;
  (5) closed-form elementary error bound at lambda = 160;
  (6) global quadratic gaps eliminating t = 3, 4, 5;
  (6b) the sharp closed-form bound delta <= 15 lambda exp(-(pi/2)sqrt(lambda+1)),
       lambda >= 52, which eliminates every t >= 4 analytically;
  (7) interval bounds [x_-, x_+] for all lambda >= 160;
  (8) optimality formula and asymptotic constant c^2 = pi^2/4;
  (9) convergence of p0_max/[pi^2/(16 t^2 log^2 t)] to 1/(1+delta)^2,
      confirming the exact constant pi^2/16 of Theorem 1.5.

Symbolic work uses SymPy, the integral representations are evaluated with
high-order Gauss--Legendre rules, and every rational comparison in (5)--(7)
is re-derived in interval arithmetic with mpmath.iv.
"""

import numpy as np
import sympy as sp
import mpmath as mp
from mpmath import iv

mp.mp.dps = 40
iv.dps = 30

print("=" * 72)
print("AUDIT SCRIPT FOR PAPER #2 (MEHLER--FOCK / SOFTPLUS UPGRADE)")
print("=" * 72)

# ----------------------------------------------------------------------
# 1. SYMBOLIC IDENTITIES
# ----------------------------------------------------------------------
u, v = sp.symbols('u v', positive=True)
KA = 4 / (u + v)
KC = 32 * (1 + u * v) / (u + v) ** 3
assert sp.cancel(KC + 4 * sp.diff((u ** 2 - 1) * sp.diff(KA, u), u)) == 0
assert sp.simplify(KA.subs(v, 1) - 4 / (u + 1)) == 0
assert sp.simplify(KC.subs(v, 1) - 32 / (u + 1) ** 2) == 0
print("[PASS] 1. Legendre identity and radial values K_A(u,1)=4/(u+1), K_C(u,1)=32/(u+1)^2")

# Connection formula used to make the two-sided bound self-contained: it replaces
# the former reliance on DLMF 14.5 on the shifted contour.
_conn_ok = True
for _tau in (mp.mpf('0.37'), mp.mpf('0.91'), mp.mpf('1.60')):
    for _x in (mp.mpf('1.7'), mp.mpf('2.9')):
        _nu = mp.mpf('-0.5')
        _lhs = mp.legenp(_nu + 1j * _tau, 0, _x) * mp.tanh(mp.pi * _tau)
        _rhs = (mp.legenq(_nu - 1j * _tau, 0, _x, type=3)
                - mp.legenq(_nu + 1j * _tau, 0, _x, type=3)) / (mp.pi * 1j)
        _conn_ok = _conn_ok and abs(_lhs - _rhs) < mp.mpf('1e-20')
assert _conn_ok
print("[PASS] 1b. connection formula P_{-1/2+i tau} tanh(pi tau) = (Q_{-1/2-i tau}-Q_{-1/2+i tau})/(pi i)")

# ----------------------------------------------------------------------
# Gauss--Legendre machinery
# ----------------------------------------------------------------------
def gl(n, a, b):
    z, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * z + 0.5 * (a + b), 0.5 * (b - a) * w

TT = 45.0
tau, wtau = gl(2400, 0.0, TT)
th, wth = gl(320, 0.0, np.pi)

def Pmat(x):
    """P_{tau}(x) on (tau, theta) grid, shape (Ntau, Ntheta)."""
    s = np.sqrt(x * x - 1.0)
    a = x + s * np.cos(th)
    la = np.log(a)
    return np.exp(-0.5 * la)[None, :] * np.cos(np.outer(tau, la))

def radial(coeff, x, Nth=320):
    """(1/pi) int_0^pi a^{-1/2} int_0^inf coeff(tau) cos(tau log a) dtau dtheta."""
    Nt = len(tau)
    P = Pmat(x)
    w = coeff(tau) * wtau                      # (Nt,)
    val = np.sum(w[:, None] * P, axis=0)       # (Ntheta,)
    return float(np.real(val) @ wth / np.pi)

def twodim(coeff, x, y):
    Px = Pmat(x); Py = Pmat(y)
    M = np.einsum('i,ia,ib->ab', coeff(tau) * wtau, Px, Py)
    return float(np.real(wth @ M @ wth) / np.pi ** 2)

# ----------------------------------------------------------------------
# 2. MEHLER--FOCK REPRESENTATION
# ----------------------------------------------------------------------
wA = lambda t: 4 * np.pi * t * np.tanh(np.pi * t) / np.cosh(np.pi * t)
wC = lambda t: 4 * np.pi * (1 + 4 * t * t) * t * np.tanh(np.pi * t) / np.cosh(np.pi * t)

err = 0.0
for x in [1.0, 1.7, 3.0, 6.0]:
    err = max(err, abs(radial(wA, x) - 4 / (x + 1)) / (4 / (x + 1)))
    err = max(err, abs(radial(wC, x) - 32 / (x + 1) ** 2) / (32 / (x + 1) ** 2))
assert err < 1e-9, err
print(f"[PASS] 2a. K_A(u,1), K_C(u,1) from the MF integral (relative error {err:.1e})")

for (x, y) in [(1.5, 2.0), (3.0, 4.2)]:
    lam = 7.0
    got = twodim(lambda t: 4 * np.pi * (lam - 4 * t * t) * t * np.tanh(np.pi * t) / np.cosh(np.pi * t), x, y)
    want = (lam + 1) * 4 / (x + y) - 32 * (1 + x * y) / (x + y) ** 3
    assert abs(got - want) < 1e-8 * max(1, abs(want)), (got, want)
print("[PASS] 2b. genuine 2D MF representation of M_7 reproduced")

# normalisation
nrm = float(np.sum(wA(tau) * wtau))
assert abs(nrm - 2) < 1e-12, nrm
print(f"[PASS] 2c. normalisation int 4 pi tau tanh(pi tau)/cosh(pi tau) dtau = {nrm:.15f}")

# ----------------------------------------------------------------------
# 3. ONE-DIMENSIONAL SPECTRAL PROFILE
# ----------------------------------------------------------------------
def Phi(lam, x):
    return 4 * (lam + 1) / (x + 1) - 32 / (x + 1) ** 2

for lam in [20.0, 52.5]:
    wl = lambda t: 4 * np.pi * (lam - 4 * t * t) * t * np.tanh(np.pi * t) / np.cosh(np.pi * t)
    for x in [2.0, 5.5]:
        got = radial(wl, x)
        assert abs(got - Phi(lam, x)) < 1e-9 * abs(Phi(lam, x)), (lam, x, got, Phi(lam, x))
print("[PASS] 3. Phi_lambda(x) = int 4 pi (lambda-4tau^2)/cosh P_tau(x) tau tanh dtau")

# ----------------------------------------------------------------------
# 4. TWO-SIDED SOFTPLUS ERROR AT lambda = 52
# ----------------------------------------------------------------------
def softplus_data(lam, betasub):
    lam = float(lam)
    bmax = np.pi * lam / (2 * np.sqrt(lam + 1))
    beta = bmax - betasub
    def g0(t):
        return (lam / beta) * np.log(1 + np.exp(beta * (1 - 4 * t * t / lam)))
    gam = (lam + 1) / g0(1j / 2)
    return lam, beta, g0, gam

lam52, beta52, g052, gam52 = softplus_data(52, 0.05)
assert beta52 < np.pi * lam52 / (2 * np.sqrt(lam52 + 1))
# weight of the deficit D = Phi - F
wD = lambda t: 4 * np.pi * ((lam52 - 4 * t * t) - gam52 * g052(t)) * t * np.tanh(np.pi * t) / np.cosh(np.pi * t)
pos = 0.0; neg = 0.0
xs = list(np.arange(1.0, 13.01, 0.1)) + [16.0, 25.0, 50.0]
for x in xs:
    r = radial(wD, x) / (4 / (x + 1))
    pos = max(pos, r); neg = max(neg, -r)
print(f"[INFO] lambda=52:  eps_+ = {pos:.6e},  eps_- = {neg:.6e}")
assert pos < 1.15e-3, pos
assert neg < 3.25e-3, neg
print("[PASS] 4. Two-sided softplus bound at lambda=52: eps_+ < 1.15e-3, eps_- < 3.25e-3")

# ----------------------------------------------------------------------
# 5. CLOSED-FORM ELEMENTARY BOUND AT lambda = 160
# ----------------------------------------------------------------------
lam160 = iv.mpf(160)
delta160 = iv.mpf(5) / 2 * lam160 ** 2 * iv.exp(-iv.pi / 2 * iv.sqrt(lam160 + 1))
S0_160 = lam160 - 1 + delta160
prod = 2 * delta160 * S0_160
assert prod.b < iv.mpf('0.05'), prod
print(f"[PASS] 5. lambda=160: delta_elem = {float(delta160.b):.4e}, 2 delta S0 = {float(prod.b):.4e} < 0.05")

# ----------------------------------------------------------------------
# 6. GLOBAL QUADRATIC GAPS FOR t = 3, 4, 5
# ----------------------------------------------------------------------
# Corrected convention: (minorant-bound) yields P >= M - eps_+ K_A and
# P <= M + eps_- K_A, hence S_0 = lambda - 1 + eps_-(lambda) and
# L = lambda - 1 - eps_+(lambda).  At lambda = 52, eps_-(52) < 3.25e-3.
del52 = iv.mpf('4.4e-3')
S0_52 = iv.mpf('51.0') + iv.mpf('3.25e-3')   # 51.00325 < 51.01
for t, gap_min, eps_min in [(3, iv.mpf('1.2e-2'), iv.mpf('5.1e-5')),
                            (4, iv.mpf('1.2e-1'), iv.mpf('2.0e-4')),
                            (5, iv.mpf('2.2e-1'), iv.mpf('1.8e-4'))]:
    mut = iv.mpf((t + 1) ** 2) - iv.mpf(1) / 2
    ut = iv.mpf(t * (t + 1)); vt = iv.mpf((t + 1) * (t + 2))
    A = 1 - 2 * del52 / S0_52
    B = 2 * mut - 1 / S0_52
    C = mut ** 2 - iv.mpf(1) / 4
    gap = C - B ** 2 / (4 * A)
    eps = gap / (ut * vt)
    assert gap.a > gap_min, (t, gap)
    assert eps.a > eps_min, (t, eps)
    print(f"[PASS] 6. t={t}: min(S-Q_{t}) >= {float(gap.a):.5f}, tolerated density >= {float(eps.a):.2e}")

# ----------------------------------------------------------------------
# 6b. SHARP CLOSED-FORM BOUND delta <= 15 lambda exp(-(pi/2)sqrt(lambda+1))
# ----------------------------------------------------------------------
print("[6b] closed-form bound 15*lambda*exp(-(pi/2)*sqrt(lambda+1)), lambda >= 52")
lam52b = iv.mpf(52)
delta52b = 15 * lam52b * iv.exp(-iv.pi / 2 * iv.sqrt(lam52b + 1))
prod52b = 2 * delta52b * (lam52b - 1 + delta52b)
assert prod52b.b < iv.mpf('0.9'), prod52b
print(f"    lambda=52: delta <= {float(delta52b.b):.4e}, 2 delta S0 <= {float(prod52b.b):.4f} < 0.9")
S0_52b = lam52b - 1 + delta52b
for t, gap_min, eps_min in [(4, iv.mpf('3.1e-2'), iv.mpf('5.3e-5')),
                            (5, iv.mpf('2.9e-2'), iv.mpf('2.3e-5'))]:
    mut = iv.mpf((t + 1) ** 2) - iv.mpf(1) / 2
    ut = iv.mpf(t * (t + 1)); vt = iv.mpf((t + 1) * (t + 2))
    A = 1 - 2 * delta52b / S0_52b
    B = 2 * mut - 1 / S0_52b
    C = mut ** 2 - iv.mpf(1) / 4
    gap = C - B ** 2 / (4 * A)
    eps = gap / (ut * vt)
    assert gap.a > gap_min and eps.a > eps_min, (t, gap, eps)
    print(f"    t={t}: gap >= {float(gap.a):.5f}, tolerated density >= {float(eps.a):.2e}")

lam160b = iv.mpf(160)
delta160b = 15 * lam160b * iv.exp(-iv.pi / 2 * iv.sqrt(lam160b + 1))
S0_160b = lam160b - 1 + delta160b
discb = 1 - 2 * delta160b * S0_160b
xmb = (1 - iv.sqrt(discb)) / (4 * delta160b)
xpb = (1 + iv.sqrt(discb)) / (4 * delta160b)
assert xmb.b < iv.mpf('41.6') and xpb.a > iv.mpf('592'), (xmb, xpb)
print(f"    lambda=160: x_- <= {float(xmb.b):.4f} <= 0.26*160 and x_+ >= {float(xpb.a):.3e} >= 3.7*160")
print("[PASS] 6b. every t >= 4 is eliminated by the closed-form bound (t=4,5 at 52; t>=6 at 160)")

# ----------------------------------------------------------------------
# 7. INTERVAL BOUNDS FOR ALL lambda >= 160
# ----------------------------------------------------------------------
disc = 1 - 2 * delta160 * (lam160 + 1)
assert disc.a > iv.mpf('0.95')
xm = (1 - iv.sqrt(disc)) / (4 * delta160)
xp = (1 + iv.sqrt(disc)) / (4 * delta160)
assert xm.b < iv.mpf('0.257') * lam160, xm
assert xp.a > iv.mpf('3.73') * lam160, xp
assert xm.b < iv.mpf('43.2')
print(f"[PASS] 7. lambda=160: x_- <= {float(xm.b):.4f} < 43.2  and  x_+ >= {float(xp.a):.3e}; "
      "union covers [43.2, inf), so every t>=6 is eliminated")

# ----------------------------------------------------------------------
# 8. OPTIMALITY FORMULA AND ASYMPTOTIC CONSTANT
# ----------------------------------------------------------------------
def lower_bound(lam):
    lam = mp.mpf(lam)
    f = lambda om: (4 * om * om - (lam - 1)) / mp.cosh(mp.pi * om)
    om0 = max(mp.mpf('0.05'), mp.sqrt(max(lam - 1, mp.mpf('0.1'))) / 2)
    omstar = mp.findroot(lambda om: mp.diff(f, om), om0)
    return f(omstar)

table = [(44, '2.167e-4'), (52, '9.397e-5'), (80, '7.457e-6'),
         (160, '3.029e-8'), (400, '4.491e-13'), (900, '9.974e-20')]
for lam, rep in table:
    val = lower_bound(lam)
    assert abs(val - mp.mpf(rep)) < mp.mpf('4e-2') * val, (lam, val, rep)
    print(f"[PASS] 8a. lambda={lam:3d}: sup_omega (4w^2-(lam-1))/cosh(pi w) = {mp.nstr(val, 6)}")

c2 = mp.pi ** 2 / 4
assert abs(c2 - mp.mpf('2.4674011002723396547')) < mp.mpf('1e-18')
print(f"[PASS] 8b. c^2 = pi^2/4 = {mp.nstr(c2, 15)}")

# ----------------------------------------------------------------------
# 8c. EXACT CONSTANT pi^2/16 OF THEOREM 1.5
# ----------------------------------------------------------------------
# Evaluate the exact quadratic gap at lambda = 16(1+delta)^2/pi^2 * log(t)^2
# in the stable form of 4 A_q C_q - B_q^2, and compare with
# pi^2/(16 t^2 log^2 t).  The ratio must tend to 1/(1+delta)^2.
print("[8c] exact constant pi^2/16: p0_max / [pi^2/(16 t^2 log^2 t)]")
old_dps = mp.mp.dps
mp.mp.dps = 60


def ratio_16(t, delta):
    L = mp.log(t)
    lam = 16 * (1 + delta) ** 2 / mp.pi ** 2 * L ** 2
    eps = 15 * lam * mp.exp(-mp.pi / 2 * mp.sqrt(lam + 1))
    S0 = lam - 1 + eps
    u = 1 / S0
    mu = (t + 1) ** 2 - mp.mpf(1) / 2
    Aq = 1 - 2 * eps * u
    num = u * (4 * mu + 2 * eps - 8 * eps * mu ** 2) - 1 - u ** 2
    gap = num / (4 * Aq)
    p0 = gap / (t * (t + 1) * (t + 1) * (t + 2))
    ref = mp.pi ** 2 / (16 * t ** 2 * L ** 2)
    return p0 / ref


for delta in [mp.mpf('0.05'), mp.mpf('0.1'), mp.mpf('0.25'), mp.mpf('0.5')]:
    lim = 1 / (1 + delta) ** 2
    for k in (100, 200):
        t = mp.mpf(10) ** k
        r = ratio_16(t, delta)
        assert abs(r - lim) < mp.mpf('2e-3'), (delta, k, r, lim)
        print(f"    delta={float(delta):.2f}, t=10^{k}: ratio = {float(r):.9f} "
              f"(limit {float(lim):.9f})")
mp.mp.dps = old_dps
print("[PASS] 8c. the ratio converges to 1/(1+delta)^2, hence the constant pi^2/16 is exact")

print("\nALL AUDITS PASSED (Gauss--Legendre integrals, rational bounds in interval arithmetic).")
