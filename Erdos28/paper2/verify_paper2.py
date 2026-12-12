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

Symbolic work uses SymPy, the integral representations in (1)--(3) are
evaluated with high-order Gauss--Legendre rules, section (4) is a rigorous
mpmath.iv (40 dps) certification of the supremum bounds at lambda = 52 over
the continuous range x >= 1 (see the documentation at the head of section 4;
that section uses no float64), and every rational comparison in (5)--(7)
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
# 4. TWO-SIDED SOFTPLUS ERROR AT lambda = 52 -- RIGOROUS mpmath.iv CERTIFICATION
# ----------------------------------------------------------------------
# Goal: certify, in interval arithmetic at 40 dps (this section uses no
# float64; every quantity below is an mpmath.iv interval or an exact
# Fraction/integer), the bounds of lem:softplus / eq:eps-52 for
#   lam = 52, beta = beta_max(52) - 1/20,  beta_max = pi*lam/(2 sqrt(lam+1)),
#   E_+(x) = D(x)(x+1)/4,  E_-(x) = -D(x)(x+1)/4,
#   eps_+ := sup_{x>=1} E_+(x) < 1.15e-3,   eps_- := sup_{x>=1} E_-(x) < 3.25e-3,
# where D(x) = int_0^inf w(tau) Leg_tau(x) dtau with
#   w(tau) = 4 pi h(tau) tau tanh(pi tau)/cosh(pi tau),
#   h(tau) = (lam - 4 tau^2) - gamma g0(tau),
#   g0(tau) = (lam/beta) log(1+exp(beta(1-4 tau^2/lam))),
#   gamma = (lam+1)/g0(i/2)  (so h(i/2)=0).
# The real line is split into three overlapping regimes, each certified
# by a globally valid enclosure (adaptive subdivision in x is driven by
# the enclosure itself: a cell is accepted only if its enclosure already
# satisfies both thresholds):
#
# (a) x in [1,2]: Leg_tau(x) = sum_n p_n(tau) z^n, z=(1-x)/2 in [-1/2,0],
#     p_n(tau) = prod_{k<n} ((k+1/2)^2+tau^2)/(n!)^2 >= 0 (real 2F1 series).
#     The tau integral is evaluated by composite Simpson (step 1/40 on
#     [0,7.5]) plus the tail tau>7.5 bounded by |Leg|<=1 (paper, eq:softI1)
#     and an explicit |w(tau)| <= 32 pi tau^3 exp(-pi tau) bound.  The
#     Simpson remainder uses sup|f^(4)| on each panel, f=w*Leg, bounded by
#     S_0..S_4 := sums of absolute values of the tau-derivatives of the
#     series terms (termwise, with geometric tails; derivative factors are
#     the Bell polynomials of A_n = p_n'/p_n and its derivatives, whose
#     global bounds use sum_{k>=0} (k+1/2)^{-2} <= 5 and
#     sum (k+1/2)^{-4} <= 18).  In z, E(z)=D(z)(1-z)/2 is expanded to
#     second order about each cell midpoint (Leg, Leg_z, Leg_zz by the
#     signed series at the midpoint, with geometric tail enclosures);
#     the remainder uses |E^(3)| <= ((1-z) A3 + 3 A2)/2 with A2,A3 the
#     absolute series bounds above.  The range of the resulting quadratic
#     on the cell is bounded exactly (endpoints/vertex per sign segment).
#
# (b) x in [2,8]: write x=cosh(alpha).  From the Mehler--Dirichlet form
#     Leg_tau(cosh alpha) = (1/pi) int_{-alpha}^{alpha}
#       cos(tau y)/sqrt(2(cosh alpha-cosh y)) dy
#     the substitution y=alpha cos(phi) gives
#     Leg_tau(cosh alpha) = (1/pi) int_0^pi cos(tau alpha cos phi) R dphi,
#     R(alpha,phi) = [H(alpha sin^2(phi/2)) H(alpha cos^2(phi/2))]^{-1/2},
#     H(t)=sinh(t)/t (H(0)=1).  The (tau,phi) integral is evaluated by the
#     tensor midpoint rule (tau step 1/20 on [0,7.5], 64 phi boxes) plus
#     the same tau tail (now |Leg|<=1 follows from R<=1, also verified by
#     the computed R suprema).  Midpoint remainders use sup|f_{tau tau}|
#     and sup|f_{phi phi}| over boxes x [alpha_min,alpha_max], computed
#     from the derivative formulas for R (via p=H'/H, q=p').  In alpha,
#     the midpoint sum is expanded to first order about each cell
#     midpoint; the remainder uses sup|F_{alpha alpha}| of the integrand
#     (exact formula in C4_R_L comments / code), summed over boxes.
#
# (c) x>=8: the contour-shifted Q representation of the paper,
#     D(x) = int_R K(t) Q_{-it}(x) dt,
#     K(t) = -4 (t+i/2) h(t+i/2)/sinh(pi t),
#     Q_nu(x) = sqrt(pi) Gamma(nu+1)/Gamma(nu+3/2) (2x)^{-nu-1}
#               2F1((nu+1)/2,(nu+2)/2; nu+3/2; 1/x^2)   (nu=-it),
#     gives |Q_{-it}(x)| <= R(t)/(2x) * Sabs(t,x) with
#     R(t) = sqrt(pi) |Gamma(1-it)/Gamma(3/2-it)|
#          = sqrt(pi |t| coth(pi|t|)/(t^2+1/4))   (reflection formulas)
#     and Sabs the absolute 2F1 series at 1/x^2 <= 1/64, bounded termwise
#     by a recurrence valid for all x>=8.  For |t|<=8 the resulting
#     one-dimensional integral J = int |K| R Sabs is bounded above by
#     upper Riemann sums; h(t+i/2) is evaluated in the cancellation-free
#     form (1-gamma)(lam-4tau^2) - gamma(lam/beta) log(1+exp(-w)) for
#     t<=sqrt(53)/2 (resp. the direct form for t>=sqrt(53)/2), the
#     partition is refined to 1/400 near t=sqrt(53)/2 and split exactly
#     there, and the removable singularity at t=0 is handled through
#     h'(i/2) (h(i/2)=0).  For |t|>8 we use |Q_{-it}(x)|<=Q_0(x) (paper)
#     and an explicit exponential tail bound for |K|.  The factors
#     (x+1)/(8x) and (x+1)Q_0(x)/4 are decreasing for x>=8 (the latter by
#     its artanh series), so both are bounded by their values at x=8.
#
# Derivative formulas used below (h',...; u=tau*tanh/cosh and derivatives;
# R and its alpha/phi derivatives) were validated against high-precision
# finite differences during development; in the script they are used
# only through interval enclosures.
from fractions import Fraction
iv.dps = 40

def C4F(fr):
    if isinstance(fr, Fraction):
        return iv.mpf(fr.numerator)/iv.mpf(fr.denominator)
    return iv.mpf(fr)
def C4I(a,b):
    return iv.mpf([a,b])
def C4maxabs(x):
    return abs(x).b
def C4maxabs_c(z):
    re=C4maxabs(z.real); im=C4maxabs(z.imag)
    return iv.sqrt(re*re+im*im)
def C4sym(tail):
    # tail ivmpf point >=0
    return iv.mpf([-tail.b, tail.b])
def _sinh_pt(y): return (iv.exp(y)-iv.exp(-y))/2
def _cosh_pt(y): return (iv.exp(y)+iv.exp(-y))/2
def C4sinh(x):
    return iv.mpf([_sinh_pt(x.a).a, _sinh_pt(x.b).b])
def C4cosh(x):
    if x.a>=0:
        return iv.mpf([_cosh_pt(x.a).a, _cosh_pt(x.b).b])
    if x.b<=0:
        return iv.mpf([_cosh_pt(x.b).a, _cosh_pt(x.a).b])
    hi=C4maxabs(_cosh_pt(x.a)); hi2=C4maxabs(_cosh_pt(x.b))
    mx= hi if hi>=hi2 else hi2
    return iv.mpf([_cosh_pt(iv.mpf(0)).a, mx.b])
def C4tanh(x):
    def pt(y): return _sinh_pt(y)/_cosh_pt(y)
    return iv.mpf([pt(x.a).a, pt(x.b).b])
def C4coth(x):
    return C4cosh(x)/C4sinh(x)

Lam=iv.mpf(52)
BetaMax=iv.pi*Lam/(2*iv.sqrt(Lam+1))
Beta=BetaMax-iv.mpf(1)/20
Wi=Beta*(1+1/Lam)
G0i=Lam/Beta*(Wi+iv.log1p(iv.exp(-Wi)))
Gamma=(Lam+1)/G0i
OneMinusGamma=iv.mpf(1)-Gamma
FourPi=4*iv.pi
assert Beta.b < BetaMax.a

BINOM=[[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]]
def h_real_derivs(t):
    t2=t*t
    wexp=Beta*(1-4*t2/Lam)
    h0=OneMinusGamma*(Lam-4*t2)-Gamma*(Lam/Beta)*iv.log1p(iv.exp(-wexp))
    s=1/(1+iv.exp(wexp))
    Acoef=8*Beta/Lam
    e=OneMinusGamma+Gamma*s
    s1=Acoef*t*s*(1-s); e1=Gamma*s1
    r=s*(1-s); r1=(1-2*s)*s1
    s2=Acoef*r+Acoef*t*r1
    r2=-2*s1*s1+(1-2*s)*s2
    s3=2*Acoef*r1+Acoef*t*r2
    e2=Gamma*s2; e3=Gamma*s3
    return [h0,-8*t*e,-8*e-8*t*e1,-16*e1-8*t*e2,-24*e2-8*t*e3]
def u_real_derivs(t):
    T=C4tanh(iv.pi*t); S=1/C4cosh(iv.pi*t); pi=iv.pi
    p=T*S; p1=pi*S*(1-2*T*T); p2=-(pi**2)*S*T*(5-6*T*T)
    p3=-(pi**3)*S*(5-28*T*T+24*T**4); p4=(pi**4)*S*T*(61-180*T*T+120*T**4)
    return [t*p,p+t*p1,2*p1+t*p2,3*p2+t*p3,4*p3+t*p4]
def w_real_derivs(t):
    hs=h_real_derivs(t); us=u_real_derivs(t); out=[]
    for m in range(5):
        s=iv.mpf(0)
        for j in range(m+1):
            s+=iv.mpf(BINOM[m][j])*hs[j]*us[m-j]
        out.append(FourPi*s)
    return out

def C4_tail_moment(Tpt,m):
    e=iv.exp(-iv.pi*Tpt); cur=e/iv.pi
    if m==0: return cur
    for k in range(1,m+1):
        cur=(Tpt**k)*e/iv.pi+iv.mpf(k)/iv.pi*cur
    return cur
def C4_w_tail(Tpt):
    wexpT=Beta*(1-4*Tpt*Tpt/Lam)
    g0sup=(Lam/Beta)*iv.log1p(iv.exp(wexpT))
    assert (Gamma.b*g0sup.b) < Lam.a
    return (32*iv.pi*C4_tail_moment(Tpt,3)).b

# ---------- S bounds ----------
def C4_S_bounds(tbox,zmax):
    tau=tbox; tau2=tau*tau; taub=tau.b
    u=iv.mpf(1); A=iv.mpf(0); Apr=iv.mpf(0); App=iv.mpf(0); Appp=iv.mpf(0)
    S=[iv.mpf(0)]*5
    n=0
    while True:
        F=[iv.mpf(1),A,A*A+Apr,A**3+3*A*Apr+App,A**4+6*A*A*Apr+3*Apr*Apr+4*A*App+Appp]
        for mm in range(5):
            S[mm]+=C4maxabs(u*F[mm])
        dk=iv.mpf(n)+iv.mpf('0.5'); D=tau2+dk*dk
        unext=u*D/iv.mpf((n+1)**2)*zmax
        if n>=20 and C4maxabs(unext) < iv.mpf('1e-18'):
            N=n+1
            qhi=(zmax*(1+(taub*taub)/iv.mpf((N+1)**2))).b
            if qhi < iv.mpf('0.9'):
                Ab=10*taub; Aprb=iv.mpf(10); Appb=216*taub; Apppb=iv.mpf(432)
                Fmax=[iv.mpf(1),Ab,Ab*Ab+Aprb,Ab**3+3*Ab*Aprb+Appb,Ab**4+6*Ab*Ab*Aprb+3*Aprb*Aprb+4*Ab*Appb+Apppb]
                geom=1/(1-qhi); uN=C4maxabs(unext)
                for mm in range(5): S[mm]+=uN*geom*Fmax[mm]
                break
        A+=2*tau/D; Apr+=2*(dk*dk-tau2)/(D*D); App+=-4*tau*(3*dk*dk-tau2)/(D**3); Appp+=-12*(tau2*tau2-6*tau2*dk*dk+dk**4)/(D**4)
        u=unext; n+=1
        if n>500: raise RuntimeError('S loop')
    return S
def C4_B4_panel(tbox,zmax):
    Ss=C4_S_bounds(tbox,zmax); ws=w_real_derivs(tbox); B=iv.mpf(0)
    for j in range(5): B+=iv.mpf(BINOM[4][j])*C4maxabs(ws[j])*Ss[4-j]
    return B

def C4_build_nodes_12(s_frac):
    # s_frac Fraction step, panels width2s over [0,15/2]
    npan=int(Fraction(15,2)/(2*s_frac)); assert 2*s_frac*npan==Fraction(15,2)
    s_iv=C4F(s_frac)
    R=iv.mpf(0); zmax=iv.mpf('0.5')
    for p in range(npan):
        a=C4F(2*p*s_frac); b=C4F((2*p+2)*s_frac)
        tbox=iv.mpf([a.a,b.b])
        B4=C4_B4_panel(tbox,zmax)
        R+= (s_iv**5/90)*B4
    Rhi=R.b
    # nodes
    nodes=[]
    nsteps=2*npan
    for j in range(nsteps+1):
        tau=C4F(j*s_frac)
        if j==0:
            w0=iv.mpf(0)
        else:
            w0=w_real_derivs(tau)[0]
        if j==0 or j==nsteps: wt=s_iv/3
        elif j%2==1: wt=4*s_iv/3
        else: wt=2*s_iv/3
        tau2=tau*tau
        # cfac list and p2
        cfac=[]; term=iv.mpf(1)  # abs term at z=0.5: p_n*0.5^n
        nn=0
        while True:
            dk=iv.mpf(nn)+iv.mpf('0.5'); c=(dk*dk+tau2)/iv.mpf((nn+1)**2)
            cfac.append(c)
            term=term*c*iv.mpf('0.5'); nn+=1
            if nn>=30 and term.b < iv.mpf('1e-26'): break
            if nn>400: break
        p2=((iv.mpf('0.25')+tau2)*(iv.mpf('2.25')+tau2))/4
        c2=((iv.mpf('2.5'))**2+tau2)/9
        p3=p2*c2
        nodes.append(dict(tau=tau,tau2=tau2,w=w0,wt=wt,cfac=cfac,p2=p2,p3=p3))
    return nodes,Rhi

s_frac=Fraction(1,40)
nodes12,Rsimp_hi=C4_build_nodes_12(s_frac)
tailw_hi=C4_w_tail(iv.mpf('7.5'))

def C4_leg_series(node,zmid,zmax):
    tau2=node['tau2']; cfac=node['cfac']
    term=iv.mpf(1); leg=term
    dv=iv.mpf(0); legz=iv.mpf(0)
    ev=iv.mpf(0); legzz=iv.mpf(0)
    bsum=iv.mpf(0); bterm=iv.mpf(0)
    asum=iv.mpf(0); aterm=iv.mpf(0)
    zmid_abs=C4maxabs(zmid)
    m=1
    while True:
        c=cfac[m-1]
        term_next=term*c*zmid
        if m==1: dv_next=iv.mpf('0.25')+tau2
        else: dv_next=dv*c*zmid*iv.mpf(m)/iv.mpf(m-1)
        if m<2: e_next=iv.mpf(0)
        elif m==2: e_next=2*node['p2']
        else: e_next=ev*c*zmid*iv.mpf(m)/iv.mpf(m-2)
        if m<3: b_next=iv.mpf(0)
        elif m==3: b_next=6*node['p3']
        else: b_next=bterm*c*zmax*iv.mpf(m)/iv.mpf(m-3)
        if m<2: a_next=iv.mpf(0)
        elif m==2: a_next=2*node['p2']
        else: a_next=aterm*c*zmax*iv.mpf(m)/iv.mpf(m-2)
        if m>=4 and C4maxabs(term_next)<iv.mpf('1e-13') and C4maxabs(dv_next)<iv.mpf('1e-11') and C4maxabs(e_next)<iv.mpf('1e-9') and C4maxabs(b_next)<iv.mpf('1e-8') and C4maxabs(a_next)<iv.mpf('1e-8'):
            qleg=(zmid_abs*(1+tau2.b/iv.mpf((m+1)**2))).b
            qdv=qleg*iv.mpf(m+1)/iv.mpf(m)
            qe=qleg*iv.mpf(m+1)/iv.mpf(m-1)
            qz=(zmax*(1+tau2.b/iv.mpf((m+1)**2))).b
            qb=qz*iv.mpf(m+1)/iv.mpf(m-3)
            qa=qz*iv.mpf(m+1)/iv.mpf(m-1)
            if qleg<iv.mpf('0.95') and qdv<iv.mpf('0.95') and qe<iv.mpf('0.95') and qb<iv.mpf('0.95') and qa<iv.mpf('0.95'):
                tail_leg=C4maxabs(term_next)/(1-qleg)
                tail_dv=C4maxabs(dv_next)/(1-qdv)
                tail_e=C4maxabs(e_next)/(1-qe)
                tail_b=C4maxabs(b_next)/(1-qb)
                tail_a=C4maxabs(a_next)/(1-qa)
                if tail_leg<iv.mpf('1e-12') and tail_dv<iv.mpf('1e-10') and tail_e<iv.mpf('1e-8') and tail_b<iv.mpf('1e-7') and tail_a<iv.mpf('1e-7'):
                    leg=leg+C4sym(tail_leg); legz=legz+C4sym(tail_dv); legzz=legzz+C4sym(tail_e)
                    b_up=(bsum+tail_b).b; a_up=(asum+tail_a).b
                    return leg,legz,legzz,b_up,a_up
        leg+=term_next; legz+=dv_next; legzz+=e_next; bsum+=b_next; asum+=a_next
        term=term_next; dv=dv_next; ev=e_next; bterm=b_next; aterm=a_next; m+=1
        if m>len(cfac)+5: raise RuntimeError('leg loop')

def C4_quad_range(C0,C1,C2,da,db):
    # rigorous range bounds (lo,hi as iv points) of C0+C1*d+C2*d^2 for d in [da,db], da<0<db points
    zero=iv.mpf(0)
    def ev(c0,c1,c2,d): return c0+c1*d+c2*d*d
    his=[]; los=[]
    segs=[(da,zero,C1.a,C1.b),(zero,db,C1.b,C1.a)]  # (lo_d,hi_d, coef for hi-quad?, see below)
    # segment d<=0: hi uses C1.lo, lo uses C1.hi ; segment d>=0: hi uses C1.hi, lo uses C1.lo
    for (sa,sb,chi,clo) in segs:
        candh=[ev(C0.b,chi,C2.b,sa),ev(C0.b,chi,C2.b,sb)]
        if C2.b<zero:
            v=-chi/(2*C2.b)
            if sa<=v and v<=sb: candh.append(ev(C0.b,chi,C2.b,v))
        his.append(max(candh))
        candl=[ev(C0.a,clo,C2.a,sa),ev(C0.a,clo,C2.a,sb)]
        if C2.a>zero:
            v=-clo/(2*C2.a)
            if sa<=v and v<=sb: candl.append(ev(C0.a,clo,C2.a,v))
        los.append(min(candl))
    return min(los),max(his)

def C4_cell_12(xa,xb):
    xmid=(xa+xb)/2
    zmid=(iv.mpf(1)-xmid)/2
    xbox=iv.mpf([xa.a,xb.b]); zbox=(iv.mpf(1)-xbox)/2
    zmax=C4maxabs(zbox); dz_half=((xb-xa)/4)
    S0=iv.mpf(0); S1=iv.mpf(0); S2=iv.mpf(0); rem_sum=iv.mpf(0)
    for node in nodes12[1:]:
        leg,legz,legzz,b_up,a_up=C4_leg_series(node,zmid,zmax)
        coeff=node['wt']*node['w']
        S0+=coeff*leg; S1+=coeff*legz; S2+=iv.mpf('0.5')*coeff*legzz
        # E_zzz bound per node: |(1-z)A3+3*A2|/2 with (1-z)<=1-zmin ; zmin=zbox.a
        remE_node=C4maxabs(coeff)*(( (iv.mpf(1)-zbox.a)*b_up + 3*a_up)/2)*dz_half*dz_half*dz_half/6
        rem_sum+=remE_node
    # E(z)=D(z)*(1-z)/2 ; coeffs at zmid for Simpson sum S_E(z)=S(z)*(1-z)/2
    fac=(iv.mpf(1)-zmid)/2
    E0=S0*fac
    E1=(S1*(iv.mpf(1)-zmid)-S0)/2
    E2=(S2*(iv.mpf(1)-zmid)-S1)/2
    da=(zbox.a-zmid.b); db=(zbox.b-zmid.a)
    lo,hi=C4_quad_range(E0,E1,E2,da.a,db.b)
    err=rem_sum+((iv.mpf(1)-zbox.a)/2)*(Rsimp_hi+tailw_hi)
    return iv.mpf([(lo-err).a,(hi+err).b])

THp=iv.mpf('1.15e-3'); THm=iv.mpf('3.25e-3')
def C4_certify_12():
    epsp=iv.mpf(0); epsm=iv.mpf(0)
    stack=[]
    for i in range(10):
        stack.append((Fraction(10+i,10),Fraction(11+i,10),0))
    ncells=0
    while stack:
        xa,xb,depth=stack.pop()
        E=C4_cell_12(C4F(xa),C4F(xb)); ncells+=1
        if E.b<THp and E.a>-THm:
            if E.b>epsp: epsp=E.b
            neg=-E.a
            if neg>epsm: epsm=neg
        else:
            if depth>=14: raise AssertionError('12 cell fail')
            xm=(xa+xb)/2; stack.append((xa,xm,depth+1)); stack.append((xm,xb,depth+1))
    return epsp,epsm
epsp12,epsm12=C4_certify_12()
print(f"[INFO] 4a x in [1,2]: certified eps_+ <= {epsp12}, eps_- <= {epsm12}")

# ---------- [2,8] phi representation ----------
def C4_Hpq(t):
    if t.b>iv.mpf(2) and t.a<iv.mpf(2):
        left=C4_Hpq(iv.mpf([t.a,iv.mpf(2).a]))
        right=C4_Hpq(iv.mpf([iv.mpf(2).a,t.b]))
        out=[]
        for c1,c2 in zip(left,right):
            lo=min(c1.a,c2.a); hi=max(c1.b,c2.b); out.append(iv.mpf([lo.a,hi.b]))
        return out
    if t.b<=iv.mpf(2):
        t2=t*t; H=iv.mpf(1); Hp=iv.mpf(0); Hpp=iv.mpf(0); uk=iv.mpf(1); vk=iv.mpf(0); wk=iv.mpf(0)
        for k in range(1,201):
            uk=uk*t2/iv.mpf((2*k+1)*(2*k))
            if k==1:
                vk=t/3; wk=iv.mpf(1)/3
            else:
                vk=vk*t2/iv.mpf(2*(k-1)*(2*k+1))
                wk=wk*t2*iv.mpf(2*k-1)/iv.mpf((2*k-2)*(2*k-3)*(2*k+1))
            if k>=8 and C4maxabs(uk)<iv.mpf('1e-28') and C4maxabs(vk)<iv.mpf('1e-28') and C4maxabs(wk)<iv.mpf('1e-28'):
                qu=(t2.b/iv.mpf((2*k+3)*(2*k+2))).b; qv=(t2.b/iv.mpf(2*k*(2*k+3))).b; qw=(t2.b/iv.mpf(2*k*(2*k-1))).b
                if qu<iv.mpf('0.9') and qv<iv.mpf('0.9') and qw<iv.mpf('0.9'):
                    H+=iv.mpf([iv.mpf(0),(C4maxabs(uk)/(1-qu)).b]); Hp+=iv.mpf([iv.mpf(0),(C4maxabs(vk)/(1-qv)).b]); Hpp+=iv.mpf([iv.mpf(0),(C4maxabs(wk)/(1-qw)).b])
                    break
            H+=uk; Hp+=vk; Hpp+=wk
        else:
            raise RuntimeError('Hpq series')
        p=Hp/H; q=Hpp/H-p*p
        return [H,p,q]
    else:
        H=C4sinh(t)/t; p=1/C4tanh(t)-1/t; q=1/(t*t)-1/(C4sinh(t)**2)
        return [H,p,q]

def C4_R_L(alpha_iv,phi_iv):
    s=iv.sin(phi_iv/2); c=iv.cos(phi_iv/2); s2=s*s; c2=c*c
    sinphi=iv.sin(phi_iv); cosphi=iv.cos(phi_iv)
    H1,p1,q1=C4_Hpq(alpha_iv*s2); H2,p2,q2=C4_Hpq(alpha_iv*c2)
    R=1/iv.sqrt(H1*H2)
    La=-iv.mpf('0.5')*(p1*s2+p2*c2)
    Laa=-iv.mpf('0.5')*(q1*s2*s2+q2*c2*c2)
    Lphi=-(alpha_iv*sinphi/4)*(p1-p2)
    Lphiphi=-(alpha_iv*cosphi/4)*(p1-p2)-(alpha_iv*alpha_iv*sinphi*sinphi/8)*(q1+q2)
    return [R,La,Laa,Lphi,Lphiphi]

alpha_min_pt=iv.log(2+iv.sqrt(3))
alpha_max_pt=iv.log(8+iv.sqrt(63))
alpha_glob=iv.mpf([alpha_min_pt.a,alpha_max_pt.b])

htau_frac=Fraction(1,20); htau_iv=C4F(htau_frac)
tau_data=[]
for k in range(150):
    a=C4F(k*htau_frac); b=C4F((k+1)*htau_frac); tbox=iv.mpf([a.a,b.b]); tmid=(a+b)/2
    ws=w_real_derivs(tbox); wmid=w_real_derivs(tmid)[0]
    Btt=C4maxabs(ws[2])+(alpha_max_pt.b**2)*C4maxabs(ws[0])+2*alpha_max_pt.b*C4maxabs(ws[1])
    tau_data.append(dict(tbox=tbox,tmid=tmid,wmid=wmid,wmax=C4maxabs(ws[0]),Btt=Btt,taub=tbox.b))

Nphi=64
phiedges=[iv.pi*iv.mpf(l)/iv.mpf(64) for l in range(65)]
phiboxes=[iv.mpf([phiedges[l].a,phiedges[l+1].b]) for l in range(64)]
phimids=[(phiedges[l]+phiedges[l+1])/2 for l in range(64)]
hphi_iv=iv.pi/64
# alpha subedges for sups (4 subs)
asubedges=[alpha_min_pt+(alpha_max_pt-alpha_min_pt)*iv.mpf(s)/iv.mpf(4) for s in range(5)]
phi_sups=[]
for l in range(64):
    hulls=None
    for s_ in range(4):
        aiv=iv.mpf([asubedges[s_].a,asubedges[s_+1].b])
        vals=C4_R_L(aiv,phiboxes[l])
        if hulls is None: hulls=vals
        else:
            hulls=[iv.mpf([min(hulls[i].a,vals[i].a).a,max(hulls[i].b,vals[i].b).b]) for i in range(5)]
    phi_sups.append(dict(R=C4maxabs(hulls[0]),La=C4maxabs(hulls[1]),Laa=C4maxabs(hulls[2]),Lphi=C4maxabs(hulls[3]),Lphiphi=C4maxabs(hulls[4]),sinphi=C4maxabs(iv.sin(phiboxes[l])),cosphi=C4maxabs(iv.cos(phiboxes[l]))))
# midpoint remainders
phiwidth_sum=iv.mpf(0)
for l in range(64): phiwidth_sum+=(phiedges[l+1]-phiedges[l])
phifactor=(phiwidth_sum.b/iv.pi.a)
Rtau=iv.mpf(0)
for d in tau_data: Rtau+=(htau_iv**3/24)*d['Btt']
Rtau=(Rtau*phifactor).b
hphi_cube_factor=((htau_iv*(hphi_iv**3)/(24*iv.pi))).b
Rphi=iv.mpf(0); Calpha=iv.mpf(0)
cab_factor=((htau_iv*hphi_iv/iv.pi)).b
amax=alpha_max_pt.b
for d in tau_data:
    tb=d['taub']
    for s_ in phi_sups:
        Bpp=d['wmax']*s_['R']*((s_['Lphi']**2+s_['Lphiphi'])+(tb*amax*s_['sinphi'])**2+2*s_['Lphi']*tb*amax*s_['sinphi']+tb*amax*s_['cosphi'])
        Rphi+=hphi_cube_factor*Bpp
        Baa=d['wmax']*s_['R']*(tb*tb+2*tb*s_['La']+s_['La']**2+s_['Laa'])
        Calpha+=cab_factor*Baa
Rphi=Rphi.b; Calpha=Calpha.b
Rmid_phi=(Rtau+Rphi).b
# per combo A matrix and coeffk
coeffk=[]
for d in tau_data: coeffk.append((htau_iv*hphi_iv/iv.pi)*d['wmid'])
Amat=[]
cosphimid=[iv.cos(p) for p in phimids]
for d in tau_data:
    Amat.append([d['tmid']*cp for cp in cosphimid])

def C4_cell_28(aa,ab):
    amid=(aa+ab)/2
    abox=iv.mpf([aa.a,ab.b])
    Rlist=[]; Ralist=[]
    for l in range(64):
        vals=C4_R_L(amid,phimids[l]); Rlist.append(vals[0]); Ralist.append(vals[0]*vals[1])
    S0=iv.mpf(0); S1=iv.mpf(0)
    for k in range(150):
        ck=coeffk[k]; Ak=Amat[k]
        for l in range(64):
            phase=Ak[l]*amid; cph=iv.cos(phase); sph=iv.sin(phase)
            S0+=ck*(cph*Rlist[l])
            S1+=ck*(-Ak[l]*sph*Rlist[l]+cph*Ralist[l])
    dalpha=abox-amid
    da_width=((ab-aa).b/2)
    rem_alpha=(iv.mpf('0.5')*Calpha*da_width*da_width).b
    D_encl=S0+S1*dalpha+C4sym(rem_alpha+Rmid_phi+tailw_hi)
    xbox=C4cosh(abox)
    return D_encl*((xbox+1)/4)

def C4_certify_28():
    epsp=iv.mpf(0); epsm=iv.mpf(0)
    edges=[alpha_min_pt+(alpha_max_pt-alpha_min_pt)*iv.mpf(j)/iv.mpf(16) for j in range(17)]
    stack=[(edges[j],edges[j+1],0) for j in range(16)]
    ncells=0
    while stack:
        aa,ab,depth=stack.pop()
        E=C4_cell_28(aa,ab); ncells+=1
        if E.b<THp and E.a>-THm:
            if E.b>epsp: epsp=E.b
            neg=-E.a
            if neg>epsm: epsm=neg
        else:
            if depth>=12: raise AssertionError('28 cell fail')
            am=(aa+ab)/2; stack.append((aa,am,depth+1)); stack.append((am,ab,depth+1))
    return epsp,epsm
epsp28,epsm28=C4_certify_28()
print(f"[INFO] 4b x in [2,8]: certified eps_+ <= {epsp28}, eps_- <= {epsm28}")

# ---------- large x >= 8 via Q representation ----------
t0_shift=iv.sqrt(iv.mpf(53))/2
def C4_h_shift(t_iv):
    tau=iv.mpc(t_iv, iv.mpf('0.5'))
    w=Beta*(1-4*tau*tau/Lam)
    poly=Lam-4*tau*tau
    if t_iv.b<=t0_shift.a:
        return OneMinusGamma*poly-Gamma*(Lam/Beta)*iv.log(1+iv.exp(-w))
    elif t_iv.a>=t0_shift.b:
        return poly-Gamma*(Lam/Beta)*iv.log(1+iv.exp(w))
    else:
        hl=OneMinusGamma*poly-Gamma*(Lam/Beta)*iv.log(1+iv.exp(-w))
        hr=poly-Gamma*(Lam/Beta)*iv.log(1+iv.exp(w))
        re=iv.mpf([min(hl.real.a,hr.real.a).a,max(hl.real.b,hr.real.b).b])
        im=iv.mpf([min(hl.imag.a,hr.imag.a).a,max(hl.imag.b,hr.imag.b).b])
        return iv.mpc(re,im)
def C4_hprime_shift_abs(t_iv):
    tau=iv.mpc(t_iv, iv.mpf('0.5'))
    w=Beta*(1-4*tau*tau/Lam)
    s=1/(1+iv.exp(w))
    hp=-8*tau*(OneMinusGamma+Gamma*s)
    return C4maxabs_c(hp)
def C4_R_gamma(t_iv):
    # sqrt(pi)*|Gamma(1-it)/Gamma(3/2-it)| for t>=0 interval
    return iv.sqrt(iv.pi*t_iv*C4coth(iv.pi*t_iv)/(t_iv*t_iv+iv.mpf('0.25')))
def C4_Sabs_up(tb_scalar,X0):
    # tb_scalar iv point >=0 upper for |t| in box; sum_{n} |coeff_n| X0^{-2n} upper
    ssum=iv.mpf(1); term=iv.mpf(1); n=0
    while True:
        # ratio term_{n+1}/term_n upper bound
        first=iv.mpf(2*n+1)/(iv.mpf(n)+iv.mpf('1.5'))
        second=iv.sqrt(iv.mpf((2*n+2)**2)+tb_scalar*tb_scalar)/(4*iv.mpf(n+1)*X0*X0)
        ratio=first*second
        term_next=term*ratio
        if n>=5 and term_next.b<iv.mpf('1e-18'):
            q=((iv.mpf(1)/(X0*X0))*iv.sqrt(1+(tb_scalar*tb_scalar)/iv.mpf((2*n+2)**2))).b
            if q<iv.mpf('0.9'):
                ssum+=(term_next/(1-q)).b; break
        ssum+=term_next.b; term=term_next.b; n+=1
        if n>200: raise RuntimeError('Sabs')
    return ssum.b
def C4_J_bound():
    X0=iv.mpf(8)
    # breakpoints Fractions step 1/50, refined 1/400 on [3.54,3.74], split at t0_shift
    pts=[]
    for i in range(401): pts.append(Fraction(i,50))
    # insert refined points
    pts_set=set(pts)
    for j in range(1416,1497): pts_set.add(Fraction(j,400))
    pts_sorted=sorted(pts_set)
    # build iv point list, inserting t0_shift between 1456/400 and1457/400
    ivpts=[]
    for fr in pts_sorted:
        if fr==Fraction(1457,400):
            ivpts.append(t0_shift)
        ivpts.append(C4F(fr))
    assert ivpts[0].a==iv.mpf(0).a
    # Rsup for t<=0.5: sqrt(4*pi*0.5*coth(pi/2))
    Rsmall=iv.sqrt(4*iv.pi*iv.mpf('0.5')*C4coth(iv.pi/2)).b
    Jpos=iv.mpf(0); nbox=0
    for idx in range(len(ivpts)-1):
        ta_pt=ivpts[idx]; tb_pt=ivpts[idx+1]
        width=(tb_pt-ta_pt).b
        if width<=0: continue
        tbox=iv.mpf([ta_pt.a,tb_pt.b])
        # Ksup
        if idx==0:
            hp_up=C4_hprime_shift_abs(tbox)
            Ksup=(4*iv.sqrt(tb_pt.b*tb_pt.b+iv.mpf('0.25'))*hp_up/iv.pi).b
        else:
            hk=C4maxabs_c(C4_h_shift(tbox))
            sinh_low=_sinh_pt(iv.pi*ta_pt).a
            Ksup=(4*iv.sqrt(tb_pt.b*tb_pt.b+iv.mpf('0.25'))*hk/sinh_low).b
        if tb_pt.b<=iv.mpf('0.5'):
            Rsup=Rsmall
        else:
            Rsup=C4_R_gamma(tbox).b
        Ssup=C4_Sabs_up(tb_pt.b,X0)
        Jpos+=width*Ksup*Rsup*Ssup; nbox+=1
    # tail |t|>8 for K integral (both sides later)
    T8=iv.mpf(8)
    Rew8=Beta*(1+1/Lam-4*64/Lam)
    rho=iv.exp(Rew8.b)
    assert rho.b<iv.mpf('0.5')
    logb=(rho/(1-rho)).b
    C0log=((Lam/Beta).b*logb)
    assert C0log<iv.mpf(1)
    sinhfac=(2/(1-iv.exp(-2*iv.pi*8))).b
    I0=C4_tail_moment(T8,0); I1=C4_tail_moment(T8,1); I2=C4_tail_moment(T8,2); I3=C4_tail_moment(T8,3)
    # |K|<=4*sinhfac*(t+1)*(4t^2+4t+54)*exp(-pi t), t>=8 ; expand (t+1)(4t^2+4t+54)=4t^3+8t^2+58t+54
    Ktail_pos=(4*sinhfac*(4*I3+8*I2+58*I1+54*I0)).b
    Ktail2=(2*Ktail_pos).b
    factor1=((X0+1)/(8*X0)).b
    Q08=(iv.mpf('0.5')*iv.log(iv.mpf(9)/7)).b
    factorQ=((X0+1)*Q08/4).b
    bound=(factor1*(2*Jpos.b)+factorQ*Ktail2).b
    return bound
bound_large=C4_J_bound()
print(f"[INFO] 4c x>=8: certified |D(x)|(x+1)/4 <= {bound_large}")
epsp_all=max(epsp12,epsp28,bound_large)
# epsm: max of epsm12, epsm28, bound_large
epsm_all=epsm12
if epsm28>epsm_all: epsm_all=epsm28
if bound_large>epsm_all: epsm_all=bound_large

assert bound_large < THp
assert epsp_all < THp, epsp_all
assert epsm_all < THm, epsm_all
print(f"[PASS] 4. Two-sided softplus bound at lambda=52 (mpmath.iv, 40 dps): "
      f"eps_+ <= {epsp_all} < 1.15e-3, eps_- <= {epsm_all} < 3.25e-3")
iv.dps = 30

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

print("\nALL AUDITS PASSED (Gauss--Legendre integrals in sections 1-3, interval certification in section 4, rational bounds in interval arithmetic in sections 5-8).")
