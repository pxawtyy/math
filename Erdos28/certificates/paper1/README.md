# Erdős #28 / Sándor certificates

> Paper 1 verification suite; see [`../README.md`](../README.md) for the other
> Erdos #28 certificate groups.

This directory contains the machine-checkable numerical core of the Erdős #28
argument together with the certificates for the Sándor (2008) critical
intervals.  Exact rational certificates are stored for `λ = 6, 8, 20, 44`, and
an independent verifier checks them in rigorous interval arithmetic
(`mpmath.iv`, 20 decimal digits) using exact integer/rational arithmetic
(`fractions.Fraction`) for the algebraic PSD part.  The verifier does **not**
import `numpy` or `scipy`.  These certificates support the Sándor corollary in
`Erdos28/papers/paper1/main.tex`, which eliminates the critical windows for
`t = 2,...,6`.

## Files

| File | Purpose |
|------|---------|
| `generate_certificates.py` | Builds `cert_lam6.json` and `cert_lam8.json` (needs `numpy`, `scipy`, `sympy`) |
| `verify_certificates_iv.py` | Independent verifier (needs only `mpmath`) |
| `cert_lam6.json` | Certificate for Theorem A (`λ = 6`) |
| `cert_lam8.json` | Certificates for Theorems B1, B2, C (`λ = 8`) |
| `cert_lam20.json` | Sándor critical intervals `t = 2, 3` (`λ = 20`) |
| `cert_lam44.json` | Sándor critical intervals `t = 4, 5, 6` (`λ = 44`) |

## Certificate content

For the uniform partition `z_k = k h`, `k = 0..N`, with the exponential tail
`exp(-(z - 12)/2)` for `z ≥ 12`, a certificate stores:

- the exact Bernstein coefficients `b4`, `b2` of the second-derivative
  remainder;
- a rational Gram factor `Q_int / Q_scale`, so that
  `P = Q_rat Q_ratᵀ` is positive semidefinite by construction;
- rational coefficients `c_int / c_scale` and rates `beta_int / beta_scale`
  of the exponential minorant `L(Δ) = Σ c_k exp(-β_k Δ)`.

The `λ = 6, 8` certificates use `N = 72`, `h = 1/6`; the Sándor certificates use
`(λ = 20, N = 96, h = 1/8)` and `(λ = 44, N = 216, h = 1/18)`.  The `λ = 20, 44`
minorants use a dense geometric grid of exponents (`β_1 = 1/2`, ratio `1.005` up
to `β = 100`, then ratio `1.05` up to `β = 1500`) fitted on a grid that includes
the interpolation knots `Δ_k = 4 artanh(e^{-z_k})`.

Provenance of `cert_lam20.json` and `cert_lam44.json`: the Gram factors were
produced with the same scheme as `cert_lam6/8`, using the one-sided Peano bound
`δ = (h²/8)(sup max(0,∂_zz) + sup max(0,∂_ww))` that Pillar 2 now checks, and
then re-minorising `c_int/beta_int` at relative margins `3·10^{-4}` and
`2.5·10^{-5}` respectively.  The bundled `generate_certificates.py` reproduces
`cert_lam6/8`; the Sándor certificates are archived as verified data and are
checked by the same `verify_certificates_iv.py`.

## Verification

All six pillars pass for all certificates:

| Pillar | Check |
|--------|-------|
| 1 | Exact PSD `P = Q Qᵀ` over `ℤ` |
| 2 | `M_nodes - δ_iv - P_rat > 0` at all `(N+1)²` nodes, with a one-sided Peano bound `δ = (h²/8)(sup max(0,∂_zz) + sup max(0,∂_ww))` |
| 3 | Rigorous `w_hat`, `B_rig` (trapezoid `m = 400` subintervals per cell) |
| 4 | Analytic `H_*'(Δ) < 0` on `(0, ∞)` |
| 5 | `H_*(Δ) > L(Δ)` on `(0, ∞)` |
| 6 | Spectral inequality `2α L̂(ω) > RHS(ω)` |

Representative results (20-digit interval arithmetic):

| Certificate | min Pillar-2 slack | `B_rig` | `L0` | time |
|-------------|--------------------|---------|------|------|
| `cert_lam6.json` | `2.94e-06` | `4.82453` | `6.890464` | 37 s |
| `cert_lam8.json` | `1.84e-06` | `6.89235` | `8.237807` | 37 s |
| `cert_lam20.json` | `5.02e-05` | `18.97835` | `13.678800` | 75 s |
| `cert_lam44.json` | `1.95e-05` | `42.99354` | `20.597237` | 1760 s |

The `λ = 44` run needs `755 531` bisection cells in Pillar 5 (the minorant is
very tight in order to reach the `t = 6` threshold); this is the only expensive
step.

### Theorem data checked by Pillar 6 (Erdős #28)

| Theorem | `eq_A` | `eq_C` | `alpha` |
|---------|--------|--------|---------|
| A | 24 | 30 | `219/40` |
| B1 | 48 | 84 | `229/25` |
| B2 | 48 | `8379/100` | `18307/2000` |
| C | 62 | 140 | `1183/100` |

### Sándor critical intervals (Pillar 6)

Critical case `u_t = t(t+1)`, `v_t = (t+1)(t+2)`, `μ_t = (t+1)² - 1/2`, with
`A_t(λ) = 2(λ-1)(t+1)² - λ` and `C_t(λ) = (λ-1) t (t+1)² (t+2)`:

| `t` | `μ_t` | `λ` | `A_t` | `C_t` | `alpha` | Pillar-6 `min_gap` |
|-----|-------|-----|-------|-------|---------|--------------------|
| 2 | `17/2` | 20 | 322 | 1368 | `3698/100` | `4.21e-02` |
| 3 | `31/2` | 20 | 588 | 4560 | `33763/500` | `3.06e-03` |
| 4 | `49/2` | 44 | 2106 | 25800 | `160623/1000` | `2.58e-01` |
| 5 | `71/2` | 44 | 3052 | 54180 | `232765/1000` | `1.63e-02` |
| 6 | `97/2` | 44 | 4170 | 101136 | `318018/1000` | `2.45e-02` |

In every case `alpha² < C_t` with exact rational slack, and the minimum of the
Pillar-6 gap over `ω ∈ [0,∞)` occurs at `ω = 0`.

## Reproduction

From this directory:

```powershell
uv venv .venv
uv pip install --python .venv\Scripts\python.exe numpy scipy sympy mpmath

.venv\Scripts\python.exe generate_certificates.py
.venv\Scripts\python.exe verify_certificates_iv.py all
```

Individual groups can be verified with `lam6`, `lam8`, or `sandor` instead of
`all`.  Generation of `cert_lam6/8` takes about 22 seconds; verification of
`lam6`/`lam8` takes about 37 seconds each, `lam20` about 75 seconds, and
`lam44` about 30 minutes.

## SHA-256 hashes

The hashes below refer to the files in this directory:

```
d964c9f1112918651d7aae30676e5a92a7a1be5f984681bf63c29d22b3a264b3  cert_lam6.json
afc0f392beb39d3885ec36bfb96a590893892fea89fcea957530a403e4d20a67  cert_lam8.json
1dc0b451cf8ddccaebc519dc6e06d305b4fc71a2a03dbfa990a9ee82c7b1064f  cert_lam20.json
7b007102eba717edd88b81cbeb49239fd67b467448e7800010dc791411015c63  cert_lam44.json
8dda8f7887ca942cf7ff26ee553522480c037d6d11b7528b44066d72c8585eb7  verify_certificates_iv.py
7c0776d5aa7ae3e3b1ef1666e7dbe636baf5cbc42a7fc5c83e232215ebb1db8e  generate_certificates.py
```

`Q_int` may differ in the last digit (`±1` at `10^-6`) between BLAS/LAPACK
versions; the verifier does not depend on that choice, since every check is
performed against the stored rational data.
