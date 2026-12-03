# Erdős #28: Rational certificates

This directory contains the machine-checkable numerical core of the Erdős #28
argument.  Two exact rational certificates are generated for `λ = 6` and
`λ = 8`, and an independent verifier checks them in rigorous interval
arithmetic (`mpmath.iv`, 20 decimal digits) using exact integer/rational
arithmetic (`fractions.Fraction`) for the algebraic PSD part.  The verifier
does **not** import `numpy` or `scipy`.

## Files

| File | Purpose |
|------|---------|
| `generate_certificates.py` | Builds `cert_lam6.json` and `cert_lam8.json` (needs `numpy`, `scipy`, `sympy`) |
| `verify_certificates_iv.py` | Independent verifier (needs only `mpmath`) |
| `cert_lam6.json` | Certificate for Theorem A (`λ = 6`) |
| `cert_lam8.json` | Certificates for Theorems B1, B2, C (`λ = 8`) |

## Certificate content

For the uniform partition `z_k = k/6`, `k = 0..72`, with the exponential tail
`exp(-(z - 12)/2)` for `z ≥ 12`, a certificate stores:

- the exact Bernstein coefficients `b4`, `b2` of the second-derivative
  remainder;
- a rational Gram factor `Q_int / Q_scale`, so that
  `P = Q_rat Q_ratᵀ` is positive semidefinite by construction;
- rational coefficients `c_int / c_scale` and rates `beta_int / beta_scale`
  of the exponential minorant `L(Δ) = Σ c_k exp(-β_k Δ)`.

## Verification

All six pillars pass for both certificates:

| Pillar | Check | `λ = 6` | `λ = 8` |
|--------|-------|---------|---------|
| 1 | Exact PSD `P = Q Qᵀ` over `ℤ` | passed | passed |
| 2 | `M_nodes - δ_iv - P_rat > 0` at all `73 × 73` nodes | passed (`2.94e-06`) | passed (`1.84e-06`) |
| 3 | Rigorous `w_hat`, `B_rig` | passed | passed |
| 4 | Analytic `H_*'(Δ) < 0` on `(0, ∞)` | passed | passed |
| 5 | `H_*(Δ) > L(Δ)` on `(0, ∞)` | passed | passed |
| 6 | Spectral inequality `2α L̂(ω) > RHS(ω)` | Theorem A | Theorems B1, B2, C |

Theorem data checked by Pillar 6:

| Theorem | `eq_A` | `eq_C` | `alpha` |
|---------|--------|--------|---------|
| A | 24 | 30 | `219/40` |
| B1 | 48 | 84 | `229/25` |
| B2 | 48 | `8379/100` | `18307/2000` |
| C | 62 | 140 | `1183/100` |

## Reproduction

From this directory:

```powershell
uv venv .venv
uv pip install --python .venv\Scripts\python.exe numpy scipy sympy mpmath

.venv\Scripts\python.exe generate_certificates.py
.venv\Scripts\python.exe verify_certificates_iv.py all
```

Individual certificates can be verified with `lam6` or `lam8` instead of `all`.
Generation takes about 22 seconds; verification takes about 45 seconds per
certificate.

## SHA-256 hashes

The hashes below refer to the files in this directory:

```
d964c9f1112918651d7aae30676e5a92a7a1be5f984681bf63c29d22b3a264b3  cert_lam6.json
afc0f392beb39d3885ec36bfb96a590893892fea89fcea957530a403e4d20a67  cert_lam8.json
2c61d8d94f0842ebdad0b479255820cfb3d489878d7f2b526b2f83845cc981e2  verify_certificates_iv.py
ccd9b216cef1e513c6a799d61e0fd2385ec19fc66de57afb2ae331671c1602cd  generate_certificates.py
```

`Q_int` may differ in the last digit (`±1` at `10^-6`) between BLAS/LAPACK
versions; the verifier does not depend on that choice, since every check is
performed against the stored rational data.
