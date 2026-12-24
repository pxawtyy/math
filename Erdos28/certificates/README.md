# Erdos #28 verification certificates and scripts

This directory contains the machine-checkable numerical verification suites
for the Erdős #28 research program.  All scripts use exact rational/integer
arithmetic and/or rigorous interval arithmetic (`mpmath.iv`, `SymPy QQ`,
exact `Fraction`, and small C11/OpenMP or C11 helpers), with no `float64`
operations in the certification paths.

All manuscript verification scripts and certificates live here, grouped by
the manuscript or topic they support, mirroring `Erdos28/papers/`.  The
manuscript directories contain only the LaTeX sources and compiled PDFs.

| Directory | Manuscript / topic | Files | Notes |
|-----------|--------------------|-------|-------|
| `paper1/` | `papers/paper1/main.tex` | 6 | Sándor critical intervals and copositive certificates; see [`paper1/README.md`](paper1/README.md) |
| `paper2/` | `papers/paper2/paper2.tex` | 1 | Copositive deficit decay verifier |
| `paper3/` | `papers/paper3/paper3.tex` | 1 | Algebraic independence / Mahler verifier |
| `paper4/` | `papers/paper4/paper4.tex` | 1 | Hasse–Schmidt hypertranscendence verifier |
| `paper5/` | `papers/paper5/paper5.tex` | 54 | Periodic Mahler coefficients, hypertranscendence, orbit graphs, holes, M10–M18, Jelonek M17, 3-AP peeling, Step 3 layers, $M=11$ Galois |
| `paper6/` | `papers/paper6/paper6.tex` | 8 | Laplace-SOS, spherical ceiling, degree-6 copositive and spherical-infinity certificates |
| `paper7/` | `papers/paper7/paper7.tex` | 1 | Effective $R_{624}$ obstruction |
| `paper8/` | `papers/paper8/paper8.tex` | 1 | Witt-carry rigidity verifier |
| `paper9/` | `papers/paper9/paper9.tex` | 7 | Rational verifier, 22 SOS thresholds ($h=4\text{--}13$), sparse optimal families $P_h^\star, P_h^\sharp$ ($h=14\text{--}16, 20\text{--}32$) and order-3 PDS/abelian/cyclotomic barriers |
| `paper10/` | `papers/paper10/paper10.tex` | 1 | Sparse free $2A$, de Bruijn and 2-DFAO verifier |
| `paper11/` | `papers/paper11/paper11.tex` | 6 | Ordered thresholds and asymptotic 1-tiling spectral/unconditional bounds |
| `paper12/` | `papers/paper12/paper12.tex` | 24 | Regime II, Laguerre excision, $Q_3$ barriers, quartic phase, scale decoupling, hereditary phase promotion and Three-Corner Triangle refinements |
| `barriers/` | `papers/barriers/barriers.tex` | 10 | Barriers to $R_{2,m} \ge 8$ in $\mathbb{Z}/m\mathbb{Z}$ (incl. $P_2+Q^2$ conservation and Paley-root folding) |
| `bh_finite_records/` | `papers/bh_finite_records/` | 2 | Exact autoconvolution and finite $B_h[g]$ records (compiles embedded C11/OpenMP) |
| `erdos_fuchs_polya/` | `papers/erdos_fuchs_polya/` | 1 | Sharp quantitative Erdős–Fuchs constants |
| `just_basis_16473/` | `papers/just_basis_16473/` | 1 | Explicit order-2 basis below $16{,}473$ |
| `rp2_upper_64/` | `papers/rp2_upper_64/` | 1 | Elementary bound $R_{p^2} \le 64$ via Jacobsthal parabolas |
| `upper_bound_82/` | `papers/upper_bound_82/` | 2 | $R_m \le 82$ and asymptotic $R_m \le 80$ (compiles embedded C11) |
| `upper_bound_84/` | `papers/upper_bound_84/` | 1 | $R_m \le 86$ and $\limsup R_m \le 84$ |

Each group also keeps its manuscript-specific JSON certificates and generators
in the same directory.

## Running

From the repository root:

```powershell
python Erdos28/certificates/<group>/<script>.py
```

The scripts resolve sibling JSON certificates and sibling Python imports
relative to their own directory, so the working directory does not need to be
changed.  Dependencies vary by script: most need `sympy` and `mpmath`;
`paper1/generate_certificates.py` also needs `numpy` and `scipy`;
`barriers/verify_barriers_pd_extra.py --cpsat` needs OR-Tools;
`bh_finite_records/verify_bh_finite_records.py` and
`upper_bound_82/verify_upper_bound_82.py` invoke `gcc` on embedded C sources in
a temporary directory.

## Directory contents

### `paper1/` — Sándor certificates (6 files)

`cert_lam6.json`, `cert_lam8.json`, `cert_lam20.json`, `cert_lam44.json`,
`generate_certificates.py`, `verify_certificates_iv.py`.
See [`paper1/README.md`](paper1/README.md) for the certificate format, pillar
checks, SHA-256 hashes and reproduction commands.

### `paper2/` — Paper 2 verifier (1 file)

`verify_paper2.py`.

### `paper3/` — Paper 3 verifier (1 file)

`verify_modular.py`.

### `paper4/` — Paper 4 verifier (1 file)

`verify_paper4.py`.

### `paper5/` — Paper 5 verifiers (54 files)

All files are self-contained Python verifiers/scanners (with a few sibling
imports inside this directory):

- Main audits, scans and closure: `verify_paper5.py`, `verify_paper5_extra.py`,
  `verify_paper5_closure.py`, `verify_paper5_m2_ind.py`, `free2A_scan3.py`,
  `free2A_scan4.py`
- Orbit/graph and recurrence: `verify_paper5_orbit_graph.py`,
  `verify_paper5_orbit_dual.py`, `verify_paper5_reciprocal_trace.py`,
  `verify_paper5_singer_obstruction.py`, `verify_paper5_jacobi.py`,
  `verify_paper5_composite.py`, `verify_paper5_rotation.py`,
  `verify_paper5_divisors.py`, `verify_paper5_m11_vosper.py`,
  `verify_paper5_m12.py`, `verify_paper5_m14_descent.py`,
  `verify_paper5_m2a.py`, `verify_paper5_m8_ramification.py`,
  `verify_paper5_m10.py`, `verify_paper5_m10_complete.py`,
  `verify_paper5_m10_d1.py`, `verify_paper5_m10_d4.py`,
  `verify_paper5_m10_orbit.py`
- Holes and moment/reset arguments: `verify_paper5_even_holes.py`,
  `verify_paper5_odd_holes.py`, `verify_paper5_two_holes_degree.py`,
  `verify_paper5_two_holes_transcendence.py`,
  `verify_paper5_populated_pairs.py`, `verify_paper5_reduced_observation.py`,
  `verify_paper5_prime_power_moments.py`, `verify_paper5_recurrent_poles.py`,
  `verify_paper5_scale_reset.py`, `verify_paper5_cyclotomic_reset.py`,
  `verify_paper5_dyadic_mahler.py`
- Hypertranscendence and M15–M18: `verify_paper5_m5_hypertrans.py`,
  `verify_paper5_m5_weight2_hypertrans.py`,
  `verify_paper5_m5_weight3_hypertrans.py`,
  `verify_paper5_weight_M_minus_3.py`, `verify_paper5_all_k_hypertrans.py`,
  `verify_paper5_peeling_step3.py`, `verify_paper5_m11_galois.py` (embeds a C11
  Macaulay/DDF engine compiled with `gcc` in a temporary directory),
  `verify_paper5_m15.py`, `verify_paper5_m16.py`, `verify_m16_forward.py`,
  `verify_m17_rank.py`, `verify_paper5_m17_jelonek.py`,
  `verify_paper5_scalar_descent.py`,
  `verify_m18_audit.py`, `verify_m18_five.py`, `verify_m18_six.py`,
  `verify_m18_six_complete.py`, `verify_m18_three_moments.py`,
  `verify_m18_contact.py`

Note: `verify_paper5_prime_power_moments.py` and
`verify_paper5_reduced_observation.py` import
`verify_paper5_generic_irregular_holes`, which is tracked alongside them in
this directory. All sibling imports resolve inside this directory: `free2A_scan3.py` →
`verify_paper5.py`, `free2A_scan4.py` → `free2A_scan3.py`,
`verify_paper5_extra.py` → `verify_paper5.py`, `verify_m16_forward.py` →
`verify_paper5_m16.py`, `verify_paper5_m10_orbit.py` →
`verify_paper5_m14_descent.py`, and
`verify_paper5_two_holes_transcendence.py` →
`verify_paper5_two_holes_degree.py`.

### `paper6/` — Paper 6 verifiers and certificates (8 files)

`verify_laplace_sos.py`, `verify_spherical_ceiling.py`,
`verify_deg6_copositive.py`, `cert_deg6_N120.json`,
`generate_deg6_cert.py`, `verify_spherical_inf_iv.py`,
`cert_spherical_inf.json`, `generate_spherical_inf_cert.py`.

### `paper7/` — Paper 7 verifier (1 file)

`verify_r624_effective.py`.

### `paper8/` — Paper 8 verifier (1 file)

`verify_paper8.py`.

### `paper9/` — Paper 9 verifiers (7 files)

`verify_paper9.py`, `verify_paper9_sos_thresholds.py`,
`verify_paper9_sparse_family.py`, `verify_order3_gluing_and_barriers.py`,
`verify_order3_pds_barrier.py`, `verify_order3_pds_cyclotomic.py`,
`verify_order3_pds_all_abelian.py`.

### `paper10/` — Paper 10 verifier (1 file)

`verify_paper10.py`.

### `paper11/` — Paper 11 verifiers (6 files)

`verify_paper11.py`, `verify_m0_ord3.py`, `verify_tiling_cross_uniq.py`,
`verify_tiling_k9_uncond.py`, `verify_tiling_c1_uncond.py`,
`verify_tiling_zero_reg.py`.

### `paper12/` — Paper 12 verifiers (24 files)

- Regime II and structural closure: `verify_paper12_r1_r10.py`,
  `verify_paper12_closure.py`, `verify_paper12_kashin_iv.py`,
  `verify_paper12_hereditary_phases.py`,
  `verify_paper12_triangle_refinement.py`,
  `verify_paper12_cd_ule_resonance.py`, `verify_paper12_cross_scale_a3.py`,
  `verify_laguerre_excision.py`, `verify_laguerre_shift_q2plus.py`,
  `verify_mk_profile_lock_iv.py`, `verify_scale_decoupling.py`,
  `verify_regime2_c5_qblock.py`, `verify_chain_k4_k5.py`,
  `verify_chain_zeroreg.py`
- $Q_3$ and barrier analyses: `verify_q3_approx_subgroup.py`,
  `verify_q3_b20_cantor.py`, `verify_q3_bohr1d.py`, `verify_q3_dscov.py`,
  `verify_q3_perm_mh_b21.py`, `verify_q3_regime2.py`,
  `verify_q3_stanley_b19.py`
- Quartic phase and slice/Rademacher identities: `verify_quartic_4wave.py`,
  `verify_quartic_phase.py`, `verify_slice_l4_rademacher.py`

### `barriers/` — Barriers manuscript verifiers (10 files)

`verify_barriers.py`, `verify_barriers_closure.py`,
`verify_barriers_conservation.py`,
`verify_barriers_parity_paley.py`, `verify_barriers_pd_extra.py`,
`verify_barriers_r1_r10.py`, `verify_barriers_r11_r18.py`,
`verify_clipped_kurtosis_iv.py`, `verify_clipped_kurtosis_2d_iv.py`,
`verify_phase_doubling_pd.py`.

### `bh_finite_records/` — $B_h[g]$ records (2 files)

`verify_bh_finite_records.py` (compiles an embedded C11/OpenMP branch-and-bound
engine with `gcc` in a temporary directory) and
`verify_bh_higher_records.py`.

### `erdos_fuchs_polya/` — Erdős–Fuchs constants (1 file)

`verify_erdos_fuchs_polya.py`.

### `just_basis_16473/` — Explicit order-2 basis (1 file)

`verify_just_basis_16473.py`.

### `rp2_upper_64/` — $R_{p^2} \le 64$ (1 file)

`verify_rp2_upper_64.py`.

### `upper_bound_82/` — Upper bound 82/80 (2 files)

`verify_upper_bound_82.py`, `verify_upper_bound_82_80.py` (the latter imports
`verify_upper_bound_82` from this directory; `verify_upper_bound_82.py`
compiles an embedded C11 certifier with `gcc` in a temporary directory).

### `upper_bound_84/` — Upper bound 84 (1 file)

`verify_upper_bound_84.py`.

## Line endings and hashes

`.gitattributes` pins LF line endings for all Python, JSON and Markdown files
under `Erdos28/certificates/`, so the SHA-256 hashes recorded in
[`paper1/README.md`](paper1/README.md) refer to the same bytes on every
platform.
