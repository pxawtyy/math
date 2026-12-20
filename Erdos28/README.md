# Erdős #28 (`Erdos28/`)

A research program attacking the **Erdős–Turán Conjecture** (Erdős Problem
#28), its finite-group analogue (Ruzsa's number $R_{2,m} \ge 8$), and
Mahler/Hasse–Schmidt transcendence of additive-basis generating series in
$\mathbb{F}_p[[x]]$.

```powershell
lake build Erdos28
```

## Lean 4 modules (`All.lean` + 11 modules, 0 `sorry`)

| Module | Main content |
|--------|--------------|
| `QuadrupleIdentities.lean` | Exact quadruple identities `(I₁)` and `(I₂)` over `Finset ℕ` and pointwise polynomial identities for `K = 5, 7, 9` |
| `ContinuousKernel.lean` | Kernels `K_A`, `K_B`, `M_λ`, `M̃_λ`, PSD Gram representations, and 2D-to-1D interpolation reduction |
| `WindowReduction.lean` | Window integrand sign change, antiderivative of `s² e^{-s}`, and lower-tail exponential bound |
| `SpectralContradiction.lean` | Master spectral contradiction lemma and exact rational gaps (Theorems A, B1, B2, C) |
| `HyperbolicHierarchy.lean` | Algebraic core of the hyperbolic involution $\mathcal{J}$ and odd spherical hierarchy (`paper6`) |
| `PolarExcision.lean` | Polar-arc excision and Laguerre positivity core (`paper7`) |
| `OrderThreeCyclic.lean`, `CyclicLaguerre.lean`, `SumsetReduction.lean` | Finite abelian Laguerre master theorem and universal sumset reduction (`paper9`) |
| `ScaleDecoupling.lean`, `QuarticPhase.lean` | Multi-scale decoupling and quartic phase rigidity (`paper12`) |

## Verification

The zero-`float64` numerical verification scripts and their exact/interval
certificates live in `certificates/` (`SymPy QQ`, Sturm chains, exact integer
arithmetic, and `mpmath.iv` at 30–60 dps). See
[`certificates/README.md`](certificates/README.md) for the Sándor and
$\lambda = 6, 8, 20, 44$ certificates and the full list of verifiers.

## Manuscripts (19 manuscript directories, author: Michael Kuwahara)

| # | Directory | Topic / Headline Results |
|---|-----------|--------------------------|
| 1 | `paper/` | Copositive $\limsup r_A \ge 8$ and $\ge 6$ up to exception density $1/4$ (partially superseded by #6) |
| 2 | `paper2/` | Exponential decay of copositive deficit and $\pi/2$ optimality (partially superseded by #6) |
| 3 | `paper3/` | Algebraic independence and non-$k$-Mahlerianity of additive-basis series over $\mathbb{F}_p[[x]]$ |
| 4 | `paper4/` | Hasse–Schmidt hypertranscendence of Mahler functions in positive characteristic |
| 5 | `paper5/` | Periodic coefficients, mixed zeros, and free $2A$: complete $M=2,3,4$ ($15/15$ in $M=4$) & odd weight-$1$ hypertranscendence, $M=4k$ families, and $Q=1$ cyclotomic unit rigidity |
| 6 | `paper6/` | Hyperbolic involution $\mathcal{J}$, purely PSD linear variance ($c_* = \frac{17401}{16000}$, Sándor constant $2.08572\sqrt{u}$), universal non-spherical PSD ceiling $2 - \frac{3}{2\pi} < 1.52254$, and $H^4(\mathbb{D})$ flatness |
| 7 | `paper7/` | Master Laguerre Theorem for higher-order bases ($c_h = 1 - \binom{h}{\lfloor h/2\rfloor}^{-1}$), irrational Bohr obstructions, and $R_{624}$ rigidity |
| 8 | `paper8/` | Witt-carry rigidity in $W_2(\mathbb{F}_3)[[x]]$ and non-$3$-automaticity of order-$3$ bases |
| 9 | `paper9/` | Finite abelian Laguerre Master Theorem: $m_0(3) = 142{,}587$, $m_0(4) \le 2{,}866{,}673$, ordered $m_0'(4) \le 4{,}153{,}803$ |
| 10 | `paper10/` | Sparse free $2A$, de Bruijn sequences, and $2$-DFAOs |
| 11 | `paper11/` | Unconditional zero-regularity proof of $\limsup r_A(n) \ge 10$ for all asymptotic $1$-tilings in $\mathbb{N}$ |
| 12 | `paper12/` | Regime II ($1 \le R_{h,A} \le 4$): sharp Christoffel–Laguerre excision ($e^{-h}$), $0.721$-bit Hölder–Rényi entropy, Lasserre-2/3/4 classification, Bernstein–Laguerre duality, Radau–Laguerre holographic recovery, and mod-$3$ phase locking ($h \ge 4$) |
| B | `barriers/` | Barriers to $R_{2,m} \ge 8$ in $\mathbb{Z}/m\mathbb{Z}$: witnesses to $m = 185$ (prime $m = 151$, $R_{127}=R_{133}=6$), fixed-density $\mathcal{J}_{\mathrm{PD}}^*$ refuting Barrier #15-$\varepsilon$, global refutation of Barriers #16/#17, $m \ge 7$ torus concentration, $7{,}477+$ cyclic subgroups UNSAT ($m \le 1000$) + $|H|=3$ closures |
| — | `bh_finite_records/` | Exact autoconvolution bounds and new finite $B_h[g]$ records ($3 \le h \le 6$) |
| — | `erdos_fuchs_polya/` | Sharp quantitative Erdős–Fuchs constants for all orders via optimal power-Fejér mixtures |
| — | `just_basis_16473/` | Explicit order-2 additive basis with quadratic representation average below $16{,}473$ |
| — | `rp2_upper_64/` | Elementary bound $R_{p^2} \le 64$ via complementary Jacobsthal parabolas in $\mathbb{Z}/p^2\mathbb{Z}$ |
| — | `upper_bound_82/` | Unconditional upper bound $R_m \le 82$ and explicit asymptotic bound $R_m \le 80$ for the Ruzsa number |
| — | `upper_bound_84/` | Improved uniform upper bound on the Ruzsa number: $R_m \le 86$ and $\limsup_{m\to\infty} R_m \le 84$ |

Rebuild any manuscript with Tectonic, e.g.:

```powershell
tectonic -X compile Erdos28/paper12/paper12.tex
```
