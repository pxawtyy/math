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

## Manuscripts

All **19 manuscript directories** (12 numbered papers + 7 thematic manuscripts)
live under [`papers/`](papers/README.md). Each directory contains the LaTeX
source and compiled PDF; all verification scripts and certificates live under
[`certificates/`](certificates/README.md), grouped by manuscript/topic. See
[`papers/README.md`](papers/README.md) for the full index and topics.

Rebuild any manuscript with Tectonic from the repository root, e.g.:

```powershell
tectonic -X compile Erdos28/papers/paper12/paper12.tex
```

## Verification

The zero-`float64` numerical verification scripts and their exact/interval
certificates live in `certificates/`, grouped by manuscript/topic (for example
`certificates/paper1/`, `certificates/paper5/`, `certificates/paper12/`,
`certificates/barriers/`, `certificates/upper_bound_82/`).  They use `SymPy QQ`,
Sturm chains, exact integer arithmetic, and `mpmath.iv` at 30–60 dps. See
[`certificates/README.md`](certificates/README.md) for the full index, and
[`certificates/paper1/README.md`](certificates/paper1/README.md) for the Sándor
and $\lambda = 6, 8, 20, 44$ certificates.
