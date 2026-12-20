# Lean 4 + Mathlib Formalizations

A monorepo of independent Lean 4 (v4.36.0) + Mathlib (v4.36.0) formalization
projects, all checked with **zero `sorry`**, **zero `native_decide`**, and only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Projects

| Project | Directory | Root module | Summary |
|---------|-----------|-------------|---------|
| Černý conjecture | `Cerny/` | `Cerny` (`Cerny/Cerny.lean`) | Structural, combinatorial, and spectral theory of the Černý conjecture: 34 modules with the main partial and structural bounds ([README](Cerny/README.md)) |
| Erdős #28 (Erdős–Turán conjecture) | `Erdos28/` | `Erdos28.All` (`Erdos28/All.lean`) | 19 manuscripts (12 numbered + 7 thematic), 11 Lean 4 modules (0 `sorry`), and zero-`float64` interval/symbolic certificates ([README](Erdos28/README.md)) |
| Erdős #41 (Riesz energy & $B_h[g]$ sets) | `Erdos41/` | — | Manuscript and exact rational/high-precision verifiers for Riesz energy and $B_{2k}[g]$ sets ([README](Erdos41/README.md)) |
| Erdős #128 (sparse halves) | `Erdos128/` | — | Manuscript and zero-residual certificate for $\beta(G) < 1/40$ ([README](Erdos128/README.md)) |
| Erdős #159 ($R(C_4,K_n)$) | `Erdos159/` | `Erdos159.All` (`Erdos159/All.lean`) | 26 proof modules + `All` + `AxiomCheck` (0 `sorry`) and graph-search experiments ([README](Erdos159/README.md)) |

## Repository layout

```text
.
├── Cerny/                  # Černý conjecture library
│   ├── README.md
│   ├── Cerny.lean          # root module importing the 34 modules
│   └── Cerny/              # 34 modules
├── Erdos28/                # Erdős #28 library, manuscripts & certificates
│   ├── README.md
│   ├── All.lean            # root module importing the 11 Lean 4 modules (0 sorry)
│   ├── QuadrupleIdentities.lean, ContinuousKernel.lean, WindowReduction.lean, SpectralContradiction.lean
│   ├── HyperbolicHierarchy.lean, PolarExcision.lean, OrderThreeCyclic.lean
│   ├── CyclicLaguerre.lean, SumsetReduction.lean, ScaleDecoupling.lean, QuarticPhase.lean
│   ├── certificates/       # zero-float64 verifiers (SymPy QQ + mpmath.iv 30-60 dps)
│   ├── paper/ .. paper12/  # 12 numbered research manuscripts
│   └── barriers/, bh_finite_records/, erdos_fuchs_polya/,
│       just_basis_16473/, rp2_upper_64/, upper_bound_82/, upper_bound_84/
├── Erdos41/                # Erdős #41 Riesz energy manuscript & verifiers
│   ├── README.md
│   ├── paper/
│   └── verification/
├── Erdos128/               # Erdős #128 sparse halves manuscript & certificate
│   ├── README.md
│   ├── paper/
│   └── verification/
├── Erdos159/               # Erdős #159 Lean library & graph experiments
│   ├── README.md
│   ├── All.lean, AxiomCheck.lean, 26 proof modules
│   └── experiments/{subL,subM}/{src,data,logs,results}/
├── AGENTS.md
├── lakefile.toml
├── lean-toolchain
├── lake-manifest.json
└── README.md
```

Each Lean project keeps its root module inside its own directory; there are no
project `.lean` files at the repository root.

## Building

```powershell
lake build            # all default targets: Cerny, Erdos28, Erdos159
lake build Cerny      # Černý conjecture only
lake build Erdos28    # Erdős #28 only
lake build Erdos159   # Erdős #159 only
```

## Verification

- **Erdos28**: see [`Erdos28/certificates/README.md`](Erdos28/certificates/README.md)
  for the zero-`float64` certificate verifiers (`SymPy QQ`, Sturm chains,
  exact integer arithmetic, `mpmath.iv` 30–60 dps).
- **Erdos128**:

  ```powershell
  python Erdos128/verification/verify_zero_residual_1_40.py Erdos128/verification/erdos128_1_40_cert_zero.json --from-scratch
  ```

- **Erdos41**:

  ```powershell
  python Erdos41/verification/verify_riesz_b3.py
  python Erdos41/verification/verify_b2k_even.py
  ```

- **Erdos159 experiments**: see
  [`Erdos159/experiments/README.md`](Erdos159/experiments/README.md).

## AI Disclosure

This repository and its accompanying manuscripts were developed with the
assistance of generative AI systems (Gemini) for mathematical exploration,
Python/C/Lean 4 code drafting, and LaTeX editing. All mathematical proofs,
code, and references were reviewed by the author, and every numerical
inequality is independently certified without `float64` via the verification
scripts under `Erdos28/certificates/`, `Erdos128/verification/`, and
`Erdos41/verification/`.
