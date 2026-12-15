# Lean 4 + Mathlib Formalizations

A monorepo of independent Lean 4 (v4.36.0) + Mathlib (v4.36.0) formalization
projects, all checked with **zero `sorry`**, **zero `native_decide`**, and only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Projects

| Project | Directory | Root module | Summary |
|---------|-----------|-------------|---------|
| Černý conjecture | `Cerny/` | `Cerny` (`Cerny/Cerny.lean`) | Structural, combinatorial, and spectral theory of the Černý conjecture: 34 modules with the main partial and structural bounds |
| Erdős #28 (Erdős–Turán conjecture) | `Erdos28/` | `Erdos28.All` (`Erdos28/All.lean`) | 13 manuscripts (205+ pp.), 11 Lean 4 modules (0 `sorry`), and zero-`float64` interval/symbolic certificates (`mpmath.iv` 30–60 dps + `SymPy QQ`) |
| Erdős #41 (Riesz energy & $B_h[g]$ sets) | `Erdos41/` | — | Manuscript (`Erdos41/paper/main.tex`) and exact rational verifiers for Riesz energy and $B_{2k}[g]$ sets |

## Repository layout

```text
.
├── Cerny/                  # Černý conjecture library
│   ├── Cerny.lean          # root module importing the 34 modules
│   └── Cerny/              # 34 modules
├── Erdos28/                # Erdős #28 library, 13 manuscripts & certificates
│   ├── All.lean            # root module importing the 11 Lean 4 modules (0 sorry)
│   ├── QuadrupleIdentities.lean, ContinuousKernel.lean, WindowReduction.lean, SpectralContradiction.lean
│   ├── HyperbolicHierarchy.lean, PolarExcision.lean, OrderThreeCyclic.lean
│   ├── CyclicLaguerre.lean, SumsetReduction.lean, ScaleDecoupling.lean, QuarticPhase.lean
│   ├── certificates/       # zero-float64 verifiers (SymPy QQ + mpmath.iv 30-60 dps)
│   ├── paper/ .. paper12/  # 12 research manuscripts (main.tex / paperN.tex & PDFs)
│   └── barriers/           # Ruzsa number R_{2,m} >= 8 barriers manuscript & verifiers
├── Erdos41/                # Erdős #41 Riesz energy manuscript & verifiers
├── lakefile.toml
├── lean-toolchain
└── README.md
```

Each Lean project keeps its root module inside its own directory; there are no
project `.lean` files at the repository root.

## Building

```powershell
lake build            # both projects
lake build Cerny      # Černý conjecture only
lake build Erdos28    # Erdős #28 only
```

## Černý conjecture (`Cerny/`)

A modular library formalizing the structural, combinatorial, and spectral
theory of the Černý conjecture.

### Module structure (34 modules + root)

| # | File | Main Content | Status |
|---|------|--------------|--------|
| 0 | `Cerny/Defs.lean` | Definition of `Aut Q α`, `eval`, `image`, `preimage`, `IsSyncWord`, `IsSync`, `StronglyConnected`; shared synchronization utility lemmas | Built |
| 1 | `Cerny/Linear.lean` | Unified `pullbackLin 𝕜`, `rowAct 𝕜` and `dot 𝕜`, with the pullback/pushforward duality | Built |
| 2 | `Cerny/Reduction.lean` | Reduction to the strongly connected case (`cerny_reduction_to_strongly_connected`), including $n=1$ | Built |
| 3 | `Cerny/CernyLowerBound.lean` | Extremal family $C_n$ and optimality of $(n-1)^2$ (`cerny_lower_bound`) | Built |
| 4 | `Cerny/Monotonic.lean` | Monotonic automata over a circular order (`monotonic_cerny_bound`) | Built |
| 5 | `Cerny/PinFrankl.lean` | Pin–Frankl cubic bound $\frac{n(n^2-1)}{6}$ without exterior algebra (`pin_frankl_bound`) | Built |
| 6 | `Cerny/KrylovEulerian.lean` | Krylov lemma and Kari's theorem for Eulerian automata $(n-1)^2$ (`kari_eulerian_bound`) | Built |
| 7 | `Cerny/Aperiodic.lean` | Aperiodic automata with the improved bound $\lceil \frac{3}{4}(n-1)^2 \rceil$ (`aperiodic_bound`) | Built |
| 8 | `Cerny/WeightedPrimeCycle.lean` | Multi-cluster initial step lemma and weights over prime cycles | Built |
| 9 | `Cerny/BalancedPermutations.lean` | Permutation-balanced automata family (`prime_order_balanced_cerny`, `coprime_step_balanced_cerny`) | Built |
| 10 | `Cerny/CircularDubuc.lean` | Field-generic annular cancellation and `finrank` lemmas over any `[Field 𝕜]` | Built |
| 11 | `Cerny/OneClusterAnnular.lean` | Full composite one-cluster theorem (`one_cluster_cerny_bound`) and Dubuc's circular theorem (`dubuc_circular_bound`) | Built |
| 12 | `Cerny/AmortizedBalanced.lean` | Amortized balanced bounds for orders 4 and 6 (excess-one master theorems) | Built |
| 13 | `Cerny/UniversalBalanced.lean` | Universal noncomplementary bounds and extensibility criteria | Built |
| 14 | `Cerny/BalancedFamilies.lean` | Cyclotomic balanced families and prime-order decompositions | Built |
| 15 | `Cerny/PreimageOrbitGrowth.lean` | Preimage-orbit growth, $2^{e+1}+1$ / $3\cdot 2^e$ bounds, and the order-6 theorem for $n \ge 9$ | Built |
| 16 | `Cerny/OrderSixCore.lean` | Complete unconditional order-6 proof for $n = 7$ | Built |
| 17 | `Cerny/FourAtomPartition.lean` | Reusable four-atom partitions, indicator algebra, and complement-free-family lemmas | Built |
| 18 | `Cerny/OrderSixN8Parts.lean` | Four atomic partition lemmas for the final order-6 case $n = 8$ | Built |
| 19 | `Cerny/OrderSixAllN.lean` | Complete $n = 8$ closure and `order_six_balanced_cerny_all_n` | Built |
| 20 | `Cerny/NewDiscoveries.lean` | Optimal $F_{2p}$, prime-power gap-filling, orbit-average principle, and `lengthSpan`/cut-span theory | Built |
| 21 | `Cerny/NonStarCutGraph.lean` | Exact $3\cdot 2^{v-3}$ closed-subset bound for non-star weakly connected digraphs | Built |
| 22 | `Cerny/NoStar.lean` | Complete NO-STAR theorem via infinite descent on partition chains | Built |
| 23 | `Cerny/NoStarBridge.lean` | Bridge from NO-STAR to cut-graph length-span and the orbit-growth assembly | Built |
| 24 | `Cerny/NonBooleanSubspace.lean` | Boolean rigidity: the non-Boolean $3\cdot 2^{d-3}-1$ theorem for 0/1-subspaces | Built |
| 25 | `Cerny/OrderEightRankReduction.lean` | Order 8 minimal ($V_8$) antipodal preimage identity and rank reduction | Built |
| 26 | `Cerny/OrderEightRankAndN16.lean` | Universal rank reduction and even-preimage parity for $n = 16$ (Order 8) | Built |
| 27 | `Cerny/OrderEightN13.lean` | Order 8 at $n = 13$: Poset 12a/12b parity obstruction and $n \in \{10,11,12\}$ bounds | Built |
| 28 | `Cerny/OrderTenV10.lean` | Order 10 minimal ($V_{10}$) structure and the $n = 17$ threshold | Built |
| 29 | `Cerny/OrderTwelveCompleteV12Zero.lean` | Order 12: $V_{12} = 0$ supports and $\{2,3,12\}$ / $\{2,4,6\}$ closures for all $n$ | Built |
| 30 | `Cerny/PrimeSqPlusOne.lean` | Universal $n = p^2+1$ theorem for all primes $p$ and excess-3 orbit killers | Built |
| 31 | `Cerny/UniversalSmallSupports.lean` | Universal closure of supports $\{4\}$, $\{2,4\}$, $\{6\}$, $\{2,6\}$ for any order | Built |
| 32 | `Cerny/Counterexamples.lean` | Verified counterexamples on the *two-cluster* frontier via bitmask certificates and `decide` | Built |
| 33 | `Cerny/AxiomCheck.lean` | Axiom audit of 109 main theorems | Built |
| — | `Cerny/Cerny.lean` | Root module importing the 33 proof modules (`AxiomCheck` is separate) | Built |

### Main verified theorems

- `Aut.cerny_reduction_to_strongly_connected`
- `CernyLowerBound.cerny_lower_bound`
- `Monotonic.monotonic_cerny_bound`
- `PinFrankl.pin_frankl_bound`
- `KrylovEulerian.kari_eulerian_bound`
- `Aperiodic.aperiodic_bound`
- `BalancedPermutations.prime_order_balanced_cerny`
- `BalancedPermutations.coprime_step_balanced_cerny`
- `BalancedPermutations.master_balanced_version_B_span`
- `BalancedPermutations.balanced_cerny_of_annihilator_and_pos_multiple`
- `BalancedPermutations.phi4_high_dim_balanced_cerny`
- `BalancedPermutations.phi6_high_dim_balanced_cerny`
- `Cerny.OneClusterAnnular.one_cluster_steinberg_bound`
- `Cerny.OneClusterAnnular.dubuc_circular_bound`
- `Cerny.OneClusterAnnular.one_cluster_cerny_bound`
- `Cerny.Counterexamples.two_cluster_34_counterexample`
- `Cerny.Counterexamples.balanced_124_counterexample`
- `Cerny.Counterexamples.balanced_16_counterexample`
- `Cerny.Counterexamples.balanced_16_step2_counterexample`
- `Cerny.Counterexamples.multi_cluster_trees_counterexample`
- `Cerny.Counterexamples.balanced_28_ext12_counterexample`
- `Cerny.OrderSixCore.order_six_n7_complete`
- `Cerny.OrderSixAllN.order_six_n8_complete`
- `Cerny.OrderSixAllN.order_six_balanced_cerny_all_n`
- `Cerny.NewDiscoveries.order_pq_high_dim_balanced_cerny`
- `Cerny.NewDiscoveries.order_eight_balanced_cerny_nonminimal`
- `Cerny.NewDiscoveries.order_ten_balanced_cerny_of_dim_ge_7`
- `Cerny.NewDiscoveries.order_twelve_balanced_cerny_of_dim_ge_9`
- `Cerny.NewDiscoveries.lengthSpan_eq_cut_span_of_rank_one_letters`
- `Cerny.NoStar.no_sink_star_of_partition_chain`
- `Cerny.NoStar.card_closed_nonempty_of_partition_chain_le`
- `Cerny.NoStarBridge.card_closed_nonempty_of_front_chain_le`
- `Cerny.NonStarCutGraph.card_closed_nonempty_nonstar_le`
- `Cerny.NonBooleanSubspace.card_noncomp_01_le_nonboolean_or_atoms`
- `Cerny.OrderEightRankReduction.order_eight_balanced_cerny_of_bounded_bad0`
- `Cerny.OrderEightRankAndN16.order_eight_n16_even_preimage_cerny`
- `Cerny.OrderEightN13.order_eight_cerny_of_bad0_le_sub_two`
- `Cerny.OrderTenV10.order_ten_V10_cerny_of_bad0_le_fifteen`
- `Cerny.OrderTwelveCompleteV12Zero.order_twelve_phi4_phi6_balanced_cerny_all_n`
- `Cerny.OrderTwelveCompleteV12Zero.order_any_phi3_phi4_balanced_cerny_all_n`
- `Cerny.PrimeSqPlusOne.prime_sq_plus_one_budgets`
- `Cerny.UniversalSmallSupports.order_any_phi2_phi6_balanced_cerny`
- `Cerny.UniversalSmallSupports.order_any_phi2_phi4_balanced_cerny`

### Axiom audit

The file `Cerny/Cerny/AxiomCheck.lean` prints, via `#print axioms`, the
axiomatic dependencies of every main theorem. The CI workflow
(`lean_action_ci.yml`) runs this report and fails if any axiom outside
`[propext, Classical.choice, Quot.sound]` appears.

```powershell
lake env lean Cerny/Cerny/AxiomCheck.lean
```

## Erdős #28 (`Erdos28/`) & Erdős #41 (`Erdos41/`)

A second, independent research program attacking the **Erdős–Turán Conjecture**
(Erdős Problem #28), its finite-group analogue (Ruzsa's number $R_{2,m} \ge 8$),
Mahler/Hasse–Schmidt transcendence of additive-basis generating series in
$\mathbb{F}_p[[x]]$, and Erdős Problem #41. All **11 Lean 4 modules** build
with Mathlib (`lake build Erdos28`) with **zero `sorry`**, and every numerical
bound across the **14 manuscripts** is audited without `float64` in
`Erdos28/certificates/` (`SymPy QQ`, Sturm chains, exact integer arithmetic,
and `mpmath.iv` at 30–60 dps).

### Lean 4 modules (`Erdos28/All.lean`, 11 modules, 0 `sorry`)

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

### Manuscripts (14 active papers, author: Michael Kuwahara)

| # | Directory | Topic / Headline Results |
|---|-----------|--------------------------|
| 1 | `Erdos28/paper/` | Copositive $\limsup r_A \ge 8$ and $\ge 6$ up to exception density $1/4$ (partially superseded by #6) |
| 2 | `Erdos28/paper2/` | Exponential decay of copositive deficit and $\pi/2$ optimality (partially superseded by #6) |
| 3 | `Erdos28/paper3/` | Algebraic independence and non-$k$-Mahlerianity of additive-basis series over $\mathbb{F}_p[[x]]$ |
| 4 | `Erdos28/paper4/` | Hasse–Schmidt hypertranscendence of Mahler functions in positive characteristic |
| 5 | `Erdos28/paper5/` | Periodic coefficients, mixed zeros, and free $2A$: complete $M=2,3,4$ ($15/15$ in $M=4$) & odd weight-$1$ hypertranscendence, $M=4k$ families, and $Q=1$ cyclotomic unit rigidity |
| 6 | `Erdos28/paper6/` | Hyperbolic involution $\mathcal{J}$, purely PSD linear variance ($c_* = \frac{17401}{16000}$, Sándor constant $2.08572\sqrt{u}$), universal non-spherical PSD ceiling $2 - \frac{3}{2\pi} < 1.52254$, and $H^4(\mathbb{D})$ flatness |
| 7 | `Erdos28/paper7/` | Master Laguerre Theorem for higher-order bases ($c_h = 1 - \binom{h}{\lfloor h/2\rfloor}^{-1}$), irrational Bohr obstructions, and $R_{624}$ rigidity |
| 8 | `Erdos28/paper8/` | Witt-carry rigidity in $W_2(\mathbb{F}_3)[[x]]$ and non-$3$-automaticity of order-$3$ bases |
| 9 | `Erdos28/paper9/` | Finite abelian Laguerre Master Theorem: $m_0(3) = 142{,}587$, $m_0(4) \le 2{,}866{,}673$, ordered $m_0'(4) \le 4{,}153{,}803$ |
| 10 | `Erdos28/paper10/` | Sparse free $2A$, de Bruijn sequences, and $2$-DFAOs |
| 11 | `Erdos28/paper11/` | Unconditional zero-regularity proof of $\limsup r_A(n) \ge 10$ for all asymptotic $1$-tilings in $\mathbb{N}$ |
| 12 | `Erdos28/paper12/` | Regime II ($1 \le R_{h,A} \le 4$): sharp Christoffel–Laguerre excision ($e^{-h}$), $0.721$-bit Hölder–Rényi entropy, Lasserre-2/3/4 classification, Bernstein–Laguerre duality, Radau–Laguerre holographic recovery, and mod-$3$ phase locking ($h \ge 4$) |
| B | `Erdos28/barriers/` | Barriers to $R_{2,m} \ge 8$ in $\mathbb{Z}/m\mathbb{Z}$: witnesses to $m = 185$ (prime $m = 151$, $R_{127}=R_{133}=6$), fixed-density $\mathcal{J}_{\mathrm{PD}}^*$ refuting Barrier #15-$\varepsilon$, global refutation of Barriers #16/#17, $m \ge 7$ torus concentration, $7{,}477+$ cyclic subgroups UNSAT ($m \le 1000$) + $|H|=3$ closures |
| 41 | `Erdos41/paper/` | Riesz energy and $B_{2k}[g]$ sets (Erdős Problem #41) |

Rebuild any manuscript with Tectonic, e.g.:

```powershell
tectonic -X compile Erdos28/paper12/paper12.tex
```

## AI Disclosure

This repository and its accompanying manuscripts were developed with the
assistance of generative AI systems (Gemini) for mathematical exploration,
Python/C/Lean 4 code drafting, and LaTeX editing. All mathematical proofs,
code, and references were reviewed by the author, and every numerical
inequality is independently certified without `float64` via the verification
scripts in `Erdos28/certificates/`.
