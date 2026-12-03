# Lean 4 + Mathlib Formalizations

A monorepo of independent Lean 4 (v4.36.0) + Mathlib (v4.36.0) formalization
projects, all checked with **zero `sorry`**, **zero `native_decide`**, and only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Projects

| Project | Directory | Root module | Summary |
|---------|-----------|-------------|---------|
| Černý conjecture | `Cerny/` | `Cerny` (`Cerny/Cerny.lean`) | Structural, combinatorial, and spectral theory of the Černý conjecture: 34 modules with the main partial and structural bounds |
| Erdős #28 (sparse halves) | `Erdos28/` | `Erdos28.All` (`Erdos28/All.lean`) | Algebraic core of Erdős Problem #28, with exact rational certificates and the accompanying manuscript |

## Repository layout

```text
.
├── Cerny/                  # Černý conjecture library
│   ├── Cerny.lean          # root module importing the 34 modules
│   └── Cerny/              # 34 modules
├── Erdos28/                # Erdős #28 library
│   ├── All.lean            # root module importing the four modules
│   ├── QuadrupleIdentities.lean
│   ├── ContinuousKernel.lean
│   ├── WindowReduction.lean
│   ├── SpectralContradiction.lean
│   ├── certificates/       # exact rational certificates and verifier
│   └── paper/              # manuscript: main.tex, main.pdf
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

## Erdős #28 (`Erdos28/`)

A second, independent library formalizes the algebraic core of Erdős Problem #28
(sparse halves). All modules build with Mathlib and contain no `sorry`.

| Module | Main content |
|--------|--------------|
| `Erdos28/QuadrupleIdentities.lean` | Exact quadruple identities `(I₁)` and `(I₂)` over `Finset ℕ`, the growth bound `|F|² = ∑ r_F(n)`, and the pointwise polynomial identities for `K = 5, 7, 9` |
| `Erdos28/ContinuousKernel.lean` | Kernels `K_A`, `K_B`, `M_λ`, `M̃_λ`; the two tail lemmas for every `λ ≥ 3`; the algebraic PSD Gram representation; the 2D-to-1D bilinear interpolation error reduction |
| `Erdos28/WindowReduction.lean` | Single sign change of the window integrand, the exact antiderivative of `s² e^{-s}`, and the lower-tail exponential bound |
| `Erdos28/SpectralContradiction.lean` | Master spectral contradiction lemma, its integrated form, and exact verification of the four rational gaps (Theorems A, B1, B2, C) |

The root module `Erdos28/All.lean` imports the four modules above.

### Rational certificates (`Erdos28/certificates/`)

The numerical content behind the four theorem closures is exported as exact
rational certificates for `λ = 6` and `λ = 8`.  They are checked by an
independent verifier in rigorous interval arithmetic (`mpmath.iv`, 20 digits)
without `numpy` or `scipy`: exact PSD Gram factorisation, a rigorous
second-derivative bound on a `73 × 73` grid, the exponential minorant on
`(0, ∞)`, and the spectral inequality for Theorems A, B1, B2 and C.  See
`Erdos28/certificates/README.md` for the six pillar checks and SHA-256 hashes.

### Paper (`Erdos28/paper/`)

The manuscript is in `Erdos28/paper/main.tex`, with the compiled
`Erdos28/paper/main.pdf`.  It includes the six-pillar certificate table and the
SHA-256 hashes matching `Erdos28/certificates/README.md`.  Rebuild it with
Tectonic:

```powershell
tectonic -X compile Erdos28/paper/main.tex
```

or with a TeX Live installation via `pdflatex main.tex` (twice) inside
`Erdos28/paper/`.

## AI Disclosure

This repository and the accompanying manuscript were developed with the assistance
of **Gemini 4 Neon** (for mathematical exploration, Python/Lean 4 code drafting,
and manuscript editing). All mathematical proofs, code, and references were
reviewed by the author, and every numerical inequality in the proofs is
independently certified in 20-digit interval arithmetic via
`Erdos28/certificates/verify_certificates_iv.py`.
