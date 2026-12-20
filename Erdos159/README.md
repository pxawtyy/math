# Erdős #159 (`Erdos159/`)

Lean 4 formalization library for the Erdős Problem #159 program on
$R(C_4, K_n)$ (C4-free graphs, matching systems, trace conditions, block
structure, Turán/spectral bounds, and related finite-combinatorial lemmas).

```powershell
lake build Erdos159
```

## Lean library

The library has 26 proof modules imported by `All.lean`, plus `AxiomCheck.lean`
(28 files total):

- `All.lean` — root module importing the proof modules
- `AxiomCheck.lean` — `#print axioms` audit of the main theorems
- Proof modules: `Basic`, `LemmaA`, `TraceConditions`, `K23Free`,
  `MatchingSystems`, `HardCoreIdentities`, `BlockProjections`,
  `ShearerBarrier`, `BinaryTree`, `InternalDensity`, `Degree4Trace`, `Hankel3`,
  `HankelGen`, `Turan`, `HardCore`, `BlockAlignment`, `FiniteStructure`,
  `CrossAlgebra`, `Projective`, `Irregularity`, `Analysis`, `Cayley`,
  `Derangement`, `Saturation`, `ProjectiveMoments`, `SwapM3`

The modules contain no `sorry` or `native_decide`. Axiom audit from the
repository root:

```powershell
lake env lean Erdos159/AxiomCheck.lean
```

## Experiments

The graph-search experiments supporting this program live in
[`experiments/`](experiments/README.md):

- `experiments/subL/` — Bohman–Keevash graph + 2-for-1 edge swaps, with
  source in `src/`, graph data in `data/`, logs in `logs/`, and the report in
  `results/`.
- `experiments/subM/` — maximal Bohman–Keevash graph + weighted 1-drop edge
  packing, with the same `src/` / `data/` / `logs/` / `results/` layout.
