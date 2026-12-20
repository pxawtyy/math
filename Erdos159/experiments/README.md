# Erdos159 graph experiments

Computational experiments supporting the Erdős #159 ($R(C_4,K_n)$) work in
`../` (C4-free graph search: Bohman–Keevash graphs, 2-for-1 edge swaps and
weighted 1-drop edge packing).

Each experiment follows the same layout:

```text
subL/                         subM/
├── src/      C sources       ├── src/      C sources
├── data/     graph dumps     ├── data/     graph dumps
├── logs/     run logs        ├── logs/     run logs
└── results/  reports/bests   └── results/  reports/best sets
```

## Contents

| Experiment | Source | Results |
|------------|--------|---------|
| `subL` | `subL/src/subL_2for1.c` | `subL/results/subL_report.txt` |
| `subM` | `subM/src/subM_dense.c` | `subM/results/subM_report.txt`, `subM/results/subM_best_subE_*.txt` |

Graph data and logs keep their original names inside `data/` and `logs/`.
The reports are the primary documentation of the exact command lines, seeds,
parameters and headline numbers. Historical paths mentioned inside the
reports/logs (`experiments/...`, `.local/Erdos159/experiments/...`) refer to
the pre-reorganization layout.

## Inputs

The `subL` and `subM` binaries expect a `subK` C4-free graph as input
(`subK_edges_N2000.txt`, `subK_edges_N4000.txt`, `subK_edges_N8000.txt`).
Those `subK` inputs live in the local scratch workspace
`.local/Erdos159/experiments/` and are not tracked here. `subL` can fall back
to generating a Bohman–Keevash graph if its input file is absent; `subM`
requires the input graph.

## Building

Compiled binaries are ignored by Git (`*.exe`, `*.o`). From the repository root:

```powershell
gcc -O3 -std=c11 -Wall -Wextra -o Erdos159/experiments/subL/src/subL_2for1.exe Erdos159/experiments/subL/src/subL_2for1.c -lm
gcc -O3 -std=c11 -Wall -Wextra -o Erdos159/experiments/subM/src/subM_dense.exe Erdos159/experiments/subM/src/subM_dense.c -lm
```

The external local-search binary `subE_is_search.c` is not part of this
directory; see the reports for how it was invoked. The full argument lists
for the recorded runs are in `subL/results/subL_report.txt` and
`subM/results/subM_report.txt`. With no arguments, `subL` defaults to input
`Erdos159/experiments/subL/data/subK_edges_N8000.txt` (falling back to a
generated Bohman–Keevash graph if absent) and output
`Erdos159/experiments/subL/data/subL_edges_N8000.txt`; `subM` takes its input
and output paths on the command line.
