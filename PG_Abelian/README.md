# PG_Abelian — Rigid-Type Abelian Singer Partial Geometries

Complete resolution of all **4/4** open parameter sets of rigid-type partial
geometries with an abelian Singer group from De Winter, Kamischke, Neubert,
and Wang (`arXiv:2007.14115`):

| Case | Parameters | Order $v$ | Method | Certifier |
|---|---|---|---|---|
| **5** | $\mathrm{pg}(39,39,15)$ | $2^{12} = 4{,}096$ | Frobenius mod $2$ in $\mathbb{F}_2[G]$ (general odd-$\alpha$ theorem) | `certificates/verify_cases_5_11_19.py` (`[C5]`) |
| **11** | $\mathrm{pg}(272,272,104)$ | $3^4 7^4 = 194{,}481$ | Ma local theorem + Fourier mod $9$ + $\mathrm{PG}(d-1,3)$ hyperplanes | `certificates/verify_cases_5_11_19.py` (`[C11]`) |
| **19** | $\mathrm{pg}(2295,4591,615)$ | $2^{14} 7^4 = 39{,}337{,}984$ | Ma local theorem + Galois orbit size $\equiv 0 \pmod 6$ | `certificates/verify_cases_5_11_19.py` (`[C19]`) |
| **2** | $\mathrm{pg}(11,23,3)$ | $2^{10} = 1{,}024$ | Character theory in $\mathbb{Z}[G],\mathbb{Z}[i],\mathbb{Z}[\zeta_8],\mathbb{Z}[\zeta_{16}]$ across all $p(10)=42$ groups | `certificates/verify_case2_pg11_23_3.py` |

## Directory layout

- `paper/abelian_singer_pg.tex` — Unified manuscript (source)
- `paper/abelian_singer_pg.pdf` — Compiled PDF (Tectonic, 0 errors)
- `certificates/verify_cases_5_11_19.py` — Exact integer verifier for Cases 5, 11, and 19
- `certificates/verify_case2_pg11_23_3.py` — Unified exact verifier for all 42 abelian groups of order 1024 (Modules A–E, with `D4a` tuples and `D4b` $C_2^5$ orbits derived dynamically from scratch)

## Dependencies

- Python 3.10+
- `numpy` (`int64` arrays only)
- `sympy` (exact polynomial arithmetic in $\mathbb{Z}[X]/(X^8+1)$)
- `ortools` (CP-SAT with `num_search_workers=1`, `linearization_level=0`)

No `float64` literals or true-division (`/`) operators appear anywhere in the
verification scripts (checked via Python `ast`).

## Reproduction

From the repository root:

```powershell
python PG_Abelian/certificates/verify_cases_5_11_19.py
python PG_Abelian/certificates/verify_case2_pg11_23_3.py --module all
```

Individual Case 2 modules may be run via `--module A|B|C|D1|D2|D3|D4a|D4b|E1|E2|E3|E3a|E3b`.
