# Erdős #128 — sparse halves

This directory contains the zero-residual certificate for the unconditional
bound `β(G) < 1/40` for every finite triangle-free graph `G`.

## Artifacts

| File | Purpose |
|------|---------|
| `verification/erdos128_1_40_cert_zero.json` | 25 exact rational certificates tiling `ρ ∈ [0.187930, 0.401000]` |
| `verification/verify_zero_residual_1_40.py` | Exact verifier; `--from-scratch` needs only the Python standard library |
| `verification/build_algebra_pure.py` | Rebuilds all 107 triangle-free 7-vertex graphs and the integer flag tensors |
| `paper/erdos128_1_40_preprint.tex` | Manuscript source (`amsart`) |
| `paper/erdos128_1_40_preprint.pdf` | Compiled manuscript |

## Verification

From the repository root:

```sh
python Erdos128/verification/verify_zero_residual_1_40.py Erdos128/verification/erdos128_1_40_cert_zero.json --from-scratch
```

This command uses only the Python standard library. With `python -S` it also
runs without site-packages:

```sh
python -S Erdos128/verification/verify_zero_residual_1_40.py Erdos128/verification/erdos128_1_40_cert_zero.json --from-scratch
```

Result:

```text
25/25 certificates verified
worst R = -1.030e-07
max absorbed eta = 7.215e-09
coverage = [0.187930, 0.401000]
```

The `.npz` caches are not required in `--from-scratch` mode.

## SHA-256

```text
verification/erdos128_1_40_cert_zero.json   3a43d2688f55edbd204331cab86e6f9b9a4ab33ba501b26d481634616a33fbba
verification/verify_zero_residual_1_40.py   7290203a9e2bac60b04a91437d095596283d65b4645185f2d81978efc6fb889f
verification/build_algebra_pure.py          284b6c396834a94bad18a308cb03d97091ea429f1981ddae803762ebe9906513
```

## Reference

Michael Kuwahara, *An Unconditional Bound `β(G) < 1/40` for the Sparse Half
Conjecture of Erdős*, preprint, December 2026.
