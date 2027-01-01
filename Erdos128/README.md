# Erdős #128 — sparse halves

This directory contains the zero-residual certificate for the unconditional
bound `β(G) < 1/40` for every finite triangle-free graph `G`.

## One-sided removal at density 23/50

The note `paper/side_removal.tex` and its PDF prove β(G) < 1/50 for
finite triangle-free graphs with an independent set X whose complement
is regular bipartite of relative density at least 46%. The mass of X
and the degrees across the cut are unrestricted. The proof works with
vertex weights and gives the ordinary floor-half result at uniform weights.

The certificate retains the two contact lengths of a centre and tests
removals on each side separately. It excludes 25,633 boxes over seven
closed density bands. A separate two-interval check excludes every
contact split at the former 47.5% scalar obstruction under the assumption
β(G) ≥ 1/50.

For balanced bipartite sides with unequal degrees, the same conclusion
holds at minimum relative degree at least 47% if the mean exceeds the
minimum by at most 0.3 percentage points. At minimum relative degree
at least 50%, this allowance rises to 1.6 percentage points. The
verifier checks 6,898 additional boxes for the full table of 17 bands.
The general sparse-half conjecture remains open.

```sh
python -B -S Erdos128/verification/verify_side_removal.py
```

## Exterior covariance at density 477/1000

The note `paper/exterior_covariance.tex` and its PDF prove β(G) < 1/50
for a finite triangle-free graph with an independent set X whose
complement Y is regular bipartite of relative density at least 47.7%.
The mass of X and all cut degrees remain unrestricted. The proof uses
the covariance of two contact statistics to select vertices for removal
on one side of the exterior of a neighbourhood.

The exact verifier excludes 1,866 boxes in seven closed density bands.
At density 47.5% it also checks a scalar obstruction with X of mass
83/250 and maximum mixed contact 91/250. All removal amounts pass
the reduced inequality at this point. The one-sided test above now
excludes this point for any putative counterexample in the stated class.
The general sparse-half conjecture remains open.

```sh
python -B -S Erdos128/verification/verify_exterior_covariance.py
```

## Complementary halves at density 249/500

The note `paper/complementary_halves.tex` and its PDF prove β(G) < 1/50
for a finite triangle-free graph with an independent set X whose
complement Y is regular bipartite of relative density at least 249/500
(49.8%). For balanced bipartite Y the same bound holds if the minimum
relative degree is at least 1/2 and the mean is within 3/1000 of it.
The mass of X and all cut degrees are unrestricted.

The proof pairs a half containing a neighbourhood with its complement.
Moving mass from one side of the exterior to X then strengthens the
bound on mean exterior contact. The exact verifier excludes 1,992 boxes
in two variables over six density bands. The general conjecture is open.

```sh
python -B -S Erdos128/verification/verify_complementary_halves.py
```

## Neighbourhood unions at density 137/250

The note `paper/neighbourhood_unions.tex` and its PDF prove β(G) < 1/50
for a triangle-free graph with an independent set X whose complement Y
is regular bipartite of relative density at least 137/250 (54.8%).
At density at least 11/20 the regular bound improves to β(G) < 0.01995.
For balanced bipartite Y of minimum relative degree at least 11/20,
the strict 1/50 bound holds if the mean relative degree exceeds the
minimum by at most 1/1000. All three cases allow arbitrary cut degrees
and arbitrary mass of X.

The proof tests the union of two overlapping neighbourhoods and uses
the two side lengths separately for disjoint rectangles. The exact
verifier excludes 12,404, 4,671 and 4,694 boxes respectively. The
general conjecture remains open.

```sh
python -B -S Erdos128/verification/verify_neighbourhood_unions.py
```

## Three empty rectangles at density 14/25

The note `paper/three_rectangles.tex` and its PDF prove β(G) < 0.01998
for a triangle-free graph with an independent set X whose complement Y
is regular bipartite of relative density at least 14/25. The mass of X
and the cut degrees are unrestricted. This lowers the previous 4/7
threshold for arbitrary X and covers the scalar obstruction below.

For balanced bipartite Y with minimum relative degree at least 14/25
and mean relative degree within 1/2000 of the minimum, the bound is
β(G) < 0.01999. Theorem 1 gives a more general tradeoff. The exact
verifier covers 6,445 and 9,381 boxes respectively. The graph-theoretic
reduction and the proofs of the box tests are in the note.

```sh
python -B -S Erdos128/verification/verify_three_rectangles.py
```

## Arbitrary cut degrees and two empty rectangles

The note `paper/empty_rectangles.tex` and its PDF prove the strict
bound β(G) < 1/50 for an independent X and a regular bipartite
complement Y of relative density at least 4/7, or 11/20 when X
has mass at least 1/3. Both cut degrees may vary. For balanced
irregular Y, minimum relative degree 8/13 suffices, falling to
1/2 when X has mass at least 3/8. Theorem 1 lists seven regimes.

The verifier checks 2,520 rational boxes, an irregular-cut example,
and a feasible scalar profile at density 14/25. A three-rectangle
inequality excludes this profile in a putative counterexample by
an area deficit of 4756/275625. The unrestricted problem remains open.

```sh
python -B -S Erdos128/verification/verify_empty_rectangles.py
```

## Biregular cut with a regular bipartite side

The note `paper/regular_cut.tex` and its PDF prove the sharp bound
`β(G) ≤ 1/50` for a triangle-free graph with an independent set X
such that the induced graph on its complement Y is regular bipartite
and the cut X–Y is biregular. Equality forces the balanced Petersen
graph up to twins, with three components in Y. In particular the
bound is strict for connected Y. The two shores may have different
total degrees and the split of the contacts of X is unrestricted.

For regular G this removes the variance restriction in Corollary 3
of the overlap note below. The rational verifier covers 1,167 boxes,
enumerates all 252 Petersen five-sets and checks a connected
example with split variance 1/192. The graph arguments are in the
note. The unrestricted conjecture remains open here.

```sh
python -B -S Erdos128/verification/verify_regular_cut.py
```

## Neighbourhood overlap in three colours

The note `paper/trace_overlap.tex` and its PDF prove the strict bound
`β(G) < 1/50` for a triangle-free graph with three independent classes
X, A, B when X–A and X–B are biregular. The third pair is unrestricted.
Theorem 1 allows all three pairs to be irregular under the degree
condition `2000 V + 250 D + (20000/3) W ≤ 1` defined in the note.
For a regular graph with a balanced regular bipartite complement of X,
Corollary 3 only needs the variance over X of the fraction of A seen
by a vertex to be at most 1/250.

The integer verifier covers 34,291 terminal boxes and checks a weighted
24-vertex example with no biregular pair. The graph arguments are
in the note. The general conjecture remains open here.

```sh
python -B -S Erdos128/verification/verify_trace_overlap.py
```

## Dominant regular block

The self-contained note `paper/dominant_block.tex` and its PDF
strengthen the 25/48 criterion below. Let X be independent with
mass x at most 1/2. Suppose its complement Y consists of disjoint
balanced regular bipartite blocks of positive internal degree.
If the sparse-half minimum exceeds 1/50 then 1/10 < x < 2/5 and
exactly one block has internal degree above 1/(25x). Its share of
Y exceeds `2/3 + d/2 + 2d^2` for d = 2/5 - x. For x at most 1/3
it must exceed 78%. The cut need not be maximum.

The verifier checks 20 one-dimensional intervals, the endpoint
constants and 10,516 three-dimensional boxes. The graph arguments
are proved in the note. The unrestricted problem remains open here.

```sh
python -B -S Erdos128/verification/verify_dominant_block.py
```

## Dense blocks with mixed contacts

The note `paper/dense_mixed_blocks.tex` and its PDF give a criterion
that permits mixed contacts in both leading components. For an
independent smaller shore X and a complement consisting of balanced
regular bipartite blocks of positive degree, it suffices for one
block of maximum internal degree to have relative density at least
13/20 on a maximum cut, 11/16 on an arbitrary cut, or 16/25 when
the mass of X is at least 1/3. In particular, the target holds for
any such cut if no block contains more than 25/48 of Y. Theorem 3
gives the irregular version.

The verifier covers three parameter domains in 360 rational boxes
and checks a graph of order 1000 with a unique maximum cut up to
reversal. Both leading components remain mixed above the previous
price threshold throughout the earlier deletion budget.

```sh
python -B -S Erdos128/verification/verify_dense_mixed_blocks.py
```

## Mixed contacts in bipartite components

The note `paper/mixed_contacts.tex` and its PDF retain the saving
below for a maximum cut with independent X and bipartite Y. Only
the two highest ranked components of Y with price above 1/10 need
the one-colour contact condition. The price uses the larger colour
mass and the average degree into the component on the highest-degree
half of X. In particular, mixed components of maximum internal degree
at most n/10 in a uniform graph are unrestricted.

The proof uses Lemma 3 of `paper/collective_switching.tex`. The
companion verifier checks 558,487 closed boxes and a 4,000-vertex
example where the previous deletion criterion fails on the unique
maximum cut. The general problem remains open in this work.

```sh
python -B -S Erdos128/verification/verify_mixed_contacts.py
```

## Collective switching for unequal pairs

The note `paper/collective_switching.tex` and its PDF prove the target
for a maximum cut with independent smaller shore X and bipartite larger
shore Y, when each vertex in X sees at most one colour per component
of Y. This includes arbitrary complete bipartite components and isolates.
For x = |X| < 2/5 the saving below 1/50 is at least
`min(1/1000, (2/5 - x)/64)` in this exact case. Theorem 1 also
allows edge errors and a deficit in the cut weight.

The verifier covers the four-variable region by 33,087 closed boxes
and checks an 800-vertex example with a unique maximum cut up to
interchange. The example rules out requiring uniform occupation on
one of the two shores. The graph reductions are proved in the note.

```sh
python -B -S Erdos128/verification/verify_collective_switching.py
```

## Petersen stability for finite weighted graphs

The note `paper/petersen_window.tex` and its compiled PDF prove
`i ≤ 0.030000002 ⇒ β ≤ 0.02 − min(10⁻¹², d₁/10000)`.
Here `i` counts internal edges once in a maximum cut, and `d₁` is
the ordered discrepancy from the balanced Petersen model, allowing
vertex splitting. The argument adapts the bipartisation profile of
Núñez Gallego-Albertos. The note also gives an explicit error tolerance
for the paired partition criterion below.

Run the finite counts, algebraic identities and rational comparisons
using the standard library. The proof of the structural steps is in the note.

```sh
python -B -S Erdos128/verification/verify_petersen_window.py
```

## Cut estimates at the conjectured threshold

The separate note `paper/trace_variance.tex` (compiled as `paper/trace_variance.pdf`)
proves the target for an independent set with a complement consisting of
balanced complete bipartite components. It also bounds the smaller side
of a maximum cut in a putative counterexample, using the bipartisation
bound of Balogh, Clemen and Lidický. The 64-vertex example concerns
single-vertex local optimality. The general conjecture remains open here.

Run the rational Bernstein certificate and finite checks from the root
with Python and SymPy (tested with SymPy 1.14.0).

```sh
python -B Erdos128/verification/verify_trace_variance.py
```

## Artifacts for the 1/40 bound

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

The working verifier always rebuilds the tensors in pure Python.
It accepts `--from-scratch` for compatibility, formats rational values
directly, and rejects disabled assertions. The preprint records the
earlier verifier's digest
`7290203a9e2bac60b04a91437d095596283d65b4645185f2d81978efc6fb889f`.
The certificate JSON and tensor builder are unchanged.

## SHA-256 of the working files (LF)

```text
verification/erdos128_1_40_cert_zero.json   3a43d2688f55edbd204331cab86e6f9b9a4ab33ba501b26d481634616a33fbba
verification/verify_zero_residual_1_40.py   9a6cd4258aa48c0d9149c03cd544686da75c8f7d1b895eb06fbce45d3fa3448e
verification/build_algebra_pure.py          284b6c396834a94bad18a308cb03d97091ea429f1981ddae803762ebe9906513
```

## Reference

Michael Kuwahara, *An Unconditional Bound `β(G) < 1/40` for the Sparse Half
Conjecture of Erdős*, preprint, December 2026.
