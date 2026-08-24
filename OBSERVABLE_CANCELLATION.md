# Another lattice with observable cancellation

This note records the search for lattices, other than the honeycomb, on which the
parafermionic observable of Duminil-Copin and Smirnov satisfies the local cancellation
of their Lemma 1.  Everything asserted as a *result* below is proved in Lean, in
`RequestProject/ObservableCancellation.lean` and
`RequestProject/ObservableCancellationLattice.lean`; the enumeration in the last section
is exploratory arithmetic and is flagged as such.

## What the cancellation depends on

The two identities behind Lemma 1 — the *pair* relation (walks visiting all three
mid-edges at a vertex, with the attached loop explored both ways) and the *triplet*
relation (a walk stopping at a mid-edge, together with its two prolongations) — use only:

* trivalence of the vertex;
* the three counterclockwise gaps `α, β, γ > 0` between consecutive edges, with
  `α + β + γ = 2π` (a walk leaving along the edge at counterclockwise offset `g` from the
  edge it came in by turns by `g − π`, and the coefficient of that mid-edge in the vertex
  relation is `e^{ig}` relative to the entry edge);
* the winding `∓2π` of the loop of a pair, which comes from the Umlaufsatz.

`Parafermion.Cancels s x α β γ` packages the resulting six complex identities: three
triplet relations and three pair relations, one per choice of the entry edge.

## The classification

Write `φ = 3sπ − π`.  `Parafermion.cancels_iff` proves that, for gaps `α, β, γ > 0`
summing to `2π` and a fugacity `x > 0`,

> cancellation holds **iff** each gap `g` satisfies `g(1−s) + sπ ≡ φ (mod 2π)`, and
> `2x cos φ = −1`, and `cos(φ + sπ) = 0`.

Three consequences are proved:

* `pair_forces_spin_quantized`: the spin is quantized, `σ = (5 + 2K)/8`, `K ∈ ℤ`
  (the honeycomb is `K = 0`);
* `fugacity_dichotomy`: the fugacity is always one of the two honeycomb critical values
  `1/(2 cos(π/8)) = 1/√(2+√2)` and `1/(2 sin(π/8)) = 1/√(2−√2)`;
* `honeycomb_unique_at_five_eighths`: at the physical spin `σ = 5/8` all three gaps must
  equal `2π/3`, i.e. the honeycomb angles are forced.

In particular the classical trivalent Archimedean lattices are ruled out, for *every*
spin and fugacity: `not_cancels_squareOctagon` (4.8.8, angles `π/2, 3π/4, 3π/4`),
`not_cancels_triangleDodecagon` (3.12.12, angles `π/3, 5π/6, 5π/6`) and
`not_cancels_squareHexDodecagon` (4.6.12, angles `π/2, 2π/3, 5π/6`).

## The answer: a new lattice

`Parafermion.flatHex_cancels` proves cancellation for

* vertex angles `(2π/19, 18π/19, 18π/19)`,
* spin `σ = −11/8`,
* fugacity `x = 1/(2 cos(π/8)) = 1/√(2+√2)` — the same critical value as the honeycomb.

The geometry is realizable: `flatHex_vertex_closes` shows that the three edge vectors at a
vertex, in the directions `0`, `2π/19`, `20π/19` and with lengths `1`, `1`, `2 cos(π/19)`,
sum to zero.  Hence the faces are convex centrally symmetric hexagons with angles
`(2π/19, 18π/19, 18π/19)` repeated twice, and such hexagons tile the plane by
translations.  `Parafermion.flatHexLattice` packages this as a `PeriodicLattice`, with
`flatHexEmbed_edge_directions` identifying the three edge directions at each site.
`gap_values_at_flat_spin` shows that at the spin `σ = −11/8` the only possible gap angles
at all are `2π/19`, `18π/19` and `34π/19`, so the geometry is essentially forced by the
spin.

Two comments on what this lattice is and is not:

* Combinatorially it is the honeycomb graph, drawn differently — the three edge vectors
  sum to zero, so the drawing is the image of the standard honeycomb drawing under an
  invertible linear map of the plane, which changes all the windings and hence the
  observable.  Accordingly its connective constant is again `√(2+√2)`
  (`flatHexLattice_connectiveConstant`), which is consistent with the fugacity of the
  cancellation being the honeycomb one.
* The spin is `−11/8`, not the physical `5/8`; by `honeycomb_unique_at_five_eighths` this
  is unavoidable, since at `σ = 5/8` the honeycomb angles are the only solution.

A second, previously implicit solution on the honeycomb itself is also recorded:
`honeycomb_dense_cancels`, with spin `σ = −1/8` and the other fugacity
`1/(2 sin(π/8)) = 1/√(2−√2)`.

## Exploratory enumeration (not machine-checked)

Solving the classification conditions numerically over `K` (i.e. over the spin
`σ = (5 − 2K')/8`) and over the gap triples suggests the following picture, which is
*not* formalized: the admissible gap angles at a given spin form one arithmetic
progression modulo `2π`, so for most spins no triple of gaps sums to `2π`; the honeycomb
angles reappear at `σ = 5/8, −1/8` and a few further spins, and the first genuinely new
angle triple, in order of increasing `|K|`, is the `(2π/19, 18π/19, 18π/19)` one proved
above (together with the companion triple `(2π/19, 2π/19, 34π/19)`, whose reflex angle
makes it less convenient to realize).  Only the statements formalized in Lean and listed
above should be relied upon.
