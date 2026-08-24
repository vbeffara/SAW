This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```

# The Connective Constant of the Honeycomb Lattice Equals √(2+√2)

Lean 4 formalization of the theorem from:

> Hugo Duminil-Copin and Stanislav Smirnov,
> "The connective constant of the honeycomb lattice equals √(2+√2)",
> *Annals of Mathematics*, 175(3), 1653–1665, 2012.

The source being formalized is `SAW.tex`.

## Status: the main theorem is proved

`RequestProject/SAWFinal.lean` contains

| Theorem | Statement |
|---------|-----------|
| `connective_constant_eq` | `connective_constant = √(2 + √2)` |
| `saw_count_root_tendsto` | `c_n^(1/n) → √(2 + √2)` |
| `connective_constant_eq_inv_xc` | `connective_constant = xc⁻¹` |
| `connective_constant_le_two'` | `connective_constant ≤ 2` |
| `partition_function_diverges_above_xc'` | `Z(x) = ∞` for `x > xc` |
| `partition_function_converges_below_xc'` | `Z(x) < ∞` for `0 < x < xc` |

Here `saw_count n` is `Fintype.card (SAW hexOrigin n)`, the number of
self-avoiding walks of length `n` on the honeycomb lattice `hexGraph` starting
at the origin, and `connective_constant` is `sInf {c_n^(1/n) : n ≥ 1}`, which
`connective_constant_is_limit'` (Fekete's lemma applied to the proved
submultiplicativity `c_{n+m} ≤ c_n·c_m`) identifies with `lim c_n^(1/n)`.

None of these depends on a `sorry`: `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for each of them.

## Structure of the proof

* **Section 1 — the lattice and the connective constant.**  `SAW.lean`
  (definitions, the constant `xc = 1/√(2+√2)`, algebraic identities, Fekete),
  `SAWSubmult.lean` (submultiplicativity), `SAWMain.lean` (the constant as a
  limit).
* **Section 2 — the parafermionic observable and the vertex relation
  (Lemma 1).**  `SAWObservable*.lean`, `SAWParafermionic.lean`,
  `SAWPathVertexRelation.lean`, `SAWPairCancellation.lean` and the pair-loop
  orientation chain `SAWPairLoop*.lean`.
* **Section 3 — the strip identity (Lemma 2).**  The discrete Stokes summation
  `SAWStokesSum.lean`, the boundary split `SAWStripBoundarySum.lean`, the
  starting-vertex defect `SAWStartVertex*.lean`, and the boundary winding bound
  `SAWBoundaryWindingBound.lean` (whose four exit families are settled in
  `SAWArcPolygon.lean` and `SAWArcClosure.lean` / `SAWExitWinding.lean` /
  `SAWExitFamilies.lean`).
* **The discrete Umlaufsatz.**  A self-contained planar development
  (`SAWUmlauf*.lean`, `SAWCornerOrient.lean`, `SAWSignedArea.lean`): a simple
  closed polygon has total turning `2π·sign(signed area)`.
* **Section 4 — from the strip identity to the theorem.**  The
  Hammersley–Welsh decomposition (`SAWHW*.lean`), the bridge bounds
  (`SAWBridge*.lean`, `SAWDiag*.lean`, `SAWStripIdentityFromVR.lean`), the
  divergence at `xc` (`SAWChainB.lean`, `SAWEscapeCount.lean`,
  `SAWStripEscapeLimit.lean`) and the assembly (`SAWPaperChain.lean`,
  `SAWFinal.lean`).

`SAWFinal.lean` imports every file that takes part in the proof; its module
docstring is the authoritative map, and `PROOF_STATUS.md` records the history
of the development round by round.

## Remaining `sorry`s

Eleven `sorry`s remain in the repository, all on branches that were superseded
by the route the proof actually takes; none of them is reachable from the
theorems above.  They are listed at the top of `PROOF_STATUS.md` and marked in
the "Dead branches" section of the `SAWFinal.lean` docstring.  They are kept
rather than deleted because they document alternative routes.

## Building

```bash
lake build
```

Requires Lean 4 with Mathlib (see `lean-toolchain` and `lakefile.toml`).
