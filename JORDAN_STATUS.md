# The Jordan curve theorem for a general continuous curve

This note describes the new development (files `RequestProject/Jordan*.lean`)
that adds a Jordan curve theorem for a *general continuous* curve on top of the
polygon theory already present in the project (`RequestProject/SAWUmlauf*.lean`,
whose point-in-polygon dichotomy `polygon_ptWind_dichotomy_final` is proved and
`sorry`-free).

Everything below is checked by `lake build`; the whole project compiles.

## Files

| file | content | status |
|---|---|---|
| `RequestProject/JordanArgAdd.lean` | Angle addition along a chain of points seen from a base point; `arg_chain_telescope`. | proved |
| `RequestProject/JordanWindSum.lean` | `windSum` (sweep-angle sum of the inscribed polygon of order `n`), fineness predicates, refinement invariance `windSum_mul`, existence of fine subdivisions, the winding number `loopWind` of a continuous loop, vanishing for small loops. | proved |
| `RequestProject/JordanPolygonBridge.lean` | `sampleChain` (inscribed polygon), `windSum_eq_ptWind` (the sweep-angle sum *is* the polygon winding number `HexArea.ptWind`), integrality `loopWind_int`, and `loopWind_dichotomy` (the polygonal Jordan curve theorem transported to a continuous loop). | proved |
| `RequestProject/JordanCloseLoops.lean` | "Dog on a leash": `windSum_eq_of_close`, `loopWind_eq_of_close` — nearby loops have the same winding number. | proved |
| `RequestProject/JordanWindLocal.lean` | Translation invariance, local constancy of `loopWind` in the base point, vanishing far from the loop. | proved |
| `RequestProject/JordanPolygonInterior.lean` | `exists_ptWind_ne_zero_of_simple`: a simple closed polygon with at least four vertices has a point of non-zero winding number (it has an interior). | proved |
| `RequestProject/JordanSphere.lean` | A circle in the plane with one point removed is connected (`isConnected_sphere_diff_singleton`). | proved |
| `RequestProject/JordanParamModulus.lean` | Modulus of injectivity: `circGap` (distance on the parameter circle), `exists_modulus_of_injOn` (continuous injective maps on compact sets have uniformly continuous inverses), `exists_param_modulus`. | proved |
| `RequestProject/JordanComponents.lean` | Connected components of the complement: the winding number is constant on connected subsets, the inside and outside are unions of components, the component of an inside point is bounded, and there is exactly one unbounded component. | proved |
| `RequestProject/JordanCurveTheorem.lean` | `IsJordanCurve`, `jordanImage`, `jordanInside`, `jordanOutside`; the structural results below; the statement `jordan_curve_theorem` assembled from named milestones. | 5 `sorry` |

## Definition of the winding number

For a continuous loop `γ : ℝ → ℂ` on `[0,1]` with `γ 1 = γ 0` and a point `x`
off the loop,

    windSum x γ n = ∑_{i < n} arg ((γ ((i+1)/n) - x) / (γ (i/n) - x)),
    loopWind x γ  = the eventual value of windSum x γ n.

Well-definedness is `windSum_mul` (refinement invariance) plus
`windSum_eq_of_fine`: once the subdivision is fine enough that the loop moves by
less than half the distance from `x` over each parameter cell, all further
subdivisions give the same value.  `windSum_eq_ptWind` identifies this value
with the polygon winding number `HexArea.ptWind x (sampleChain γ n)` of the
inscribed polygon, which is exactly the object the polygon files reason about.

## What is proved about the complement of a Jordan curve

* the trace is compact, closed, and contained in a disc;
* `jordanInside γ` and `jordanOutside γ` are disjoint, cover the complement, and
  are both **open** (local constancy of the winding number);
* `jordanInside γ` is **bounded** and `jordanOutside γ` is **non-empty and
  unbounded** (the winding number vanishes far away);
* the **frontier of each part is contained in the curve**;
* if the inside is non-empty then the complement of the curve is disconnected
  (`not_isPreconnected_compl`);
* on the polygon side: a simple closed polygon with at least four vertices has a
  point of non-zero winding number, and such a point that lies off the curve
  puts a point into `jordanInside γ`
  (`jordanInside_nonempty_of_ptWind_ne_zero`);
* the curve is **nowhere dense**: `interior_jordanImage_eq_empty` — no disc is
  contained in the trace of a Jordan curve — and hence its complement is dense
  (`dense_compl_jordanImage`).  The proof cuts a small circle contained in the
  trace into the two sub-arcs of a parameter window, contradicting connectedness
  of a punctured circle;
* a **modulus of injectivity** (`exists_jordan_param_modulus`): for every `δ > 0`
  there is `η > 0` such that points of the curve at distance `< η` come from
  parameters at circular gap `< δ`.  This is the quantitative input for
  polygonal approximation: two chords of an inscribed polygon that meet have
  endpoints close in the plane, hence close on the parameter circle;
* on components (`RequestProject/JordanComponents.lean`): the winding number is
  constant on every connected subset of the complement, so the inside and the
  outside are unions of connected components; the component of an inside point
  is bounded; an unbounded component consists of outside points; and any two
  points with unbounded components have the *same* component — the complement
  has exactly one unbounded component;
* `jordan_complement_structure` packages all the unconditional statements into a
  single `sorry`-free theorem.

## What is still open (the five `sorry`s)

1. `jordanInside_nonempty` — Jordan separation.  The polygon input is proved;
   what remains are the two approximation-theoretic steps: choosing a *simple*
   polygonal approximation of the curve (an inscribed polygon of a Jordan curve
   need not be simple), and choosing the point of non-zero polygon winding
   number at positive distance from the curve.
2. `isConnected_jordanInside`, 3. `isConnected_jordanOutside` — there are no
   further components.
4. `frontier_jordanInside`, 5. `frontier_jordanOutside` — the inclusions
   `⊆ jordanImage γ` are proved; the reverse inclusions (every point of the
   curve is a limit of points of each side) remain.

`jordan_curve_theorem` is stated and assembled from these milestones, so closing
them closes the theorem.  Note that all five are at least as strong as Jordan
separation: for instance `frontier (jordanInside γ) = jordanImage γ` forces the
inside to be non-empty.  Separation is the genuinely deep step, and the missing
ingredient for it is a *simple* polygonal approximation of the curve: a fine
inscribed polygon of a Jordan curve need not be simple (the curve may zigzag
inside a small disc), so the vertices cannot simply be taken equally spaced in
the parameter.
