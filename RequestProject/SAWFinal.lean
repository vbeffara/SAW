/-
# Final proof assembly: The connective constant of the honeycomb lattice

This file imports the full proof chain and assembles the final results:

  Hugo Duminil-Copin and Stanislav Smirnov,
  "The connective constant of the honeycomb lattice equals √(2+√2)",
  Annals of Mathematics, 175(3), 1653--1665, 2012.

## Import chain (corrected)

```
SAW.lean               — Core definitions, constants, algebraic identities
├─ SAWSubmult.lean      — Submultiplicativity: c_{n+m} ≤ c_n · c_m
│  └─ SAWMain.lean      — Fekete's lemma → connective constant is a limit
│     └─ SAWBridge.lean — Bridge defs, partition function, connective_constant_eq_from_bounds
│        └─ SAWBridgeFix.lean — OriginBridge definition
│           └─ SAWStripIdentityCorrect.lean — PaperBridge, B_paper_le_one_direct
│              └─ SAWDiagBridge.lean → SAWDiagConnection.lean → SAWDiagProof.lean
│                 └─ SAWPaperChain.lean — connective_constant_eq_corrected (main theorem)
└─ SAWDecomp.lean       — Quadratic recurrence, abstract bridge bounds
```

## Results proved here

1. `connective_constant_eq`: μ = √(2+√2) — the main theorem
1'. `saw_count_root_tendsto`: c_n^{1/n} → √(2+√2) — the main theorem in limit
   form
2. `connective_constant_eq_inv_xc`: μ = xc⁻¹
3. `connective_constant_le_two'`: μ ≤ 2
4. `partition_function_diverges_above_xc'`: Z(x) = ∞ for x > xc
5. `partition_function_converges_below_xc'`: Z(x) < ∞ for 0 < x < xc

## Remaining sorry's

**None on the critical path: the main theorem is complete.**  Every result
listed above depends only on the standard axioms `propext`,
`Classical.choice`, `Quot.sound` (checked with `#print axioms`).

**Chain A** (Z(x) < ∞ for x < xc) is **closed**.  Its last geometric input,
`freshTrail_boundary_winding_bound` (SAWBoundaryWindingBound.lean) — a
configuration whose final mid-edge leaves the strip turns by at most half a
revolution — is now proved.  The four exit families of the strip are handled
as follows:

* `α` (left boundary): `freshTrail_left_exit_winding` (SAWArcPolygon.lean),
  where the closing chord back to `0` stays in the line `re = 0`, so the
  embedded arc is already a simple closed polygon and the planar Umlaufsatz
  gives the winding exactly (`±π`);
* `β`, `ε₁`, `ε₂` (right boundary and the two slanted sides): the arc is
  closed by the escape polyline of SAWArcClosure.lean, whose total turning is
  computed in `ArcClosure.closure_winding`; SAWExitWinding.lean turns this
  into the two bounds `freshTrail_exit_bound_up` / `freshTrail_exit_bound_down`
  and SAWExitFamilies.lean supplies the separating linear functional of each
  family (`re + ε·im` for `β`, the slant `±(im - re/√3)` for `ε₁`, `ε₂`) and
  the direction of the exiting mid-edge.

That statement carries the whole boundary evaluation: `bdry_A_eval`,
`bdry_B_eval` and `bdry_E_re_nonneg` are proved from it in
SAWStripBoundarySum.lean.  The discrete Umlaufsatz
(`hex_closed_trail_turning_signed`, SAWCornerOrient.lean), the pair-loop
orientation chain (SAWPairLoopOrientation.lean, SAWPairLoopPrefix.lean) and
the starting-vertex turning numbers (SAWStartVertex.lean) are proved, so the
vertex relation `fresh_vertex_relation` (Lemma 1) and
`strip_identity_nonneg_rest` (Lemma 2) are sorry-free.

**Chain B** (Z(xc) = ∞) is **closed**: `Z_xc_diverges_unconditional`
(`SAWChainB.lean`) proves it with no sorry of its own, by the case split the
paper actually makes.  The sorried lemma `infinite_strip_identity`
(SAWRecurrenceProof.lean) — the identity 1 = c_α·A_inf + xc·B for the infinite
strip — is *not* what the paper proves and is no longer used: the escape defect
`stripEscapeInf T` of the infinite strip is non-negative
(`SAWStripEscapeLimit.lean`), and either it is positive for some `T`, in which
case the escape contributions alone make Z(xc) diverge
(`Z_diverges_of_escapeInf_pos`, resting on the counting of escape mid-edges in
`SAWEscapeCount.lean`), or it vanishes for every `T`, in which case the identity
holds and the bridge recurrence argument applies.  `connective_constant_eq`
below is proved through this route.

**Note:** `B_paper_le_one_strip` (SAWStripIdentityCorrect.lean) is NO LONGER
on the critical path. SAWDiagProof now uses `B_paper_le_one_from_vr` from
SAWStripIdentityFromVR, connecting through the vertex relation chain.

The Hammersley-Welsh decomposition chain is FULLY PROVED (sorry-free).

## Preparation files (not on critical path but needed for future steps)

The following files contain infrastructure for the discrete Stokes argument
and the turning number theorem. They are imported here to ensure they are
part of the build:
- `SAWDiscreteStokes` — Abstract discrete Stokes framework
- `SAWStokesAbstract` — Abstract combinatorial Stokes lemma
- `SAWWindingLemma` — Winding append/extension lemmas
- `SAWWindingReverse` — Additional winding reversal results
- `SAWWindingDecomp` — Winding decomposition for pair walks (suffix trail, reversal)
- `SAWTurningNumber` — Turning number theorem for hex trails (sorry'd)
- `SAWSignedArea` — Signed-area (shoelace) functional and its algebraic theory
  (reversal antisymmetry, translation invariance, ear step); sorry-free
  preparation for the signed-area route to the Umlaufsatz
- `SAWUmlaufBridge` — Local bridge `hex_turn_cross` connecting each hex turn
  sign to the signed-area cross product; sorry-free preparation for the
  Umlaufsatz
- `SAWUmlaufEmbed` — Sorry-free **simplicity transfer** for the signed-area route
  to the Umlaufsatz: injectivity of `correctHexEmbed`, the hex lattice's
  3-regularity (`hex_four_neighbours_not_nodup`), index-level adjacency /
  no-backtrack extraction from `HexTrailList`, and the main combinatorial
  results `hex_closed_trail_start_not_interior`,
  `hex_closed_trail_dropLast_nodup`, and `hex_closed_trail_embed_nodup` —
  proving that a simple closed hex trail's full vertex cycle is `Nodup` and its
  embedded polygon has pairwise distinct points in ℂ (the "simple polygon in
  the plane" hypothesis the topological half of `umlaufsatz_pm_one` consumes)
- `SAWStripAlgebra` — Algebraic identities for the strip boundary evaluation
- `SAWObservableSum` — Observable as formal sum over trails
- `SAWCancellationProved` — Key helper lemmas for vertex relation
- `SAWVertexRelation` — Vertex relation infrastructure
- `SAWPairWindingRelation` — Alternative pair cancellation via winding
- `SAWHWExtraFinal` — Extra walk generating function bounds
- `SAWHWExtraSumProof` — Infrastructure for extra walk bounds
- `SAWMainNew` — Alternative proof path via infinite_strip_identity only
- `SAWHexPathHelpers` — Hex lattice trail → path lemmas (sorry-free,
  preparation for IsTrail → IsPath fix in FreshTrail)
- `SAWVEdgeCountAux` — edge-count helpers at a vertex of degree three
  (sorry-free); shared by the starting-vertex computation and the loop
  orientation argument
- `SAWFreshTrailPath` — fresh trails are self-avoiding walks (sorry-free)
- `SAWWindingTelescope`, `SAWFreshWindingAngle` — the telescoping law for the
  winding of a configuration (sorry-free)
- `SAWBoundaryWindingBound` — the real part of a boundary contribution
- `SAWStartVertex` — the defect of the vertex relation at the starting vertex,
  and Lemma 2 (`strip_identity_nonneg_rest`)

## Dead branches (explicitly marked)

None of the remaining sorry's is on the critical path for the main theorem.
Several of the dead branches have since been removed or closed:

- `trail_vertex_relation` (SAWCancellationIdentity.lean),
  `triplet_part_zero` / `pair_part_zero` / `trail_vertex_relation'`
  (SAWTrailVertexRelation.lean) and `vertex_relation_strip`
  (SAWStripObservable.lean) were vertex relations for the *non-fresh* trail
  observables.  They are not expected to hold in that form (the triplet/pair
  partition at a vertex is not exhaustive without edge freshness), so rather
  than being left as sorry's they are now commented out in place, with a
  pointer to the proved `fresh_vertex_relation`.  The surrounding
  infrastructure in those files is live and stays.
- `B_paper_le_one_strip`, `strip_identity_genuine`, `strip_identity_paper`,
  `B_paper_le_one_direct`, `B_paper_le_one` moved from
  SAWStripIdentityCorrect.lean to SAWStripIdentityAliases.lean, where they are
  proved from `B_paper_le_one_from_vr`.

What is still open, and off the critical path:
- `infinite_strip_identity` (SAWRecurrenceProof.lean) — the L → ∞ form of
  Lemma 2; the finite-strip form is what the main theorem uses.
- the remaining topological statements of the signed-area / Jordan branch
  (SAWUmlaufPolygon.lean, SAWUmlaufPolyEscape.lean, SAWUmlaufJordanCore.lean)
  and the five open milestones of the general Jordan curve theorem
  (JordanCurveTheorem.lean), which the discrete Umlaufsatz used by the main
  theorem does not need.
-/

-- Main proof chain
import RequestProject.SAWPaperChain

-- Vertex relation chain (proved modulo pair_winding_relation)
import RequestProject.SAWStripIdentityFromVR

-- Winding infrastructure (preparation for pair_winding_relation)
import RequestProject.SAWWindingDiff
-- The general discrete turning-number theorem for simple closed hex trails,
-- proved from the Umlaufsatz (the statement is upstream of its proof).
import RequestProject.SAWWindingDiffProved
import RequestProject.SAWWindingLemma
import RequestProject.SAWWindingReverse
import RequestProject.SAWPairWindingRelation
import RequestProject.SAWPairWindingProof
import RequestProject.SAWWindingDecomp
import RequestProject.SAWTurningNumber
-- Signed-area (shoelace) infrastructure: the algebraic backbone of the
-- signed-area route to the discrete Umlaufsatz (`umlaufsatz_pm_one`).
import RequestProject.SAWSignedArea
-- Local bridge tying each hex turn sign to the signed-area cross product.
import RequestProject.SAWUmlaufBridge
-- Injectivity of the hex embedding: lets the combinatorial simplicity
-- hypothesis be transferred to "distinct points in ℂ" for the embedded
-- polygon; sorry-free preparation for the signed-area route to the Umlaufsatz.
import RequestProject.SAWUmlaufEmbed
-- Top-level discrete Umlaufsatz statements (relocated here so the topological
-- core `hex_total_signed_turn_pm_six` has the signed-area toolkit in scope),
-- plus the Gauss–Bonnet base case `hexHexagon_signed_turn`.
import RequestProject.SAWUmlaufGaussBonnet
-- Interior-diagonal-split simplicity bricks have been RELOCATED into
-- SAWUmlaufPolygon (so the open Meisters two-ears branches there can consume
-- them).  SAWUmlaufChordSplit is now a thin documented stub recording the
-- relocation; kept imported here to preserve the build chain.
import RequestProject.SAWUmlaufChordSplit

-- Discrete Stokes infrastructure (preparation for strip identity)
import RequestProject.SAWStripObservable
import RequestProject.SAWDiscreteStokes
import RequestProject.SAWStokesAbstract
import RequestProject.SAWStripAlgebra
import RequestProject.SAWObservableSum

-- Vertex relation infrastructure
import RequestProject.SAWCancellationProved
-- Note: SAWVertexRelation has a name conflict (redefines trueNeighbors)
-- and is a dead branch superseded by SAWObservableDef + SAWPathVertexRelation

-- Hammersley-Welsh extra bounds
import RequestProject.SAWHWExtraFinal
import RequestProject.SAWHWExtraSumProof

-- Alternative proof path
import RequestProject.SAWMainNew

-- Hex path helpers (preparation for IsTrail → IsPath fix)
import RequestProject.SAWHexPathHelpers

-- Soundness audit of the Umlaufsatz chord branch (dart counterexample):
-- "disjoint from non-incident edges" does not make a chord an interior diagonal.
import RequestProject.SAWUmlaufDartCounterexample
import RequestProject.SAWUmlaufFlatClipCounterexample

-- The ear induction step for the point-in-polygon dichotomy: the two halves of
-- the induction that discharges the dichotomy.  It is now consumed: it defines
-- `DichBelow` and supplies `polyDichotomy_step`, from which
-- `RequestProject.SAWUmlaufJordanInduction` derives `dichBelow_all`,
-- `polygon_ptWind_dichotomy_final` and the unconditional Umlaufsatz
-- `polygon_umlaufsatz_final`.
import RequestProject.SAWUmlaufJordanStep

-- The escape term of the infinite strip: the case split the paper actually
-- makes in place of the unconditional `infinite_strip_identity`, together with
-- the counting of the escape contributions.  These CLOSE Chain B: the theorem
-- `Z_xc_diverges_unconditional` of `SAWChainB` no longer uses
-- `infinite_strip_identity`.
import RequestProject.SAWEscapeCount
import RequestProject.SAWStripEscapeLimit
import RequestProject.SAWChainB

-- Non-vacuity check for the planar Umlaufsatz: all three hypotheses of
-- `polygon_umlaufsatz_final` are exhibited for the concrete triangle `0, 1, i`.
import RequestProject.SAWUmlaufTriangleExample

-- Small-value sanity checks for the counting sequence: c_0 = 1, c_2 = 6, c_3 = 12.
import RequestProject.SAWCountSmall
import RequestProject.SAWCountThree

-- Structural check on the lattice: `hexGraph` has girth 6 (its shortest
-- cycles are the hexagonal faces), so it is not a tree.
import RequestProject.SAWHexGirth

-- `B_paper ≤ 1` and the strip identity in the shapes stated early in the
-- chain, all discharged from `B_paper_le_one_from_vr`.
import RequestProject.SAWStripIdentityAliases

open Real Complex ComplexConjugate Filter Topology

noncomputable section

/-- **Main Theorem** (Duminil-Copin & Smirnov, 2012):
    The connective constant of the hexagonal lattice equals √(2+√2). -/
theorem connective_constant_eq :
    connective_constant = Real.sqrt (2 + Real.sqrt 2) :=
  connective_constant_eq_unconditional

/-- **Main Theorem, limit form**: `c_n^{1/n} → √(2+√2)`, where `c_n` is the
    number of self-avoiding walks of length `n` on the honeycomb lattice. -/
theorem saw_count_root_tendsto :
    Filter.Tendsto (fun n => (saw_count n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop
      (nhds (Real.sqrt (2 + Real.sqrt 2))) := by
  rw [← connective_constant_eq]
  exact connective_constant_is_limit'

/-- Equivalent formulation: the connective constant equals 1/x_c. -/
theorem connective_constant_eq_inv_xc :
    connective_constant = xc⁻¹ := by
  rw [connective_constant_eq, xc_inv]

/-- The connective constant is at most 2.
    Immediate from the main theorem since √(2+√2) < 2. -/
theorem connective_constant_le_two' : connective_constant ≤ 2 := by
  rw [connective_constant_eq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]⟩

/-- The partition function Z(x) diverges for x > x_c. -/
theorem partition_function_diverges_above_xc' :
    ∀ x > xc, ¬ Summable (fun n => (saw_count n : ℝ) * x ^ n) := by
  intro x hx
  have hmu_x_gt_1 : connective_constant * x > 1 := by
    rw [connective_constant_eq_inv_xc]
    rw [inv_mul_eq_div, gt_iff_lt, lt_div_iff₀] <;>
      nlinarith [xc_pos]
  have hcn_ge_mu_n : ∀ n ≥ 1, (saw_count n : ℝ) ≥ connective_constant ^ n :=
    fun n hn => saw_count_ge_cc_pow n hn
  have hcn_xn_ge_1 : ∀ n ≥ 1, (saw_count n : ℝ) * x ^ n ≥ 1 := by
    intro n hn
    calc (1 : ℝ) ≤ (connective_constant * x) ^ n := one_le_pow₀ hmu_x_gt_1.le
      _ = connective_constant ^ n * x ^ n := by ring
      _ ≤ (saw_count n : ℝ) * x ^ n :=
          mul_le_mul_of_nonneg_right (hcn_ge_mu_n n hn)
            (pow_nonneg (le_trans xc_pos.le hx.le) _)
  exact fun h => absurd h.tendsto_atTop_zero fun H =>
    absurd (le_of_tendsto_of_tendsto tendsto_const_nhds H
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => hcn_xn_ge_1 n hn⟩))
      (by norm_num)

/-- The partition function Z(x) converges for 0 < x < x_c. -/
theorem partition_function_converges_below_xc' {x : ℝ}
    (hx : 0 < x) (hxc : x < xc) :
    Summable (fun n => (saw_count n : ℝ) * x ^ n) :=
  hw_summable_corrected hx hxc

end
