/-
# The Jordan curve theorem for a general continuous curve

A **Jordan curve** here is a continuous loop `γ : ℝ → ℂ` on `[0,1]` with
`γ 1 = γ 0` that is injective on `[0,1)` (`IsJordanCurve`).  Its image
`jordanImage γ` is a compact set, and the theorem asserts that its complement
has exactly two connected components — a bounded one and an unbounded one —
both having the curve as their frontier.

The two components are *defined* here by the winding number of the curve, which
is available for arbitrary continuous loops through the polygonal-approximation
development of

* `RequestProject.JordanArgAdd`  (angle addition along a fine chain),
* `RequestProject.JordanWindSum` (`loopWind`, refinement invariance),
* `RequestProject.JordanPolygonBridge` (`loopWind` = `HexArea.ptWind` of the
  inscribed polygon; integrality; the point-in-polygon dichotomy of the
  *polygonal* Jordan curve theorem `polygon_ptWind_dichotomy_final` transported
  to a continuous loop),
* `RequestProject.JordanCloseLoops` (dog on a leash: nearby loops wind
  identically — the statement that lets the curve be replaced by an
  approximating polygon),
* `RequestProject.JordanWindLocal` (local constancy, vanishing far away):

  `jordanInside  γ = {x ∉ γ | loopWind x γ ≠ 0}`,
  `jordanOutside γ = {x ∉ γ | loopWind x γ = 0}`.

## What is proved here (sorry-free)

* `isCompact_jordanImage`, `isClosed_jordanImage`, `isOpen_compl_jordanImage`,
  `exists_radius_jordanImage`;
* `jordanInside_union_jordanOutside`, `jordanInside_disjoint_jordanOutside` —
  the two sets partition the complement;
* `isOpen_jordanInside`, `isOpen_jordanOutside` — both are open (local
  constancy of the winding number);
* `isBounded_jordanInside` — the inside is bounded (the winding number vanishes
  far away);
* `jordanOutside_nonempty`, `not_isBounded_jordanOutside` — the outside is
  non-empty and unbounded;
* `frontier_jordanInside_subset`, `frontier_jordanOutside_subset` — the frontier
  of each part is contained in the curve;
* `interior_jordanImage_eq_empty`, `dense_compl_jordanImage` — **the curve is
  nowhere dense**: it contains no disc, so its complement is dense;
* `exists_jordan_param_modulus` — the quantitative form of injectivity used in
  polygonal approximation;
* `jordan_complement_structure` — all of the above packaged as one statement.

Connected components of the complement are studied in
`RequestProject.JordanComponents`: the winding number is constant on connected
subsets of the complement, the component of an inside point is bounded, and the
complement has exactly one unbounded component, which is part of the outside.

## What is still open

Five statements, each isolating one classical piece of plane topology, are
stated with `sorry` and are the remaining content of the theorem.  All of them
are at least as strong as Jordan separation (for instance
`frontier (jordanInside γ) = jordanImage γ` forces the inside to be
non-empty):

* `jordanInside_nonempty` — **Jordan separation**: the complement really is
  disconnected.  Intended route: a sufficiently fine inscribed polygon of a
  Jordan curve can be chosen *simple* (this is the polygonal-approximation
  step), the polygonal Jordan curve theorem provides a point of winding
  number `± 2π` for that polygon, and `loopWind_eq_of_close` transports the
  value to the curve.
* `isConnected_jordanInside`, `isConnected_jordanOutside` — there are no
  further components.
* `frontier_jordanInside`, `frontier_jordanOutside` — every point of the curve
  is a boundary point of both components.

The main theorem `jordan_curve_theorem` is assembled from these, so that
finishing them finishes the theorem; `jordan_complement_structure` collects
everything that is proved unconditionally.

The missing ingredient for separation is a *simple* polygonal approximation: an
inscribed polygon of a Jordan curve need not be simple (the curve may zigzag
inside a small disc), so its vertices cannot be taken equally spaced in the
parameter.  The quantitative facts available for that construction are the
modulus of injectivity `exists_jordan_param_modulus` and nowhere density
`interior_jordanImage_eq_empty`.
-/

import RequestProject.Imports
import RequestProject.JordanWindLocal
import RequestProject.JordanPolygonBridge
import RequestProject.JordanPolygonInterior
import RequestProject.JordanSphere
import RequestProject.JordanParamModulus

open Real Complex

noncomputable section

namespace JordanCurve

/-- A **Jordan curve**: a continuous loop on `[0,1]`, injective on `[0,1)`. -/
structure IsJordanCurve (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Set.Icc 0 1)
  loop : γ 1 = γ 0
  inj : Set.InjOn γ (Set.Ico 0 1)

/-- The image (trace) of the curve. -/
def jordanImage (γ : ℝ → ℂ) : Set ℂ := γ '' Set.Icc 0 1

/-- The **inside**: points off the curve around which the curve winds. -/
def jordanInside (γ : ℝ → ℂ) : Set ℂ := {x | x ∉ jordanImage γ ∧ loopWind x γ ≠ 0}

/-- The **outside**: points off the curve around which the curve does not wind. -/
def jordanOutside (γ : ℝ → ℂ) : Set ℂ := {x | x ∉ jordanImage γ ∧ loopWind x γ = 0}

/-! ## Elementary properties of the trace -/

lemma isCompact_jordanImage {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    IsCompact (jordanImage γ) :=
  isCompact_Icc.image_of_continuousOn h.cont

lemma isClosed_jordanImage {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    IsClosed (jordanImage γ) :=
  (isCompact_jordanImage h).isClosed

lemma isOpen_compl_jordanImage {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    IsOpen (jordanImage γ)ᶜ :=
  (isClosed_jordanImage h).isOpen_compl

lemma not_mem_jordanImage_iff {γ : ℝ → ℂ} {x : ℂ} :
    x ∉ jordanImage γ ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ x := by
  constructor
  · intro hx t ht hxt
    exact hx ⟨t, ht, hxt⟩
  · rintro h ⟨t, ht, rfl⟩
    exact h t ht rfl

/-- The trace of the curve is contained in some disc of positive radius. -/
lemma exists_radius_jordanImage {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    ∃ R > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht => ?_⟩
  exact le_trans (hC t ht) (le_max_left _ _)

/-! ## The inside and the outside partition the complement -/

lemma jordanInside_disjoint_jordanOutside (γ : ℝ → ℂ) :
    Disjoint (jordanInside γ) (jordanOutside γ) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hx⟩ ⟨-, hx'⟩
  exact hx hx'

lemma jordanInside_union_jordanOutside (γ : ℝ → ℂ) :
    jordanInside γ ∪ jordanOutside γ = (jordanImage γ)ᶜ := by
  ext x
  constructor
  · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  · intro hx
    by_cases h0 : loopWind x γ = 0
    · exact Or.inr ⟨hx, h0⟩
    · exact Or.inl ⟨hx, h0⟩

lemma jordanInside_subset_compl (γ : ℝ → ℂ) : jordanInside γ ⊆ (jordanImage γ)ᶜ :=
  fun _ hx => hx.1

lemma jordanOutside_subset_compl (γ : ℝ → ℂ) : jordanOutside γ ⊆ (jordanImage γ)ᶜ :=
  fun _ hx => hx.1

/-! ## Both parts are open -/

/-- A ball around a point off the curve on which the winding number is constant
and which misses the curve. -/
lemma exists_ball_off_curve {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x : ℂ}
    (hx : x ∉ jordanImage γ) :
    ∃ r > 0, Metric.ball x r ⊆ (jordanImage γ)ᶜ ∧
      ∀ y ∈ Metric.ball x r, loopWind y γ = loopWind x γ := by
  obtain ⟨r₁, hr₁, hball⟩ :=
    exists_ball_loopWind_const γ h.cont h.loop x (not_mem_jordanImage_iff.1 hx)
  obtain ⟨r₂, hr₂, hsub⟩ := Metric.isOpen_iff.1 (isOpen_compl_jordanImage h) x hx
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (min_le_right _ _)) hsub
  · exact fun y hy => hball y (Metric.ball_subset_ball (min_le_left _ _) hy)

lemma isOpen_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) : IsOpen (jordanInside γ) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx, hw⟩
  obtain ⟨r, hr, hsub, hconst⟩ := exists_ball_off_curve h hx
  refine ⟨r, hr, fun y hy => ⟨hsub hy, ?_⟩⟩
  rw [hconst y hy]
  exact hw

lemma isOpen_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) : IsOpen (jordanOutside γ) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx, hw⟩
  obtain ⟨r, hr, hsub, hconst⟩ := exists_ball_off_curve h hx
  refine ⟨r, hr, fun y hy => ⟨hsub hy, ?_⟩⟩
  rw [hconst y hy]
  exact hw

/-! ## The inside is bounded, the outside is not -/

/-- Every point of norm `> 9R` (with `R` a radius containing the curve) is in
the outside. -/
lemma mem_jordanOutside_of_norm_gt {γ : ℝ → ℂ} (h : IsJordanCurve γ) {R : ℝ} (hR : 0 < R)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) {x : ℂ} (hx : 9 * R < ‖x‖) :
    x ∈ jordanOutside γ := by
  have hnot : x ∉ jordanImage γ := by
    rw [not_mem_jordanImage_iff]
    intro t ht hxt
    have := hbd t ht
    rw [hxt] at this
    linarith
  exact ⟨hnot, loopWind_eq_zero_of_far γ h.loop R hR hbd x hx⟩

lemma isBounded_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    Bornology.IsBounded (jordanInside γ) := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_jordanImage h
  refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 9 * R)) ?_
  intro x hx
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  have := mem_jordanOutside_of_norm_gt h hR hbd hmem
  exact hx.2 this.2

lemma jordanOutside_nonempty {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    (jordanOutside γ).Nonempty := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_jordanImage h
  refine ⟨((10 * R : ℝ) : ℂ), mem_jordanOutside_of_norm_gt h hR hbd ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

lemma not_isBounded_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    ¬ Bornology.IsBounded (jordanOutside γ) := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_jordanImage h
  intro hbdd
  obtain ⟨M, hM⟩ := (Bornology.IsBounded.subset_closedBall hbdd 0)
  set K : ℝ := max (M + 1) (10 * R) with hK
  have hKpos : 0 < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hmem : ((K : ℝ) : ℂ) ∈ jordanOutside γ := by
    refine mem_jordanOutside_of_norm_gt h hR hbd ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
    have : 10 * R ≤ K := le_max_right _ _
    linarith
  have := hM hmem
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hKpos] at this
  have : M + 1 ≤ K := le_max_left _ _
  linarith [hM hmem, this]

/-- The set of points far from the curve is contained in the outside. -/
lemma far_subset_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {R : ℝ} (hR : 0 < R)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) :
    {x : ℂ | 9 * R < ‖x‖} ⊆ jordanOutside γ :=
  fun _ hx => mem_jordanOutside_of_norm_gt h hR hbd hx

/-! ## The frontier of each part is contained in the curve -/

/-- **One half of the frontier statement for the inside**: every boundary point
of the inside lies on the curve.  (Local constancy of the winding number: a
boundary point off the curve would inherit the non-zero winding number of the
nearby inside points, hence lie in the *open* inside.) -/
theorem frontier_jordanInside_subset {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    frontier (jordanInside γ) ⊆ jordanImage γ := by
  intro x hx
  by_contra hxim
  have hxcl : x ∈ closure (jordanInside γ) := hx.1
  have hxnot : x ∉ jordanInside γ := by
    have hint : interior (jordanInside γ) = jordanInside γ :=
      (isOpen_jordanInside h).interior_eq
    intro hmem
    exact hx.2 (by rw [hint]; exact hmem)
  obtain ⟨r, hr, -, hconst⟩ := exists_ball_off_curve h hxim
  obtain ⟨y, hyin, hy⟩ := Metric.mem_closure_iff.1 hxcl r hr
  have hyball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact hy
  have : loopWind x γ ≠ 0 := by
    rw [← hconst y hyball]
    exact hyin.2
  exact hxnot ⟨hxim, this⟩

/-- **One half of the frontier statement for the outside**: every boundary point
of the outside lies on the curve. -/
theorem frontier_jordanOutside_subset {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    frontier (jordanOutside γ) ⊆ jordanImage γ := by
  intro x hx
  by_contra hxim
  have hxcl : x ∈ closure (jordanOutside γ) := hx.1
  have hxnot : x ∉ jordanOutside γ := by
    have hint : interior (jordanOutside γ) = jordanOutside γ :=
      (isOpen_jordanOutside h).interior_eq
    intro hmem
    exact hx.2 (by rw [hint]; exact hmem)
  obtain ⟨r, hr, -, hconst⟩ := exists_ball_off_curve h hxim
  obtain ⟨y, hyout, hy⟩ := Metric.mem_closure_iff.1 hxcl r hr
  have hyball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact hy
  have : loopWind x γ = 0 := by
    rw [← hconst y hyball]
    exact hyout.2
  exact hxnot ⟨hxim, this⟩

/-- **Separation from a point of non-zero winding number.**  Once the inside is
known to be non-empty, the complement of the curve is disconnected. -/
theorem not_isPreconnected_compl {γ : ℝ → ℂ} (h : IsJordanCurve γ)
    (hin : (jordanInside γ).Nonempty) :
    ¬ IsPreconnected (jordanImage γ)ᶜ := by
  intro hpre
  obtain ⟨u, hu⟩ := hin
  obtain ⟨v, hv⟩ := jordanOutside_nonempty h
  have hcover : (jordanImage γ)ᶜ ⊆ jordanInside γ ∪ jordanOutside γ :=
    le_of_eq (jordanInside_union_jordanOutside γ).symm
  obtain ⟨w, -, hw⟩ := hpre (jordanInside γ) (jordanOutside γ) (isOpen_jordanInside h)
    (isOpen_jordanOutside h) hcover ⟨u, hu.1, hu⟩ ⟨v, hv.1, hv⟩
  exact (Set.disjoint_left.1 (jordanInside_disjoint_jordanOutside γ)) hw.1 hw.2

/-- **The link between the polygon interior and the Jordan inside.**  A point
`x` off the curve, at distance `d` from it, around which some `d`-fine inscribed
polygon of the curve winds non-trivially, belongs to the inside. -/
theorem jordanInside_nonempty_of_ptWind_ne_zero {γ : ℝ → ℂ} (h : IsJordanCurve γ)
    {d : ℝ} (hd : 0 < d) {n : ℕ} (x : ℂ) (hxoff : x ∉ jordanImage γ)
    (hfar : LoopFar x γ d) (hfine : LoopFine γ d n)
    (hne : HexArea.ptWind x (sampleChain γ n) ≠ 0) :
    (jordanInside γ).Nonempty := by
  refine ⟨x, hxoff, ?_⟩
  rw [loopWind_eq_windSum x γ d hd hfar hfine,
    windSum_eq_ptWind x γ h.loop n hfine.pos]
  exact hne

/-! ## A modulus of injectivity -/

/-- **Modulus of injectivity of a Jordan curve** (see
`RequestProject.JordanParamModulus`): points of the curve that are close in the
plane come from parameters that are close on the parameter circle.  This is the
quantitative form of injectivity used when approximating the curve by
polygons. -/
theorem exists_jordan_param_modulus {γ : ℝ → ℂ} (h : IsJordanCurve γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) < η → circGap s t < δ :=
  exists_param_modulus h.cont
    (fun _ hs _ ht hst => circGap_eq_zero_of_eq h.loop h.inj hs ht hst) hδ

/-! ## The curve is nowhere dense

A Jordan curve has empty interior: no disc is contained in its trace.  The proof
is the classical "a punctured circle is connected" argument.  If a disc were
contained in the trace, then a small circle around a suitable centre would be
covered by the image of a *single* parameter window on which `γ` is injective;
cutting that window at an interior parameter splits the punctured circle into
two disjoint non-empty relatively closed pieces, contradicting connectedness of
the punctured circle (`isConnected_sphere_diff_singleton`).

This is the plane-topology input needed to move points off the curve, e.g. when
a point of non-zero winding number produced by an approximating polygon happens
to lie on the curve. -/

/-- If the trace of the loop has non-empty interior, then it contains a disc
whose centre is different from the base point `γ 0`. -/
lemma exists_ball_subset_image_ne_start {γ : ℝ → ℂ}
    (hne : (interior (jordanImage γ)).Nonempty) :
    ∃ (x : ℂ) (r : ℝ), 0 < r ∧ Metric.ball x r ⊆ jordanImage γ ∧ x ≠ γ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hsub' : Metric.ball x r ⊆ jordanImage γ := hsub.trans interior_subset
  by_cases hx0 : x = γ 0
  · refine ⟨x + ((r / 2 : ℝ) : ℂ), r / 2, by linarith, ?_, ?_⟩
    · intro z hz
      apply hsub'
      rw [Metric.mem_ball] at hz ⊢
      have htri : dist z x ≤ dist z (x + ((r / 2 : ℝ) : ℂ)) + dist (x + ((r / 2 : ℝ) : ℂ)) x :=
        dist_triangle _ _ _
      have h2 : dist (x + ((r / 2 : ℝ) : ℂ)) x = r / 2 := by
        rw [dist_eq_norm]
        simp [abs_of_pos, hr]
      rw [h2] at htri
      linarith
    · rw [← hx0]
      intro hEq
      have hzero : ((r / 2 : ℝ) : ℂ) = 0 := by
        have := congrArg (fun z => z - x) hEq
        simpa using this
      simp at hzero
      linarith
  · exact ⟨x, r, hr, hsub', hx0⟩

/-- **A Jordan curve has empty interior.** -/
theorem interior_jordanImage_eq_empty {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    interior (jordanImage γ) = ∅ := by
  by_contra hcon
  obtain ⟨x, r, hr, hball, hx0⟩ :=
    exists_ball_subset_image_ne_start (Set.nonempty_iff_ne_empty.2 hcon)
  obtain ⟨t₀, ht₀, hxt₀⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = x := hball (Metric.mem_ball_self hr)
  have ht0pos : 0 < t₀ := by
    rcases lt_or_eq_of_le ht₀.1 with h' | h'
    · exact h'
    · exact absurd (by rw [← hxt₀, ← h']) hx0
  have ht0lt : t₀ < 1 := by
    rcases lt_or_eq_of_le ht₀.2 with h' | h'
    · exact h'
    · exact absurd (by rw [← hxt₀, h', h.loop]) hx0
  set δ : ℝ := min t₀ (1 - t₀) / 2 with hδdef
  have hδ : 0 < δ := by
    have : 0 < min t₀ (1 - t₀) := lt_min ht0pos (by linarith)
    simp only [hδdef]; linarith
  have hδ1 : δ < t₀ := by
    have : min t₀ (1 - t₀) ≤ t₀ := min_le_left _ _
    simp only [hδdef]; linarith
  have hδ2 : δ < 1 - t₀ := by
    have : min t₀ (1 - t₀) ≤ 1 - t₀ := min_le_right _ _
    simp only [hδdef]; linarith
  set J : Set ℝ := Set.Icc (t₀ - δ) (t₀ + δ) with hJdef
  have hJsub : J ⊆ Set.Ico (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJsub' : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨(hJsub ht).1, le_of_lt (hJsub ht).2⟩
  have hinjJ : Set.InjOn γ J := h.inj.mono hJsub
  have hJclosed : IsClosed J := by rw [hJdef]; exact isClosed_Icc
  -- the part of the curve outside the parameter window stays away from `x`
  set Kset : Set ℝ := Set.Icc (0 : ℝ) 1 \ Set.Ioo (t₀ - δ) (t₀ + δ) with hKdef
  have hKcompact : IsCompact (γ '' Kset) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (h.cont.mono Set.diff_subset)
  have hxK : x ∉ γ '' Kset := by
    rintro ⟨t, ⟨ht, htn⟩, hxt⟩
    by_cases ht1 : t = 1
    · rw [ht1, h.loop] at hxt
      exact hx0 hxt.symm
    · have h1 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      have h2 : t₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨ht₀.1, ht0lt⟩
      have heq : t = t₀ := h.inj h1 h2 (by rw [hxt, hxt₀])
      exact htn ⟨by rw [heq]; linarith, by rw [heq]; linarith⟩
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.isOpen_iff.1 hKcompact.isClosed.isOpen_compl x hxK
  set ρ : ℝ := min r ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := by
    have : 0 < min r ρ₀ := lt_min hr hρ₀
    simp only [hρdef]; linarith
  have hρr : ρ < r := by
    have : min r ρ₀ ≤ r := min_le_left _ _
    simp only [hρdef]; linarith
  have hρρ₀ : ρ < ρ₀ := by
    have : min r ρ₀ ≤ ρ₀ := min_le_right _ _
    simp only [hρdef]; linarith
  -- a small circle around `x` is covered by the parameter window
  have hsphere_sub : Metric.sphere x ρ ⊆ γ '' J := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hz1 : z ∈ Metric.ball x r := by rw [Metric.mem_ball, hz]; exact hρr
    have hz2 : z ∈ Metric.ball x ρ₀ := by rw [Metric.mem_ball, hz]; exact hρρ₀
    obtain ⟨t, ht, htz⟩ := hball hz1
    refine ⟨t, ?_, htz⟩
    by_contra htn
    rw [hJdef] at htn
    exact (hρ₀sub hz2) ⟨t, ⟨ht, fun hmem => htn ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩⟩, htz⟩
  -- the parameters of the circle
  set A : Set ℝ := J ∩ γ ⁻¹' (Metric.sphere x ρ) with hAdef
  have hAclosed : IsClosed A :=
    (h.cont.mono hJsub').preimage_isClosed_of_isClosed hJclosed Metric.isClosed_sphere
  have hAsub : A ⊆ J := Set.inter_subset_left
  have hAcompact : IsCompact A :=
    IsCompact.of_isClosed_subset isCompact_Icc hAclosed (hAsub.trans hJsub')
  have hAmem : ∀ t ∈ A, γ t ∈ Metric.sphere x ρ := fun _ ht => ht.2
  have hmemA : ∀ z ∈ Metric.sphere x ρ, ∃ t ∈ A, γ t = z := by
    intro z hz
    obtain ⟨t, ht, htz⟩ := hsphere_sub hz
    exact ⟨t, ⟨ht, by rw [Set.mem_preimage, htz]; exact hz⟩, htz⟩
  have hcov : Metric.sphere x ρ ⊆ γ '' A := by
    intro z hz
    obtain ⟨t, ht, htz⟩ := hmemA z hz
    exact ⟨t, ht, htz⟩
  -- three distinct points on the circle give three distinct parameters
  obtain ⟨t1, ht1, ht1e⟩ := hmemA (x + (ρ : ℂ)) (by simp [abs_of_pos hρ])
  obtain ⟨t2, ht2, ht2e⟩ := hmemA (x - (ρ : ℂ)) (by simp [abs_of_pos hρ])
  obtain ⟨t3, ht3, ht3e⟩ := hmemA (x + (ρ : ℂ) * I) (by simp [abs_of_pos hρ])
  have hd12 : t1 ≠ t2 := by
    rintro rfl; rw [ht1e] at ht2e
    have := congrArg Complex.re ht2e
    simp at this; linarith
  have hd13 : t1 ≠ t3 := by
    rintro rfl; rw [ht1e] at ht3e
    have := congrArg Complex.re ht3e
    simp at this; linarith
  have hd23 : t2 ≠ t3 := by
    rintro rfl; rw [ht2e] at ht3e
    have := congrArg Complex.re ht3e
    simp at this; linarith
  set u := sInf A with hu
  set v := sSup A with hv
  have huA : u ∈ A := hAcompact.sInf_mem ⟨t1, ht1⟩
  have hvA : v ∈ A := hAcompact.sSup_mem ⟨t1, ht1⟩
  have hlow : ∀ t ∈ A, u ≤ t := fun t ht => csInf_le hAcompact.bddBelow ht
  have hhigh : ∀ t ∈ A, t ≤ v := fun t ht => le_csSup hAcompact.bddAbove ht
  -- a cut parameter strictly between the extreme ones
  obtain ⟨s, hsA, hsu, hsv⟩ : ∃ s ∈ A, s ≠ u ∧ s ≠ v := by
    by_contra hcon'
    push_neg at hcon'
    have e1 : t1 = u ∨ t1 = v := by
      by_cases hh : t1 = u
      · exact Or.inl hh
      · exact Or.inr (hcon' t1 ht1 hh)
    have e2 : t2 = u ∨ t2 = v := by
      by_cases hh : t2 = u
      · exact Or.inl hh
      · exact Or.inr (hcon' t2 ht2 hh)
    have e3 : t3 = u ∨ t3 = v := by
      by_cases hh : t3 = u
      · exact Or.inl hh
      · exact Or.inr (hcon' t3 ht3 hh)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      first
        | exact hd12 (e1.trans e2.symm)
        | exact hd13 (e1.trans e3.symm)
        | exact hd23 (e2.trans e3.symm)
  -- cutting the circle at `γ s` disconnects it
  have hus : u < s := lt_of_le_of_ne (hlow s hsA) (Ne.symm hsu)
  have hsv' : s < v := lt_of_le_of_ne (hhigh s hsA) hsv
  have hAsub' : A ⊆ Set.Icc (t₀ - δ) (t₀ + δ) := by rw [← hJdef]; exact hAsub
  have hIcc1 : Set.Icc u s ⊆ J := by
    rw [hJdef]
    exact Set.Icc_subset_Icc (hAsub' huA).1 (hAsub' hsA).2
  have hIcc2 : Set.Icc s v ⊆ J := by
    rw [hJdef]
    exact Set.Icc_subset_Icc (hAsub' hsA).1 (hAsub' hvA).2
  have hC1 : IsClosed (γ '' Set.Icc u s) :=
    (isCompact_Icc.image_of_continuousOn (h.cont.mono (hIcc1.trans hJsub'))).isClosed
  have hC2 : IsClosed (γ '' Set.Icc s v) :=
    (isCompact_Icc.image_of_continuousOn (h.cont.mono (hIcc2.trans hJsub'))).isClosed
  have hconn : IsConnected (Metric.sphere x ρ \ {γ s}) :=
    isConnected_sphere_diff_singleton x hρ (hAmem s hsA)
  have hcover : Metric.sphere x ρ \ {γ s} ⊆ γ '' Set.Icc u s ∪ γ '' Set.Icc s v := by
    rintro z ⟨hz, -⟩
    obtain ⟨t, ht, htz⟩ := hcov hz
    rcases le_total t s with hts | hts
    · exact Or.inl ⟨t, ⟨hlow t ht, hts⟩, htz⟩
    · exact Or.inr ⟨t, ⟨hts, hhigh t ht⟩, htz⟩
  have hne1 : ((Metric.sphere x ρ \ {γ s}) ∩ γ '' Set.Icc u s).Nonempty := by
    refine ⟨γ u, ⟨hAmem u huA, ?_⟩, ⟨u, ⟨le_refl u, le_of_lt hus⟩, rfl⟩⟩
    simp only [Set.mem_singleton_iff]
    intro hEq
    exact (ne_of_lt hus) (hinjJ (hAsub huA) (hAsub hsA) hEq)
  have hne2 : ((Metric.sphere x ρ \ {γ s}) ∩ γ '' Set.Icc s v).Nonempty := by
    refine ⟨γ v, ⟨hAmem v hvA, ?_⟩, ⟨v, ⟨le_of_lt hsv', le_refl v⟩, rfl⟩⟩
    simp only [Set.mem_singleton_iff]
    intro hEq
    exact (ne_of_lt hsv') (hinjJ (hAsub hvA) (hAsub hsA) hEq).symm
  obtain ⟨z, ⟨-, hzp⟩, hz1, hz2⟩ :=
    isPreconnected_closed_iff.1 hconn.isPreconnected _ _ hC1 hC2 hcover hne1 hne2
  obtain ⟨a, ha, hza⟩ := hz1
  obtain ⟨b, hb, hzb⟩ := hz2
  have hab : a = b := hinjJ (hIcc1 ha) (hIcc2 hb) (by rw [hza, hzb])
  have has : a = s := le_antisymm ha.2 (by rw [hab]; exact hb.1)
  exact hzp (by rw [Set.mem_singleton_iff, ← hza, has])

/-- The complement of a Jordan curve is dense: equivalently, the curve is
nowhere dense (it is closed with empty interior). -/
theorem dense_compl_jordanImage {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    Dense (jordanImage γ)ᶜ := by
  exact interior_eq_empty_iff_dense_compl.1 (interior_jordanImage_eq_empty h)

/-! ## The unconditional part of the theorem -/

/-- **What is proved unconditionally here about the complement of a Jordan
curve**: it is the disjoint union of two open sets, one bounded and one
unbounded and non-empty, the frontier of each is contained in the curve, and the
curve itself has empty interior.  The full Jordan curve theorem
(`jordan_curve_theorem`) adds that the bounded part is non-empty, that both
parts are connected, and that the two frontier inclusions are equalities. -/
theorem jordan_complement_structure {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    ∃ U W : Set ℂ,
      IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ U ∪ W = (jordanImage γ)ᶜ ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded W ∧ W.Nonempty ∧
        frontier U ⊆ jordanImage γ ∧ frontier W ⊆ jordanImage γ ∧
        interior (jordanImage γ) = ∅ :=
  ⟨jordanInside γ, jordanOutside γ, isOpen_jordanInside h, isOpen_jordanOutside h,
    jordanInside_disjoint_jordanOutside γ, jordanInside_union_jordanOutside γ,
    isBounded_jordanInside h, not_isBounded_jordanOutside h, jordanOutside_nonempty h,
    frontier_jordanInside_subset h, frontier_jordanOutside_subset h,
    interior_jordanImage_eq_empty h⟩

/-! ## The remaining classical inputs -/

/-- **Jordan separation** (open).  The complement of a Jordan curve is
disconnected: some point has non-zero winding number.

Intended route, entirely inside the present development.  The polygon side is
**proved**: a simple closed polygon with at least four vertices has a point of
non-zero winding number (`exists_ptWind_ne_zero_of_simple`,
`RequestProject.JordanPolygonInterior`), and a point of non-zero polygon winding
number that lies off the curve gives a point of the inside
(`jordanInside_nonempty_of_ptWind_ne_zero`, proved just above).  What is still
missing are the two genuinely approximation-theoretic steps:

* a *simple* polygonal approximation of the curve — an inscribed polygon of a
  Jordan curve need not be simple, so the vertices have to be chosen with care
  (this is where injectivity of `γ` on `[0,1)` enters);
* the point of non-zero winding number of that polygon has to be chosen at
  positive distance from the curve. -/
theorem jordanInside_nonempty {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    (jordanInside γ).Nonempty := by
  sorry

/-- **No further components inside** (open): the inside is connected. -/
theorem isConnected_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    IsConnected (jordanInside γ) := by
  sorry

/-- **No further components outside** (open): the outside is connected. -/
theorem isConnected_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    IsConnected (jordanOutside γ) := by
  sorry

/-- **The curve is the frontier of the inside** (open). -/
theorem frontier_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    frontier (jordanInside γ) = jordanImage γ := by
  sorry

/-- **The curve is the frontier of the outside** (open). -/
theorem frontier_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    frontier (jordanOutside γ) = jordanImage γ := by
  sorry

/-! ## The Jordan curve theorem -/

/-- **The Jordan curve theorem.**  The complement of a Jordan curve `γ` in the
plane is the disjoint union of two non-empty connected open sets, one bounded
and one unbounded, each of which has the curve as its frontier. -/
theorem jordan_curve_theorem {γ : ℝ → ℂ} (h : IsJordanCurve γ) :
    ∃ U W : Set ℂ,
      IsOpen U ∧ IsOpen W ∧ IsConnected U ∧ IsConnected W ∧
        Disjoint U W ∧ U ∪ W = (jordanImage γ)ᶜ ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded W ∧
        frontier U = jordanImage γ ∧ frontier W = jordanImage γ :=
  ⟨jordanInside γ, jordanOutside γ, isOpen_jordanInside h, isOpen_jordanOutside h,
    isConnected_jordanInside h, isConnected_jordanOutside h,
    jordanInside_disjoint_jordanOutside γ, jordanInside_union_jordanOutside γ,
    isBounded_jordanInside h, not_isBounded_jordanOutside h,
    frontier_jordanInside h, frontier_jordanOutside h⟩

end JordanCurve
