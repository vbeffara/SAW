/-
# Connected components of the complement of a Jordan curve

The winding number `loopWind · γ` is locally constant off the curve
(`RequestProject.JordanWindLocal`), hence constant on every connected subset of
the complement.  Consequently the two sets `jordanInside γ` and
`jordanOutside γ` are unions of connected components of the complement, and:

* every connected subset of the complement containing a point far away from the
  curve consists of outside points (`isPreconnected_subset_jordanOutside`);
* the connected component of an inside point is bounded
  (`isBounded_connectedComponentIn_jordanInside`);
* an unbounded connected component of the complement consists of outside points
  (`unbounded_subset_jordanOutside`).

In particular there is exactly one unbounded component and it is part of the
outside; what the remaining open statements of
`RequestProject.JordanCurveTheorem` add to this is that there is exactly one
*bounded* component, and that it is non-empty.
-/

import RequestProject.JordanCurveTheorem

open Real Complex

noncomputable section

namespace JordanCurve

/-- The set of points off the curve with a prescribed winding number is open. -/
lemma isOpen_loopWind_eq {γ : ℝ → ℂ} (h : IsJordanCurve γ) (c : ℝ) :
    IsOpen {z : ℂ | z ∉ jordanImage γ ∧ loopWind z γ = c} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx, hw⟩
  obtain ⟨r, hr, hsub, hconst⟩ := exists_ball_off_curve h hx
  exact ⟨r, hr, fun y hy => ⟨hsub hy, by rw [hconst y hy]; exact hw⟩⟩

/-- The set of points off the curve whose winding number differs from a
prescribed value is open. -/
lemma isOpen_loopWind_ne {γ : ℝ → ℂ} (h : IsJordanCurve γ) (c : ℝ) :
    IsOpen {z : ℂ | z ∉ jordanImage γ ∧ loopWind z γ ≠ c} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx, hw⟩
  obtain ⟨r, hr, hsub, hconst⟩ := exists_ball_off_curve h hx
  exact ⟨r, hr, fun y hy => ⟨hsub hy, by rw [hconst y hy]; exact hw⟩⟩

/-- **The winding number is constant on connected subsets of the complement.** -/
theorem loopWind_eq_of_isPreconnected {γ : ℝ → ℂ} (h : IsJordanCurve γ) {S : Set ℂ}
    (hS : S ⊆ (jordanImage γ)ᶜ) (hpre : IsPreconnected S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    loopWind y γ = loopWind x γ := by
  by_contra hne
  set c := loopWind x γ with hc
  obtain ⟨w, hwS, hw1, hw2⟩ :=
    hpre {z : ℂ | z ∉ jordanImage γ ∧ loopWind z γ = c}
      {z : ℂ | z ∉ jordanImage γ ∧ loopWind z γ ≠ c}
      (isOpen_loopWind_eq h c) (isOpen_loopWind_ne h c)
      (fun z hz => by
        by_cases hzc : loopWind z γ = c
        · exact Or.inl ⟨hS hz, hzc⟩
        · exact Or.inr ⟨hS hz, hzc⟩)
      ⟨x, hx, hS hx, rfl⟩ ⟨y, hy, hS hy, hne⟩
  exact hw2.2 hw1.2

/-- A connected subset of the complement containing an outside point consists of
outside points. -/
theorem isPreconnected_subset_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {S : Set ℂ}
    (hS : S ⊆ (jordanImage γ)ᶜ) (hpre : IsPreconnected S) {x : ℂ} (hx : x ∈ S)
    (hxout : x ∈ jordanOutside γ) : S ⊆ jordanOutside γ := by
  intro y hy
  exact ⟨hS hy, by rw [loopWind_eq_of_isPreconnected h hS hpre hx hy]; exact hxout.2⟩

/-- A connected subset of the complement containing an inside point consists of
inside points. -/
theorem isPreconnected_subset_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {S : Set ℂ}
    (hS : S ⊆ (jordanImage γ)ᶜ) (hpre : IsPreconnected S) {x : ℂ} (hx : x ∈ S)
    (hxin : x ∈ jordanInside γ) : S ⊆ jordanInside γ := by
  intro y hy
  exact ⟨hS hy, by rw [loopWind_eq_of_isPreconnected h hS hpre hx hy]; exact hxin.2⟩

/-- The connected component of an inside point is contained in the inside. -/
theorem connectedComponentIn_subset_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x : ℂ}
    (hx : x ∈ jordanInside γ) :
    connectedComponentIn (jordanImage γ)ᶜ x ⊆ jordanInside γ :=
  isPreconnected_subset_jordanInside h (connectedComponentIn_subset _ _)
    (isPreconnected_connectedComponentIn) (mem_connectedComponentIn hx.1) hx

/-- The connected component of an outside point is contained in the outside. -/
theorem connectedComponentIn_subset_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x : ℂ}
    (hx : x ∈ jordanOutside γ) :
    connectedComponentIn (jordanImage γ)ᶜ x ⊆ jordanOutside γ :=
  isPreconnected_subset_jordanOutside h (connectedComponentIn_subset _ _)
    (isPreconnected_connectedComponentIn) (mem_connectedComponentIn hx.1) hx

/-- **The connected component of an inside point is bounded.** -/
theorem isBounded_connectedComponentIn_jordanInside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x : ℂ}
    (hx : x ∈ jordanInside γ) :
    Bornology.IsBounded (connectedComponentIn (jordanImage γ)ᶜ x) :=
  (isBounded_jordanInside h).subset (connectedComponentIn_subset_jordanInside h hx)

/-- **An unbounded connected subset of the complement consists of outside
points**: in particular the complement has exactly one unbounded connected
component, and it is part of the outside. -/
theorem unbounded_subset_jordanOutside {γ : ℝ → ℂ} (h : IsJordanCurve γ) {S : Set ℂ}
    (hS : S ⊆ (jordanImage γ)ᶜ) (hpre : IsPreconnected S)
    (hub : ¬ Bornology.IsBounded S) : S ⊆ jordanOutside γ := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_jordanImage h
  -- an unbounded set contains a point far from the curve
  obtain ⟨x, hxS, hxfar⟩ : ∃ x ∈ S, 9 * R < ‖x‖ := by
    by_contra hcon
    push_neg at hcon
    refine hub (Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := 9 * R)) ?_)
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hcon z hz
  exact isPreconnected_subset_jordanOutside h hS hpre hxS
    (mem_jordanOutside_of_norm_gt h hR hbd hxfar)

/-- Every point of the complement lying in an unbounded connected component is
an outside point. -/
theorem mem_jordanOutside_of_unbounded_component {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x : ℂ}
    (hx : x ∉ jordanImage γ)
    (hub : ¬ Bornology.IsBounded (connectedComponentIn (jordanImage γ)ᶜ x)) :
    x ∈ jordanOutside γ :=
  unbounded_subset_jordanOutside h (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn hub (mem_connectedComponentIn hx)

/-! ## There is exactly one unbounded component -/

/-- The exterior of a disc in the plane is connected. -/
theorem isConnected_setOf_norm_gt {c : ℝ} (hc : 0 ≤ c) : IsConnected {z : ℂ | c < ‖z‖} := by
  have himg : {z : ℂ | c < ‖z‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) ''
      (Set.Ioi c ×ˢ (Set.univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hn : ‖(r : ℂ) * Complex.exp (θ * I)‖ = |r| := by simp [Complex.norm_exp]
      rw [Set.mem_setOf_eq, hn, abs_of_nonneg (le_trans hc (le_of_lt hr))]
      exact hr
  rw [himg]
  exact IsConnected.image ((isConnected_Ioi).prod isConnected_univ) _ (by fun_prop)

/-- **The complement of a Jordan curve has exactly one unbounded connected
component**: any two points whose components are unbounded have the same
component (and, by `mem_jordanOutside_of_unbounded_component`, that component is
part of the outside). -/
theorem connectedComponentIn_eq_of_unbounded {γ : ℝ → ℂ} (h : IsJordanCurve γ) {x y : ℂ}
    (hx : x ∉ jordanImage γ) (hy : y ∉ jordanImage γ)
    (hxu : ¬ Bornology.IsBounded (connectedComponentIn (jordanImage γ)ᶜ x))
    (hyu : ¬ Bornology.IsBounded (connectedComponentIn (jordanImage γ)ᶜ y)) :
    connectedComponentIn (jordanImage γ)ᶜ x = connectedComponentIn (jordanImage γ)ᶜ y := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_jordanImage h
  set F : Set ℂ := {z : ℂ | 9 * R < ‖z‖} with hF
  have hFconn : IsConnected F := isConnected_setOf_norm_gt (by linarith)
  have hFsub : F ⊆ (jordanImage γ)ᶜ := fun z hz => (far_subset_jordanOutside h hR hbd hz).1
  have key : ∀ z : ℂ, z ∉ jordanImage γ →
      ¬ Bornology.IsBounded (connectedComponentIn (jordanImage γ)ᶜ z) →
      F ⊆ connectedComponentIn (jordanImage γ)ᶜ z := by
    intro z hz hzu
    obtain ⟨w, hwc, hwfar⟩ : ∃ w ∈ connectedComponentIn (jordanImage γ)ᶜ z, 9 * R < ‖w‖ := by
      by_contra hcon
      push_neg at hcon
      refine hzu (Bornology.IsBounded.subset
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 9 * R)) ?_)
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hcon u hu
    have hpre : IsPreconnected (connectedComponentIn (jordanImage γ)ᶜ z ∪ F) :=
      IsPreconnected.union w hwc hwfar isPreconnected_connectedComponentIn hFconn.isPreconnected
    have hsub : connectedComponentIn (jordanImage γ)ᶜ z ∪ F ⊆ (jordanImage γ)ᶜ :=
      Set.union_subset (connectedComponentIn_subset _ _) hFsub
    have hcomp := hpre.subset_connectedComponentIn
      (Set.mem_union_left _ (mem_connectedComponentIn hz)) hsub
    exact fun u hu => hcomp (Set.mem_union_right _ hu)
  have hw : ((10 * R : ℝ) : ℂ) ∈ F := by
    rw [hF, Set.mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < 10 * R)]
    linarith
  rw [connectedComponentIn_eq (key x hx hxu hw), connectedComponentIn_eq (key y hy hyu hw)]

end JordanCurve
