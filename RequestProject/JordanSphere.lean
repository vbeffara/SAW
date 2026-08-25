/-
# Circles in the plane with one point removed

A small piece of plane topology needed by the Jordan curve development: a circle
in `ℂ` with one point removed is still connected (it is an open arc).  Mathlib
provides connectedness of spheres (`isConnected_sphere`) but not of a punctured
sphere, so it is proved here by exhibiting the punctured circle as the image of
an open interval under `circleMap`.

This is used in `RequestProject.JordanCurveTheorem` to prove that a Jordan curve
has empty interior: a circle contained in the trace of the curve would be split
into two disjoint non-empty relatively closed pieces by the two sub-arcs of the
curve determined by a parameter cut.
-/

import RequestProject.Imports

open Real Complex Set Metric

noncomputable section

namespace JordanCurve

/-- A circle of positive radius with the point `circleMap c R θ₀` removed is the
image of the open interval `(θ₀, θ₀ + 2π)` under `circleMap c R`. -/
theorem sphere_diff_singleton_eq_image (c : ℂ) {R : ℝ} (hR : 0 < R) (θ₀ : ℝ) :
    Metric.sphere c R \ {circleMap c R θ₀} = circleMap c R '' Set.Ioo θ₀ (θ₀ + 2 * π) := by
  have hrange : Set.range (circleMap c R) = Metric.sphere c R := by
    rw [range_circleMap, abs_of_pos hR]
  have hIoc : circleMap c R '' Set.Ioc θ₀ (θ₀ + 2 * π) = Metric.sphere c R := by
    rw [(periodic_circleMap c R).image_Ioc Real.two_pi_pos θ₀, hrange]
  apply Set.Subset.antisymm
  · rintro z ⟨hz, hzne⟩
    rw [← hIoc] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 ?_⟩, rfl⟩
    rintro rfl
    exact hzne (by simpa using (periodic_circleMap c R θ₀))
  · rintro z ⟨θ, hθ, rfl⟩
    refine ⟨circleMap_mem_sphere c hR.le θ, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hEq
    have : θ = θ₀ := eq_of_circleMap_eq hR.ne'
      (by rw [abs_lt]; constructor <;> [linarith [hθ.1, Real.pi_pos]; linarith [hθ.2]]) hEq
    exact absurd this (ne_of_gt hθ.1)

/-- **A punctured circle in the plane is connected.** -/
theorem isConnected_sphere_diff_singleton (c : ℂ) {R : ℝ} (hR : 0 < R) {p : ℂ}
    (hp : p ∈ Metric.sphere c R) : IsConnected (Metric.sphere c R \ {p}) := by
  obtain ⟨θ₀, rfl⟩ : ∃ θ, circleMap c R θ = p := by
    have : p ∈ Set.range (circleMap c R) := by rw [range_circleMap, abs_of_pos hR]; exact hp
    exact this
  rw [sphere_diff_singleton_eq_image c hR θ₀]
  exact (isConnected_Ioo (by linarith [Real.two_pi_pos])).image _
    (continuous_circleMap c R).continuousOn

end JordanCurve
