/-
# Local behaviour of the winding number of a continuous loop

Two consequences of the dog-on-a-leash theorem
(`RequestProject.JordanCloseLoops`) and of the vanishing of the winding number
of a small loop (`RequestProject.JordanWindSum`):

* `loopWind_eq_of_near` / `exists_ball_loopWind_const` — the winding number is a
  **locally constant** function of the base point on the complement of the loop;
* `loopWind_eq_zero_of_far` — it **vanishes far away** from the loop.

Together these say that the "inside" `{x ∉ γ | loopWind x γ ≠ 0}` is a bounded
open set and the "outside" `{x ∉ γ | loopWind x γ = 0}` is an unbounded open
set; this is the starting point of `RequestProject.JordanCurveTheorem`.
-/

import RequestProject.Imports
import RequestProject.JordanCloseLoops

open Real Complex

noncomputable section

namespace JordanCurve

/-! ## Translation invariance -/

@[simp] lemma windSum_translate (x c : ℂ) (γ : ℝ → ℂ) (n : ℕ) :
    windSum (x + c) (fun t => γ t + c) n = windSum x γ n := by
  simp only [windSum, add_sub_add_right_eq_sub]

@[simp] lemma loopWind_translate (x c : ℂ) (γ : ℝ → ℂ) :
    loopWind (x + c) (fun t => γ t + c) = loopWind x γ := by
  simp only [loopWind, windSum_translate]

/-! ## Local constancy -/

/-- **The winding number is locally constant in the base point.**  If `x` is at
distance at least `d` from the loop and `y` is within `d / 16` of `x`, then `γ`
winds the same number of times around `y` as around `x`. -/
theorem loopWind_eq_of_near (γ : ℝ → ℂ) (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hloop : γ 1 = γ 0) (x y : ℂ) (d : ℝ) (hd : 0 < d) (hfar : LoopFar x γ d)
    (hxy : ‖y - x‖ < d / 16) :
    loopWind y γ = loopWind x γ := by
  set c : ℂ := x - y with hc
  set δ : ℝ → ℂ := fun t => γ t + c with hδ
  have hyc : y + c = x := by rw [hc]; ring
  have h1 : loopWind y γ = loopWind x δ := by
    rw [← hyc]
    exact (loopWind_translate y c γ).symm
  have hcnorm : ‖c‖ = ‖y - x‖ := by
    rw [hc, ← norm_neg]
    congr 1
    ring
  have hfar' : LoopFar x γ (7 * d / 8) := fun t ht => le_trans (by linarith) (hfar t ht)
  have hfarδ : LoopFar x δ (7 * d / 8) := by
    intro t ht
    have h2 : δ t - x = (γ t - x) + c := by rw [hδ]; ring
    have h3 : ‖γ t - x‖ ≤ ‖(γ t - x) + c‖ + ‖c‖ := by
      calc ‖γ t - x‖ = ‖((γ t - x) + c) - c‖ := by ring_nf
        _ ≤ ‖(γ t - x) + c‖ + ‖c‖ := norm_sub_le _ _
    have h5 := hfar t ht
    rw [h2]
    rw [hcnorm] at h3
    linarith
  have hδc : ContinuousOn δ (Set.Icc 0 1) := hγc.add continuousOn_const
  have hδloop : δ 1 = δ 0 := by simp only [hδ, hloop]
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖δ t - γ t‖ < 7 * d / 8 / 8 := by
    intro t _
    have : δ t - γ t = c := by rw [hδ]; ring
    rw [this, hcnorm]
    linarith
  have h6 := loopWind_eq_of_close x γ δ (7 * d / 8) (by linarith) hγc hδc hloop hδloop
    hfar' hfarδ hclose
  rw [h1, ← h6]

/-- **Local constancy, ball form.**  Around every point off the loop there is a
ball on which the winding number is constant. -/
theorem exists_ball_loopWind_const (γ : ℝ → ℂ) (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hloop : γ 1 = γ 0) (x : ℂ) (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ x) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, loopWind y γ = loopWind x γ := by
  obtain ⟨d, hd, hfar, _⟩ := exists_fine γ hγc x hx
  refine ⟨d / 16, by positivity, fun y hy => ?_⟩
  have : ‖y - x‖ < d / 16 := by
    rw [← Complex.dist_eq]
    exact Metric.mem_ball.1 hy
  exact loopWind_eq_of_near γ hγc hloop x y d hd hfar this

/-! ## Vanishing far away -/

/-- **The winding number vanishes far away from the loop.**  If the loop stays
inside the disc of radius `R` and `‖x‖ > 9 R`, then `loopWind x γ = 0`. -/
theorem loopWind_eq_zero_of_far (γ : ℝ → ℂ) (hloop : γ 1 = γ 0) (R : ℝ) (hR : 0 < R)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) (x : ℂ) (hx : 9 * R < ‖x‖) :
    loopWind x γ = 0 := by
  set d : ℝ := ‖x‖ - R with hdef
  have hd : 0 < d := by rw [hdef]; linarith
  have hfar : LoopFar x γ d := by
    intro t ht
    have h1 : ‖γ t‖ ≤ R := hbd t ht
    have h2 : ‖x‖ - ‖γ t‖ ≤ ‖γ t - x‖ := by
      have := norm_sub_norm_le x (γ t)
      rw [norm_sub_rev] at this
      linarith
    rw [hdef]
    linarith
  refine loopWind_eq_zero_of_small x γ d hd hloop hfar ?_
  intro t ht
  have h1 : ‖γ t‖ ≤ R := hbd t ht
  have h2 : ‖γ 0‖ ≤ R := hbd 0 (by norm_num)
  have h3 : ‖γ t - γ 0‖ ≤ ‖γ t‖ + ‖γ 0‖ := norm_sub_le _ _
  rw [hdef]
  linarith

end JordanCurve
