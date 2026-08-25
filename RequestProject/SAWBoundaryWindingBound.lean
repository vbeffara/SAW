/-
# The boundary winding bound

The boundary evaluation of Duminil-Copin & Smirnov (Step 3 of the proof of
Lemma 2) needs one geometric input, over and above the telescoping law
`freshTrail_winding_angle` (which pins the winding of a configuration *modulo*
`2π`): a configuration whose final mid-edge *leaves* the strip makes at most
half a full turn,

  `freshTrail_boundary_winding_bound : |γ.winding| ≤ π`.

This is the only place where the self-avoidance of the configuration and the
simple connectivity of the strip are used.  It is stated here with `sorry`; all
three remaining boundary statements of `SAWStripBoundarySum.lean`
(`alphaTrail_winding_bound`, `betaTrail_winding_bound`, `bdry_E_re_nonneg`) are
*derived* from it in this file, so it is the single remaining geometric input
of the boundary evaluation.

The derivation is the "`cos(3θ/8) > 0`" computation of the paper: if the
direction `d` of the final mid-edge has `arg d ≡ W (mod 2π)`, then

  `Re (d · e^{-iσW} x^ℓ) = ‖d‖ · cos((1 - σ) W) · x^ℓ`,

and with `σ = 5/8` and `|W| ≤ π` the cosine is `cos(3W/8) ≥ cos(3π/8) > 0`.
-/

import RequestProject.Imports
import RequestProject.SAWFreshWindingAngle
import RequestProject.SAWStokesSum
import RequestProject.SAWArcPolygon
import RequestProject.SAWExitFamilies

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## The real part of a boundary contribution -/

/-- If the argument of `d` agrees with `W` modulo `2π`, the real part of
`d · e^{-i s W} x^n` is `‖d‖ · cos((1 - s) W) · x^n`. -/
lemma re_mul_walkWeight (d : ℂ) (W s x : ℝ) (n : ℕ) (k : ℤ)
    (hk : Complex.arg d - W = 2 * Real.pi * k) :
    (d * walkWeight W n x s).re = ‖d‖ * Real.cos ((1 - s) * W) * x ^ n := by
  have harg : Complex.arg d = W + 2 * Real.pi * k := by linarith
  unfold walkWeight
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I d]
  rw [show (-Complex.I * (s : ℂ) * (W : ℂ)) = ((-(s * W) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    ← Complex.ofReal_pow, mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add]
  rw [Complex.mul_re, Complex.mul_re]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [harg]
  have hc : Real.cos (W + 2 * Real.pi * k + -(s * W)) = Real.cos ((1 - s) * W) := by
    rw [show W + 2 * Real.pi * (k : ℝ) + -(s * W) = (1 - s) * W + (k : ℝ) * (2 * Real.pi) by
      ring]
    exact Real.cos_add_int_mul_two_pi ((1 - s) * W) k
  rw [hc]
  ring

/-- The real part of the contribution of a single configuration to a boundary
mid-edge, in terms of the winding. -/
lemma freshTrail_dir_weight_re {T L : ℕ} {v w : HexVertex}
    (γ : FreshTrail T L v w) :
    ((correctHexEmbed w - correctHexEmbed v) * γ.weight).re
      = ‖correctHexEmbed w - correctHexEmbed v‖
        * Real.cos ((1 - sigma) * γ.winding) * xc ^ γ.len := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (freshTrail_winding_angle γ)
  exact re_mul_walkWeight _ _ _ _ _ (-k) (by push_cast; linarith)

/-- `cos(3W/8) > 0` for `|W| ≤ π`: the positivity at the heart of the boundary
evaluation. -/
lemma boundary_cos_pos' {W : ℝ} (hW : |W| ≤ Real.pi) :
    0 < Real.cos ((1 - sigma) * W) := by
  have hpi := Real.pi_pos
  rw [abs_le] at hW
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> rw [sigma] <;> nlinarith [hW.1, hW.2]

/-! ## The geometric input -/

/-! ### Classification of the exit mid-edges

A configuration can only leave the strip `S_{T,L}` through one of four
families of mid-edges, in the notation of Duminil-Copin & Smirnov:

* `α`  — the left boundary: `next` a FALSE vertex on the diagonal `x + y = 0`;
* `β`  — the right boundary: `next` a TRUE vertex on the diagonal `x + y = -T`;
* `ε₁` — the lower slanted side: `next` a TRUE vertex with `x = -L`;
* `ε₂` — the upper slanted side: `next` a FALSE vertex with `x = L`.
-/

/-- **Exit classification.**  If `prev` lies in the strip, `next` does not, and
they are adjacent, then `next` belongs to one of the four boundary families
`α`, `β`, `ε₁`, `ε₂`. -/
lemma hex_exit_classify {T L : ℕ} {prev next : HexVertex}
    (hin : PaperFinStrip T L prev) (hout : ¬ PaperFinStrip T L next)
    (hadj : hexGraph.Adj prev next) :
    (next.2.2 = false ∧ next.1 + next.2.1 = 0) ∨
    (next.2.2 = true ∧ next.1 + next.2.1 = -(T:ℤ)) ∨
    (next.2.2 = true ∧ next.1 = -(L:ℤ)) ∨
    (next.2.2 = false ∧ next.1 = (L:ℤ)) := by
  obtain ⟨xp, yp, bp⟩ := prev
  obtain ⟨xn, yn, bn⟩ := next
  simp only [PaperFinStrip, PaperInfStrip] at hin hout
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3 <;> subst h1 <;>
    subst h2 <;>
    simp only [if_true, if_false, Bool.false_eq_true, reduceCtorEq, false_and, true_and,
      false_or, or_false] at hin hout ⊢ <;> omega

/-! ### The three remaining exit families

The `α` family is settled by `freshTrail_left_exit_winding`
(`RequestProject.SAWArcPolygon`): there the exit point embeds onto the line
`re = 0`, so the closing chord back to `correctHexEmbed hexOrigin = 0` runs
inside that line, the embedded arc is *already* a simple closed polygon, and
the Umlaufsatz gives the winding exactly.

For the other three families the closing chord would cross the strip, so the
arc has to be closed by a *polyline* running around the strip: from the exit
point one first escapes away from the strip along a direction on which an
affine functional separating the exit point from all the other arc vertices
increases, then travels around to a far corner and back to `0`.  The resulting
polygon is again simple, and the same Umlaufsatz computation bounds the
turning of the arc by `π`.  These three statements are the only remaining
geometric input of the whole boundary evaluation. -/

/-- The winding bound for the right (`β`) exit family: `next` a TRUE vertex on
the diagonal `x + y = -T`, which embeds strictly to the right of the strip. -/
theorem freshTrail_right_exit_winding_bound {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next)
    (hprev : prev ≠ paperStart) (hnt : next.2.2 = true)
    (hs : next.1 + next.2.1 = -(T:ℤ)) :
    |γ.winding| ≤ Real.pi :=
  ExitWinding.right_exit_bound γ hout hprev hnt hs

/-- The winding bound for the lower slanted (`ε₁`) exit family: `next` a TRUE
vertex with `x = -L`. -/
theorem freshTrail_lower_exit_winding_bound {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next)
    (hprev : prev ≠ paperStart) (hnt : next.2.2 = true)
    (hx : next.1 = -(L:ℤ)) :
    |γ.winding| ≤ Real.pi :=
  ExitWinding.lower_exit_bound γ hout hprev hnt hx

/-- The winding bound for the upper slanted (`ε₂`) exit family: `next` a FALSE
vertex with `x = L`. -/
theorem freshTrail_upper_exit_winding_bound {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next)
    (hprev : prev ≠ paperStart) (hnf : next.2.2 = false)
    (hx : next.1 = (L:ℤ)) :
    |γ.winding| ≤ Real.pi :=
  ExitWinding.upper_exit_bound γ hout hprev hnf hx

/-- **The boundary winding bound.**  A configuration in the strip which does
not return to the starting vertex and whose final mid-edge leaves the strip
winds by at most half a turn.

Geometrically: the strip is a simply-connected domain, the configuration is a
self-avoiding path (`freshTrail_isPath`) starting at the boundary mid-edge `a`
and ending at a mid-edge on the boundary of the strip; such an arc cannot make
a full extra revolution, so its total turning lies in `[-π, π]`.

The hypothesis `prev ≠ paperStart` cannot be dropped: a configuration that
returns to the starting vertex leaves the strip through the initial mid-edge
`a` (`freshTrail_next_eq_hexOrigin`) and closes up into a loop, whose winding
is `±4π/3` (`paperStart_inner_winding_one`, `paperStart_inner_winding_two`).
Every boundary mid-edge used in the boundary evaluation is based at a vertex
other than `paperStart`, so the hypothesis is available at each use. -/
theorem freshTrail_boundary_winding_bound {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next)
    (hprev : prev ≠ paperStart) :
    |γ.winding| ≤ Real.pi := by
  have hin : PaperFinStrip T L prev := γ.in_strip prev γ.walk.end_mem_support
  rcases hex_exit_classify hin hout γ.adj with ⟨hf, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hx⟩ | ⟨hf, hx⟩
  · rw [freshTrail_left_exit_winding γ hout hprev hf hs]
    by_cases h : 0 < (correctHexEmbed next).im
    · rw [if_pos h, abs_of_nonneg Real.pi_pos.le]
    · rw [if_neg h, abs_neg, abs_of_nonneg Real.pi_pos.le]
  · exact freshTrail_right_exit_winding_bound γ hout hprev ht hs
  · exact freshTrail_lower_exit_winding_bound γ hout hprev ht hx
  · exact freshTrail_upper_exit_winding_bound γ hout hprev hf hx

/-- **Every boundary mid-edge contributes a non-negative real part.**  This is
the sign statement the paper uses to discard the escape term. -/
theorem freshObs_dir_re_nonneg (T L : ℕ) (v w : HexVertex)
    (hout : ¬ PaperFinStrip T L w) (hv : v ≠ paperStart) :
    0 ≤ ((correctHexEmbed w - correctHexEmbed v) * freshObs T L v w).re := by
  set d : ℂ := correctHexEmbed w - correctHexEmbed v with hd
  have hsum : d * freshObs T L v w = ∑' γ : FreshTrail T L v w, d * γ.weight := by
    rw [freshObs, tsum_mul_left]
  rw [hsum, ← Complex.reCLM_apply,
    ← ((Summable.of_finite (f := fun γ : FreshTrail T L v w => d * γ.weight)).hasSum.mapL
      Complex.reCLM).tsum_eq]
  refine tsum_nonneg fun γ => ?_
  rw [Complex.reCLM_apply, freshTrail_dir_weight_re γ]
  have h1 : (0 : ℝ) ≤ ‖d‖ := norm_nonneg _
  have h2 : 0 < Real.cos ((1 - sigma) * γ.winding) :=
    boundary_cos_pos' (freshTrail_boundary_winding_bound γ hout hv)
  have h3 : (0 : ℝ) < xc ^ γ.len := pow_pos xc_pos _
  positivity

end
