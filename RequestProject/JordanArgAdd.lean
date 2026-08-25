/-
# Angle addition along a chain of points seen from a base point

This is the first file of the *continuous* Jordan curve development
(`RequestProject.JordanCurveTheorem`).  Its purpose is purely quantitative: it
gives the elementary estimates that make the *sum of sweep angles*
`arg ((next - x) / (cur - x))` behave additively along a chain of points that
all stay in a small disc, far away from the base point `x`.

These are exactly the estimates needed to show that the polygonal
approximations of a continuous loop all have the same winding number around `x`
once they are fine enough (`RequestProject.JordanWindSum`), which is the bridge
between the continuous curve and the polygon theory of the `SAWUmlauf*` files
(in particular the point-in-polygon dichotomy
`polygon_ptWind_dichotomy_final`).

## Main results

* `re_ratio_pos` — if `‖v - u‖ < ‖u - x‖` then `((v - x) / (u - x)).re > 0`,
  i.e. the segment `u → v` is seen from `x` under an angle `< π/2`.
* `abs_arg_ratio_lt` — the same statement phrased with `|arg …| < π / 2`.
* `arg_ratio_add` — additivity of the sweep angle at an intermediate point,
  under the two half-turn bounds.
* `arg_chain_telescope` — **the main lemma**: the sweep angles of a chain
  `a 0, …, a m` that stays inside a disc of radius `d / 2` while `x` is at
  distance `≥ d` from every `a j` add up to the sweep angle of the single step
  `a 0 → a m`.
-/

import RequestProject.Imports

open Real Complex

noncomputable section

namespace JordanCurve

/-- If `v` is closer to `u` than `x` is, then the ratio `(v - x) / (u - x)` has
positive real part: seen from `x`, the step `u → v` sweeps less than a right
angle. -/
lemma re_ratio_pos (x u v : ℂ) (h : ‖v - u‖ < ‖u - x‖) :
    0 < ((v - x) / (u - x)).re := by
  have hu : u - x ≠ 0 := by
    intro h0
    rw [h0] at h
    simp only [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  set z : ℂ := (v - x) / (u - x) with hz
  have hz1 : z - 1 = (v - u) / (u - x) := by
    rw [hz]; field_simp; ring
  have hlt : ‖z - 1‖ < 1 := by
    rw [hz1, norm_div, div_lt_one (by positivity)]
    exact h
  have h2 : Complex.normSq (z - 1) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z - 1)]
  have hexp : Complex.normSq (z - 1) = Complex.normSq z - 2 * z.re + 1 := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hnn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  linarith [hexp ▸ h2]

/-- Quantitative half-turn bound: under the same hypothesis the sweep angle of
the step `u → v` seen from `x` is strictly less than `π / 2` in absolute
value. -/
lemma abs_arg_ratio_lt (x u v : ℂ) (h : ‖v - u‖ < ‖u - x‖) :
    |Complex.arg ((v - x) / (u - x))| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_ratio_pos x u v h))

/-- Additivity of the sweep angle at an intermediate point `b`, provided both
partial sweeps are less than a right angle. -/
lemma arg_ratio_add (x a b c : ℂ) (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (h1 : |Complex.arg ((b - x) / (a - x))| < Real.pi / 2)
    (h2 : |Complex.arg ((c - x) / (b - x))| < Real.pi / 2) :
    Complex.arg ((c - x) / (a - x))
      = Complex.arg ((b - x) / (a - x)) + Complex.arg ((c - x) / (b - x)) := by
  have hax : a - x ≠ 0 := sub_ne_zero.2 ha
  have hbx : b - x ≠ 0 := sub_ne_zero.2 hb
  have hcx : c - x ≠ 0 := sub_ne_zero.2 hc
  have hprod : ((b - x) / (a - x)) * ((c - x) / (b - x)) = (c - x) / (a - x) := by
    field_simp
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  have hne1 : (b - x) / (a - x) ≠ 0 := div_ne_zero hbx hax
  have hne2 : (c - x) / (b - x) ≠ 0 := div_ne_zero hcx hbx
  have hsum := (Complex.arg_mul_eq_add_arg_iff hne1 hne2).2
    ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩
  rw [hprod] at hsum
  exact hsum

/-- **Telescoping of the sweep angles along a small chain.**  If all points
`a 0, …, a m` of a chain lie within distance `d / 2` of the starting point
`a 0`, while the base point `x` is at distance at least `d` from each of them,
then the sweep angles of the individual steps add up to the sweep angle of the
single step `a 0 → a m`.

This is what makes the winding number of a polygonal approximation insensitive
to refinement. -/
lemma arg_chain_telescope (x : ℂ) (d : ℝ) (hd : 0 < d) (a : ℕ → ℂ) (m : ℕ)
    (hfar : ∀ j ≤ m, d ≤ ‖a j - x‖)
    (hclose : ∀ j ≤ m, ‖a j - a 0‖ < d / 2) :
    ∑ j ∈ Finset.range m, Complex.arg ((a (j + 1) - x) / (a j - x))
      = Complex.arg ((a m - x) / (a 0 - x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hfar' : ∀ j ≤ m, d ≤ ‖a j - x‖ := fun j hj => hfar j (by omega)
      have hclose' : ∀ j ≤ m, ‖a j - a 0‖ < d / 2 := fun j hj => hclose j (by omega)
      rw [Finset.sum_range_succ, ih hfar' hclose']
      -- the partial sweep `a 0 → a m` is less than a right angle
      have hstep1 : ‖a m - a 0‖ < ‖a 0 - x‖ := by
        have := hclose m (by omega)
        have := hfar 0 (by omega)
        linarith
      have hb1 : |Complex.arg ((a m - x) / (a 0 - x))| < Real.pi / 2 :=
        abs_arg_ratio_lt x (a 0) (a m) hstep1
      -- the last step `a m → a (m+1)` is less than a right angle
      have hstep2 : ‖a (m + 1) - a m‖ < ‖a m - x‖ := by
        have h1 := hclose (m + 1) (by omega)
        have h2 := hclose m (by omega)
        have h3 := hfar m (by omega)
        have : ‖a (m + 1) - a m‖ ≤ ‖a (m + 1) - a 0‖ + ‖a 0 - a m‖ := by
          have := norm_add_le (a (m + 1) - a 0) (a 0 - a m)
          simpa using this
        have h4 : ‖a 0 - a m‖ = ‖a m - a 0‖ := norm_sub_rev _ _
        linarith
      have hb2 : |Complex.arg ((a (m + 1) - x) / (a m - x))| < Real.pi / 2 :=
        abs_arg_ratio_lt x (a m) (a (m + 1)) hstep2
      have ha0 : a 0 ≠ x := by
        intro h0
        have := hfar 0 (by omega)
        rw [h0] at this
        simp at this
        linarith
      have ham : a m ≠ x := by
        intro h0
        have := hfar m (by omega)
        rw [h0] at this
        simp at this
        linarith
      have ham1 : a (m + 1) ≠ x := by
        intro h0
        have := hfar (m + 1) (by omega)
        rw [h0] at this
        simp at this
        linarith
      exact (arg_ratio_add x (a 0) (a m) (a (m + 1)) ha0 ham ham1 hb1 hb2).symm

end JordanCurve
