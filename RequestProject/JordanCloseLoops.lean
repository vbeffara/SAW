/-
# Nearby loops have the same winding number ("dog on a leash")

If two loops `γ`, `δ` stay closer to each other than the distance from `x` to
`γ`, then they wind the same number of times around `x`.  This is the second
half of the bridge between a continuous Jordan curve and its polygonal
approximations: `RequestProject.JordanPolygonBridge` identifies the winding
number of a loop with the polygon winding number of its inscribed polygons, and
the present file says that *replacing a loop by a nearby one* — in particular by
a polygon that approximates it — does not change the winding number.

## Main results

* `windSum_eq_of_close` — the discrete statement: for a subdivision that is
  fine for `γ`, and with `δ` within `d / 8` of `γ`, the sweep-angle sums of `γ`
  and of `δ` around `x` agree.  The proof runs the four-point chain
  `γᵢ → δᵢ → δᵢ₊₁ → γᵢ₊₁` inside a single cell through `arg_chain_telescope`,
  and telescopes the resulting "gap angles".
* `loopWind_eq_of_close` — the same statement for `loopWind`.
-/

import RequestProject.Imports
import RequestProject.JordanWindSum

open Real Complex

noncomputable section

namespace JordanCurve

/-- Inverting a sweep ratio of positive real part negates its argument. -/
lemma arg_ratio_symm (x u v : ℂ) (h : ‖v - u‖ < ‖u - x‖) (h' : ‖u - v‖ < ‖v - x‖) :
    Complex.arg ((u - x) / (v - x)) = -Complex.arg ((v - x) / (u - x)) := by
  have hu : 0 < ((v - x) / (u - x)).re := re_ratio_pos x u v h
  have hv : 0 < ((u - x) / (v - x)).re := re_ratio_pos x v u h'
  have hinv : (u - x) / (v - x) = ((v - x) / (u - x))⁻¹ := by
    rw [inv_div]
  have hne : ((v - x) / (u - x)).arg ≠ Real.pi := by
    intro hpi
    have hlt : |((v - x) / (u - x)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu)
    rw [hpi, abs_of_pos Real.pi_pos] at hlt
    linarith [Real.pi_pos]
  rw [hinv, Complex.arg_inv, if_neg hne]

/-- **Discrete dog-on-a-leash.**  Let `x` be at distance at least `d` from both
loops `γ` and `δ`, let the subdivision of order `n` be `d/2`-fine for `γ` (so
every cell of `γ` has diameter `< d/4`), and let `δ` stay within `d/8` of `γ`.
Then the two loops have the same sweep-angle sum of order `n` around `x`. -/
theorem windSum_eq_of_close (x : ℂ) (γ δ : ℝ → ℂ) (d : ℝ) (hd : 0 < d) {n : ℕ}
    (hloopγ : γ 1 = γ 0) (hloopδ : δ 1 = δ 0)
    (hfarγ : LoopFar x γ d) (hfarδ : LoopFar x δ d)
    (hfine : LoopFine γ (d / 2) n)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖δ t - γ t‖ < d / 8) :
    windSum x γ n = windSum x δ n := by
  have hnpos : 0 < n := hfine.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  set g : ℕ → ℂ := fun i => γ ((i : ℝ) / n) with hgdef
  set e : ℕ → ℂ := fun i => δ ((i : ℝ) / n) with hedef
  have hgsucc : ∀ i : ℕ, g (i + 1) = γ (((i : ℝ) + 1) / n) := by
    intro i; simp only [hgdef]; congr 1; push_cast; ring
  have hesucc : ∀ i : ℕ, e (i + 1) = δ (((i : ℝ) + 1) / n) := by
    intro i; simp only [hedef]; congr 1; push_cast; ring
  have hmem : ∀ i : ℕ, i ≤ n → ((i : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
    exact ⟨by positivity, by rw [div_le_one hnR]; linarith⟩
  have hfarg : ∀ i : ℕ, i ≤ n → d ≤ ‖g i - x‖ := fun i hi => hfarγ _ (hmem i hi)
  have hfare : ∀ i : ℕ, i ≤ n → d ≤ ‖e i - x‖ := fun i hi => hfarδ _ (hmem i hi)
  have hgap : ∀ i : ℕ, i ≤ n → ‖e i - g i‖ < d / 8 := fun i hi => hclose _ (hmem i hi)
  -- cells of `γ` have diameter `< d / 4`
  have hmesh : ∀ i : ℕ, i + 1 ≤ n → ‖g (i + 1) - g i‖ < d / 4 := by
    intro i hi
    have h := hfine.2 _ (hmem (i + 1) hi) _ (hmem i (by omega)) ?_
    · rw [hgsucc]
      calc ‖γ (((i : ℝ) + 1) / n) - γ ((i : ℝ) / n)‖ < d / 2 / 2 := by
            have hcast : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
            rw [← hcast]
            exact h
        _ = d / 4 := by ring
    · have hcast : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsub : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by field_simp; ring
      rw [hsub, abs_of_nonneg (by positivity)]
  -- the gap angle between the two loops at the `i`-th parameter
  set B : ℕ → ℝ := fun i => Complex.arg ((e i - x) / (g i - x)) with hBdef
  -- the key per-cell identity
  have key : ∀ i ∈ Finset.range n,
      Complex.arg ((γ (((i : ℝ) + 1) / n) - x) / (γ ((i : ℝ) / n) - x))
        = (B i - B (i + 1))
            + Complex.arg ((δ (((i : ℝ) + 1) / n) - x) / (δ ((i : ℝ) / n) - x)) := by
    intro i hi
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    -- the four-point chain inside the cell
    set a : ℕ → ℂ := fun j => if j = 0 then g i else if j = 1 then e i
      else if j = 2 then e (i + 1) else g (i + 1) with hadef
    have ha0 : a 0 = g i := rfl
    have ha1 : a 1 = e i := rfl
    have ha2 : a 2 = e (i + 1) := rfl
    have ha3 : a 3 = g (i + 1) := rfl
    have hfarA : ∀ j : ℕ, j ≤ 3 → d ≤ ‖a j - x‖ := by
      intro j hj
      interval_cases j
      · rw [ha0]; exact hfarg i (by omega)
      · rw [ha1]; exact hfare i (by omega)
      · rw [ha2]; exact hfare (i + 1) (by omega)
      · rw [ha3]; exact hfarg (i + 1) (by omega)
    have hcloseA : ∀ j : ℕ, j ≤ 3 → ‖a j - a 0‖ < d / 2 := by
      intro j hj
      rw [ha0]
      interval_cases j
      · rw [ha0]; simp; linarith
      · rw [ha1]; have := hgap i (by omega); linarith
      · rw [ha2]
        have h1 := hgap (i + 1) (by omega)
        have h2 := hmesh i hi'
        have h3 : ‖e (i + 1) - g i‖ ≤ ‖e (i + 1) - g (i + 1)‖ + ‖g (i + 1) - g i‖ := by
          simpa using norm_add_le (e (i + 1) - g (i + 1)) (g (i + 1) - g i)
        linarith
      · rw [ha3]; have := hmesh i hi'; linarith
    have htel := arg_chain_telescope x d hd a 3 hfarA hcloseA
    have hsum : ∑ j ∈ Finset.range 3, Complex.arg ((a (j + 1) - x) / (a j - x))
        = Complex.arg ((e i - x) / (g i - x))
          + Complex.arg ((e (i + 1) - x) / (e i - x))
          + Complex.arg ((g (i + 1) - x) / (e (i + 1) - x)) := by
      simp [Finset.sum_range_succ, ha0, ha1, ha2, ha3]
    -- the last leg is minus the gap angle at `i + 1`
    have hlast : Complex.arg ((g (i + 1) - x) / (e (i + 1) - x)) = - B (i + 1) := by
      have h1 : ‖e (i + 1) - g (i + 1)‖ < ‖g (i + 1) - x‖ := by
        have := hgap (i + 1) (by omega)
        have := hfarg (i + 1) (by omega)
        linarith
      have h2 : ‖g (i + 1) - e (i + 1)‖ < ‖e (i + 1) - x‖ := by
        have h3 := hgap (i + 1) (by omega)
        have h4 := hfare (i + 1) (by omega)
        have h5 : ‖g (i + 1) - e (i + 1)‖ = ‖e (i + 1) - g (i + 1)‖ := norm_sub_rev _ _
        linarith
      rw [hBdef]
      exact arg_ratio_symm x (g (i + 1)) (e (i + 1)) h1 h2
    rw [hsum, hlast] at htel
    rw [ha3, ha0] at htel
    rw [← hgsucc, ← hesucc]
    have hgi : γ ((i : ℝ) / n) = g i := rfl
    have hei : δ ((i : ℝ) / n) = e i := rfl
    rw [hgi, hei, hBdef]
    simp only [hBdef] at htel
    linarith [htel]
  -- sum the per-cell identity and telescope
  rw [windSum, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_range_sub' B n]
  have hBn : B n = B 0 := by
    have hg : g n = g 0 := by
      simp only [hgdef]
      rw [div_self hnne]
      simpa using hloopγ
    have he : e n = e 0 := by
      simp only [hedef]
      rw [div_self hnne]
      simpa using hloopδ
    rw [hBdef]
    simp only []
    rw [hg, he]
  rw [hBn]
  simp [windSum]

/-- **Dog-on-a-leash for the winding number.**  Two loops that stay within
`d / 8` of each other, both at distance at least `d` from `x`, have the same
winding number around `x`. -/
theorem loopWind_eq_of_close (x : ℂ) (γ δ : ℝ → ℂ) (d : ℝ) (hd : 0 < d)
    (hγc : ContinuousOn γ (Set.Icc 0 1)) (hδc : ContinuousOn δ (Set.Icc 0 1))
    (hloopγ : γ 1 = γ 0) (hloopδ : δ 1 = δ 0)
    (hfarγ : LoopFar x γ d) (hfarδ : LoopFar x δ d)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖δ t - γ t‖ < d / 8) :
    loopWind x γ = loopWind x δ := by
  obtain ⟨N₁, hN₁, hfine₁⟩ := exists_loopFine γ hγc (d / 2) (by positivity)
  obtain ⟨N₂, hN₂, hfine₂⟩ := exists_loopFine δ hδc d hd
  set n := max N₁ N₂ with hn
  have h1 : LoopFine γ (d / 2) n := hfine₁ n (le_max_left _ _)
  have h2 : LoopFine δ d n := hfine₂ n (le_max_right _ _)
  have h1' : LoopFine γ d n := h1.mono_scale (by linarith)
  rw [loopWind_eq_windSum x γ d hd hfarγ h1', loopWind_eq_windSum x δ d hd hfarδ h2]
  exact windSum_eq_of_close x γ δ d hd hloopγ hloopδ hfarγ hfarδ h1 hclose

end JordanCurve
