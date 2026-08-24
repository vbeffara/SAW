/-
# Chain B, unconditionally: `Z(x_c) = ∞`

`RequestProject/SAWRecurrenceProof.lean` derives the quadratic bridge
recurrence, and with it the divergence of the partition function at `x_c`, from
the *infinite strip identity*

  `1 = c_α · A_T + x_c · B_T`.

That identity is not proved there (it carries a `sorry`), and, as explained in
`RequestProject/SAWStripEscapeLimit.lean`, it is not what the paper's argument
delivers either: the limit of Lemma 2 gives only

  `1 = c_α · A_T + x_c · B_T + E_T`,  `E_T = stripEscapeInf T ≥ 0`,

and the paper then splits into two cases.  This file carries out that split.

* `bridge_diff_eq_of`, `bridge_recurrence_of`, `paper_bridge_recurrence_of`,
  `paper_bridge_lower_bound_of`, `Z_xc_diverges_of_identity` — the derivation of
  `SAWRecurrenceProof.lean` and `SAWPaperChain.lean`, with the identity taken as
  an explicit hypothesis instead of the sorried lemma.
* `Z_xc_diverges_unconditional` — the case split.  If `stripEscapeInf T > 0` for
  some `T`, `Z_diverges_of_escapeInf_pos` applies; otherwise `stripEscapeInf`
  vanishes identically (it is non-negative by `stripEscapeInf_nonneg`), the
  identity holds, and `Z_xc_diverges_of_identity` applies.
* `connective_constant_eq_unconditional` — the main theorem with the divergence
  half no longer depending on `infinite_strip_identity`.

**Chain B is therefore complete**: no `sorry` is used anywhere in
`Z_xc_diverges_unconditional`.
-/

import Mathlib
import RequestProject.SAWStripEscapeLimit

open Real Complex Filter Topology

noncomputable section

set_option maxHeartbeats 1600000

/-- The infinite-strip identity of the paper, as an explicit hypothesis. -/
def StripIdentityHyp : Prop :=
  ∀ T : ℕ, 1 ≤ T → 1 = c_alpha * A_inf T xc + xc * paper_bridge_partition T xc

/-- `B(T) - B(T+1) = c_α/x_c · (A(T+1) - A(T))`, from the identity. -/
lemma bridge_diff_eq_of (hid : StripIdentityHyp) (T : ℕ) (hT : 1 ≤ T) :
    paper_bridge_partition T xc - paper_bridge_partition (T + 1) xc =
      c_alpha / xc * (A_inf (T + 1) xc - A_inf T xc) := by
  have h1 := hid T hT
  have h2 := hid (T + 1) (by omega)
  have hxc : xc ≠ 0 := ne_of_gt xc_pos
  field_simp
  linarith

/-- The quadratic bridge recurrence, from the identity and the cutting
argument. -/
theorem bridge_recurrence_of (hid : StripIdentityHyp) (T : ℕ) (hT : 1 ≤ T) :
    paper_bridge_partition T xc ≤
      c_alpha * paper_bridge_partition (T + 1) xc ^ 2 +
        paper_bridge_partition (T + 1) xc := by
  have hdiff := bridge_diff_eq_of hid T hT
  have hcut := cutting_argument_proved T hT
  have hxc_pos := xc_pos
  have hca_pos := c_alpha_pos
  have h_diff_le : paper_bridge_partition T xc - paper_bridge_partition (T + 1) xc ≤
      c_alpha * paper_bridge_partition (T + 1) xc ^ 2 := by
    rw [hdiff]
    have h1 : c_alpha / xc * (A_inf (T + 1) xc - A_inf T xc) ≤
        c_alpha / xc * (xc * paper_bridge_partition (T + 1) xc ^ 2) :=
      mul_le_mul_of_nonneg_left hcut (div_nonneg hca_pos.le hxc_pos.le)
    calc c_alpha / xc * (A_inf (T + 1) xc - A_inf T xc)
        ≤ c_alpha / xc * (xc * paper_bridge_partition (T + 1) xc ^ 2) := h1
      _ = c_alpha * paper_bridge_partition (T + 1) xc ^ 2 := by field_simp
  linarith

/-- The recurrence in the existential form consumed by the lower bound. -/
theorem paper_bridge_recurrence_of (hid : StripIdentityHyp) :
    ∃ α > 0, ∀ T : ℕ,
      paper_bridge_partition T xc ≤ α * paper_bridge_partition (T + 1) xc ^ 2 +
        paper_bridge_partition (T + 1) xc := by
  refine ⟨c_alpha, c_alpha_pos, fun T => ?_⟩
  by_cases hT : 1 ≤ T
  · exact bridge_recurrence_of hid T hT
  · push_neg at hT
    interval_cases T
    rw [paper_bridge_partition_zero]
    exact add_nonneg (mul_nonneg c_alpha_pos.le (sq_nonneg _))
      (tsum_nonneg fun _ => pow_nonneg xc_pos.le _)

/-- The `c/T` lower bound for the bridge partition function. -/
theorem paper_bridge_lower_bound_of (hid : StripIdentityHyp) :
    ∃ c > 0, ∀ T : ℕ, 1 ≤ T → c / T ≤ paper_bridge_partition T xc := by
  obtain ⟨α, hα_pos, hrecur⟩ := paper_bridge_recurrence_of hid
  have hB_nn : ∀ T, 0 ≤ paper_bridge_partition T xc :=
    fun T => tsum_nonneg fun _ => pow_nonneg xc_pos.le _
  have hB1 := paper_bridge_partition_one_pos
  exact ⟨min (paper_bridge_partition 1 xc) (1 / α),
    lt_min hB1 (div_pos one_pos hα_pos),
    quadratic_recurrence_lower_bound hα_pos hB_nn hrecur hB1⟩

/-- `Z(x_c) = ∞`, from the identity. -/
theorem Z_xc_diverges_of_identity (hid : StripIdentityHyp) :
    ¬ Summable (fun n => (saw_count n : ℝ) * xc ^ n) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := paper_bridge_lower_bound_of hid
  intro h_summable
  have h_bridge_summable : Summable (fun T : ℕ => paper_bridge_partition (T + 1) xc) :=
    summable_of_sum_range_le
      (fun T => tsum_nonneg fun _ => pow_nonneg xc_pos.le _)
      (fun N => paper_bridge_sum_le_Z N xc_pos h_summable)
  have h_lower : ∀ T : ℕ, c / ((T : ℝ) + 1) ≤ paper_bridge_partition (T + 1) xc := by
    intro T; have := hc_bound (T + 1) (by omega); push_cast at this ⊢; linarith
  exact absurd
    (Summable.of_nonneg_of_le (fun T => by positivity) h_lower h_bridge_summable)
    (not_summable_of_lower_bound hc_pos (fun n => le_refl _))

/-- **Chain B, unconditionally.**  The partition function diverges at `x_c`.

Either the escape defect of some infinite strip is positive — then the escape
contributions alone already diverge — or it vanishes for every width, and then
the infinite-strip identity holds and the bridge recurrence argument applies. -/
theorem Z_xc_diverges_unconditional :
    ¬ Summable (fun n => (saw_count n : ℝ) * xc ^ n) := by
  by_cases hpos : ∃ T : ℕ, 1 ≤ T ∧ 0 < stripEscapeInf T
  · obtain ⟨T, hT, h⟩ := hpos
    exact Z_diverges_of_escapeInf_pos T hT h
  · push_neg at hpos
    refine Z_xc_diverges_of_identity (fun T hT => ?_)
    exact infinite_strip_identity_of_escapeInf_zero T
      (le_antisymm (hpos T hT) (stripEscapeInf_nonneg T hT))

/-- **Main Theorem**, with the divergence half proved unconditionally. -/
theorem connective_constant_eq_unconditional :
    connective_constant = Real.sqrt (2 + Real.sqrt 2) :=
  connective_constant_eq_from_bounds
    Z_xc_diverges_unconditional
    (fun _ hx hxc => hw_summable_corrected hx hxc)

end
