/-
# Chain B, unconditionally: `Z(x_c) = ∞`

`RequestProject/SAWRecurrenceProof.lean` derives the quadratic bridge
recurrence, and with it the divergence of the partition function at `x_c`, from
the *infinite strip identity*

  `1 = c_α · A_T + x_c · B_T`.

That identity is not proved there (it is carried as the hypothesis
`StripIdentityHyp`), and, as explained in
`RequestProject/SAWStripEscapeLimit.lean`, it is not what the paper's argument
delivers either: the limit of Lemma 2 gives only

  `1 = c_α · A_T + x_c · B_T + E_T`,  `E_T = stripEscapeInf T ≥ 0`,

and the paper then splits into two cases.  This file carries out that split.

* `Z_xc_diverges_of_identity` — the derivation of `SAWRecurrenceProof.lean` and
  `SAWPaperChain.lean`, with the identity taken as the explicit hypothesis
  `StripIdentityHyp` instead of an assumed lemma.
* `Z_xc_diverges_unconditional` — the case split.  If `stripEscapeInf T > 0` for
  some `T`, `Z_diverges_of_escapeInf_pos` applies; otherwise `stripEscapeInf`
  vanishes identically (it is non-negative by `stripEscapeInf_nonneg`), the
  identity holds, and `Z_xc_diverges_of_identity` applies.
* `connective_constant_eq_unconditional` — the main theorem with the divergence
  half no longer depending on `infinite_strip_identity`.

**Chain B is therefore complete**: no `sorry` is used anywhere in
`Z_xc_diverges_unconditional`.
-/

import RequestProject.Imports
import RequestProject.SAWStripEscapeLimit

open Real Complex Filter Topology

noncomputable section

set_option maxHeartbeats 1600000

/-- `Z(x_c) = ∞`, from the identity.  This is `Z_xc_diverges_corrected`
(`RequestProject/SAWPaperChain.lean`) with the identity supplied as the
hypothesis `StripIdentityHyp` (`RequestProject/SAWRecurrenceProof.lean`). -/
theorem Z_xc_diverges_of_identity (hid : StripIdentityHyp) :
    ¬ Summable (fun n => (saw_count n : ℝ) * xc ^ n) :=
  Z_xc_diverges_corrected hid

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
