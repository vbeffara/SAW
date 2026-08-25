/-
# The strip identity and `B_paper ≤ 1`, proved

`SAWStripIdentityCorrect.lean` sits early in the import chain (it only knows
about the definitions of `A_paper`, `B_paper` and the bridge partition), so at
that point the parafermionic argument is not yet available and the bound
`B_paper ≤ 1` was only stated there.  It is proved in
`SAWStripIdentityFromVR.lean` as `B_paper_le_one_from_vr`, from the corrected
finite strip identity `1 = c_α · A_paper + B_paper + Erest` with `Erest ≥ 0`
(`strip_identity_nonneg_rest`, itself a consequence of the vertex relation and
discrete Stokes).

This file collects the statements that used to be left open in
`SAWStripIdentityCorrect.lean` and discharges all of them from
`B_paper_le_one_from_vr`.  Nothing here is used by the main theorem — the
critical path goes directly through `B_paper_le_one_from_vr` — but the names
are kept available and are now `sorry`-free.
-/

import RequestProject.Imports
import RequestProject.SAWStripIdentityFromVR

open Real Complex ComplexConjugate Filter Topology

noncomputable section

/-- **B_paper(T,L,x_c) ≤ 1** — the core bound coming from the parafermionic
    observable (Lemma 2 of Duminil-Copin & Smirnov). -/
lemma B_paper_le_one_strip (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    B_paper T L xc ≤ 1 :=
  B_paper_le_one_from_vr T L hT hL

/-- The strip identity in the shape `∃ A, E ≥ 0, 1 = c_α·A + B_paper + c_ε·E`.
    Here it is obtained from `B_paper ≤ 1` by taking `A = (1-B)/c_α`, `E = 0`;
    the exact version with `A = A_paper` is `finite_strip_identity_rest`. -/
lemma strip_identity_genuine (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    ∃ (A_m E_m : ℝ), 0 ≤ A_m ∧ 0 ≤ E_m ∧
      1 = c_alpha * A_m + B_paper T L xc + c_eps * E_m :=
  ⟨(1 - B_paper T L xc) / c_alpha, 0,
    div_nonneg (sub_nonneg.mpr (B_paper_le_one_strip T L hT hL)) c_alpha_pos.le,
    le_refl _,
    by simp [mul_div_cancel₀ _ (ne_of_gt c_alpha_pos)]⟩

/-- Alias for `strip_identity_genuine`. -/
lemma strip_identity_paper (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    ∃ (A_m E_m : ℝ), 0 ≤ A_m ∧ 0 ≤ E_m ∧
      1 = c_alpha * A_m + B_paper T L xc + c_eps * E_m :=
  strip_identity_genuine T L hT hL

/-- `B_paper(T,L,x_c) ≤ 1`. -/
theorem B_paper_le_one_direct (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    B_paper T L xc ≤ 1 :=
  B_paper_le_one_strip T L hT hL

/-- `B_paper(T,L,x_c) ≤ 1`. -/
theorem B_paper_le_one (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    B_paper T L xc ≤ 1 :=
  B_paper_le_one_strip T L hT hL

end
