/-
# The escape term of the infinite strip, and the case split of the paper

`RequestProject/SAWRecurrenceProof.lean` states

  `infinite_strip_identity : 1 = c_alpha * A_inf T xc + xc * paper_bridge_partition T xc`

as an unconditional lemma (with a `sorry`).  **That is not what the paper
proves.**  In Duminil-Copin–Smirnov the corresponding identity (their
`(infinite strip)`) is derived only *after* a case split: the limit identity
that the argument really delivers is

  `1 = c_α · A_T + B_T + c_ε · E_T`,  with `E_T = lim_{L→∞} E_{T,L} ≥ 0`,

and the proof then splits:

* if `E_T > 0` for some `T`, then, since `E_{T,L}` decreases in `L`,
  `Z(x_c) ≥ ∑_{L>0} E_{T,L} = +∞` and the divergence half of the theorem is
  finished immediately;
* if `E_T = 0` for all `T`, the identity simplifies to
  `1 = c_α · A_T + B_T`, which is `infinite_strip_identity`, and the bridge
  recurrence argument applies.

Nothing in the paper (or anywhere else) shows `E_T = 0`, so
`infinite_strip_identity` is *not known to be true as stated*; only the
disjunction is.  This file sets up the corrected route.

## Contents

* `stripEscapeFin T L` — the escape defect `1 - c_α A_{T,L} - B_{T,L}` of the
  finite strip.  It is `≥ 0`: this is exactly Lemma 2 in the form proved in
  `RequestProject/SAWStartVertex.lean` (`strip_identity_nonneg_rest`).
* `stripEscapeInf T` — the escape defect `1 - c_α A_T - x_c B_T` of the
  infinite strip.  Proved here: `stripEscapeInf T ≤ stripEscapeFin T L` for
  every `L` (the finite partition functions are dominated by the infinite ones)
  and hence `0 ≤ stripEscapeInf T`.
* `infinite_strip_identity_of_escapeInf_zero` — the second branch: if the
  infinite-strip escape defect vanishes, the identity of
  `SAWRecurrenceProof.lean` holds.  (Immediate from the definition; the content
  of that branch is entirely in its hypothesis.)
* `Z_diverges_of_escapeInf_pos` — the first branch: if the escape defect is
  positive for one `T`, then `Z(x_c) = ∞`.  It rests on
  `escapeFin_partial_sums_bounded`, the statement that the finite escape
  defects have bounded partial sums when `Z(x_c) < ∞` (each configuration
  leaving the strip through the top or bottom does so for exactly one width
  `L`, so `∑_L E_{T,L}` is dominated by a constant times `Z`).

## What is left open here

Four statements, all of them sums-of-nonnegatives bookkeeping rather than
geometry: `A_inf_summable_xc`, `A_paper_le_A_inf`, `B_paper_le_bridge_xc` and
`escapeFin_partial_sums_bounded`.

Once they are closed, the divergence half of the main theorem no longer needs
`infinite_strip_identity`: it splits on `stripEscapeInf T = 0`.  Carrying that
through requires threading the identity as a *hypothesis* through
`bridge_diff_eq`, `bridge_recurrence_proved`, `paper_bridge_recurrence_derived`
and `Z_xc_diverges_corrected`; the hypothesis-parameterised form of the
recurrence step already exists as `bridge_recurrence_from_cutting`
(`RequestProject/SAWCutting.lean`).
-/

import Mathlib
import RequestProject.SAWRecurrenceProof
import RequestProject.SAWStripIdentityFromVR
import RequestProject.SAWPaperChain
import RequestProject.SAWEscapeCount

open Real Complex Filter Topology

noncomputable section

set_option maxHeartbeats 1600000

/-! ## The escape defects -/

/-- The escape defect of the finite strip `S_{T,L}`: what Lemma 2 leaves over
after the two boundary families `α` and `β` have been accounted for. -/
def stripEscapeFin (T L : ℕ) : ℝ := 1 - c_alpha * A_paper T L xc - B_paper T L xc

/-- The escape defect of the infinite strip `S_T`. -/
def stripEscapeInf (T : ℕ) : ℝ := 1 - c_alpha * A_inf T xc - xc * paper_bridge_partition T xc

/-- **Lemma 2, restated.**  The finite escape defect is non-negative. -/
lemma stripEscapeFin_nonneg (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    0 ≤ stripEscapeFin T L := by
  obtain ⟨Erest, hE, hid⟩ := strip_identity_nonneg_rest T L hT hL
  have : stripEscapeFin T L = Erest := by
    unfold stripEscapeFin; linarith
  rw [this]; exact hE

/-! ## Fitting infinite-strip objects into finite strips -/

/-- A walk of the infinite strip whose length is smaller than `L` stays inside
the finite strip `S_{T,L}`. -/
lemma paperSAW_A_inf_fits (T L : ℕ) (s : PaperSAW_A_inf T)
    (hL : s.walk.1.length + 1 ≤ L) :
    ∀ v ∈ s.walk.1.support, PaperFinStrip T L v := by
  intro v hv
  refine ⟨s.in_strip v hv, ?_⟩
  obtain ⟨hb1, hb2, _, _⟩ := hexGraph_walk_bound (s.walk.1.takeUntil v hv)
  have hlen := s.walk.1.length_takeUntil_le hv
  simp [paperStart] at hb1 hb2
  cases v.2.2 <;> simp <;> omega

/-- The same statement for paper bridges. -/
lemma paperBridge_fits (T L : ℕ) (b : PaperBridge T)
    (hL : b.walk.1.length + 1 ≤ L) :
    ∀ v ∈ b.walk.1.support, PaperFinStrip T L v := by
  intro v hv
  refine ⟨b.in_strip v hv, ?_⟩
  obtain ⟨hb1, hb2, _, _⟩ := hexGraph_walk_bound (b.walk.1.takeUntil v hv)
  have hlen := b.walk.1.length_takeUntil_le hv
  simp [paperStart] at hb1 hb2
  cases v.2.2 <;> simp <;> omega

/-- An infinite-strip `A`-walk that fits in `S_{T,L}` *is* a finite-strip
`A`-walk. -/
def paperSAW_A_inf_toFin (T L : ℕ) (s : PaperSAW_A_inf T)
    (hfit : ∀ v ∈ s.walk.1.support, PaperFinStrip T L v) : PaperSAW_A T L :=
  ⟨s.walk.1.length, ⟨s.end_v, s.walk, rfl⟩, s.end_left, hfit⟩

lemma paperSAW_A_inf_toFin_len (T L : ℕ) (s : PaperSAW_A_inf T)
    (hfit : ∀ v ∈ s.walk.1.support, PaperFinStrip T L v) :
    (paperSAW_A_inf_toFin T L s hfit).len = s.walk.1.length := rfl

/-- Conversely, every finite-strip `A`-walk is an infinite-strip one. -/
def paperSAW_A_toInf (T L : ℕ) (s : PaperSAW_A T L) : PaperSAW_A_inf T where
  end_v := s.saw.w
  walk := s.saw.p
  end_left := s.end_left
  in_strip := fun v hv => (s.in_strip v hv).1

lemma paperSAW_A_toInf_len (T L : ℕ) (s : PaperSAW_A T L) :
    (paperSAW_A_toInf T L s).walk.1.length = s.len := s.saw.l

/-- `paperSAW_A_toInf` is a left inverse of `paperSAW_A_inf_toFin`. -/
lemma paperSAW_A_toInf_toFin (T L : ℕ) (s : PaperSAW_A_inf T)
    (hfit : ∀ v ∈ s.walk.1.support, PaperFinStrip T L v) :
    paperSAW_A_toInf T L (paperSAW_A_inf_toFin T L s hfit) = s := rfl

lemma paperSAW_A_inf_toFin_injective (T L : ℕ) {s₁ s₂ : PaperSAW_A_inf T}
    (h₁ : ∀ v ∈ s₁.walk.1.support, PaperFinStrip T L v)
    (h₂ : ∀ v ∈ s₂.walk.1.support, PaperFinStrip T L v)
    (h : paperSAW_A_inf_toFin T L s₁ h₁ = paperSAW_A_inf_toFin T L s₂ h₂) :
    s₁ = s₂ := by
  have := congrArg (paperSAW_A_toInf T L) h
  rwa [paperSAW_A_toInf_toFin, paperSAW_A_toInf_toFin] at this

lemma paperSAW_A_toInf_injective (T L : ℕ) :
    Function.Injective (paperSAW_A_toInf T L) := by
  rintro ⟨l₁, ⟨w₁, p₁, hp₁⟩, e₁, i₁⟩ ⟨l₂, ⟨w₂, p₂, hp₂⟩, e₂, i₂⟩ h
  simp only [paperSAW_A_toInf, PaperSAW_A_inf.mk.injEq] at h
  obtain ⟨hw, hp⟩ := h
  subst hw
  obtain rfl : p₁ = p₂ := eq_of_heq hp
  subst hp₁; subst hp₂; rfl

/-- Every finite-strip `B`-walk is a bridge of the infinite strip. -/
def paperSAW_B_toBridge (T L : ℕ) (s : PaperSAW_B T L) : PaperBridge T where
  end_v := s.saw.w
  walk := s.saw.p
  end_right := s.end_right
  in_strip := fun v hv => (s.in_strip v hv).1

lemma paperSAW_B_toBridge_len (T L : ℕ) (s : PaperSAW_B T L) :
    (paperSAW_B_toBridge T L s).walk.1.length = s.len := s.saw.l

lemma paperSAW_B_toBridge_injective (T L : ℕ) :
    Function.Injective (paperSAW_B_toBridge T L) := by
  rintro ⟨l₁, ⟨w₁, p₁, hp₁⟩, e₁, i₁⟩ ⟨l₂, ⟨w₂, p₂, hp₂⟩, e₂, i₂⟩ h
  simp only [paperSAW_B_toBridge, PaperBridge.mk.injEq] at h
  obtain ⟨hw, hp⟩ := h
  subst hw
  obtain rfl : p₁ = p₂ := eq_of_heq hp
  subst hp₁; subst hp₂; rfl

/-! ## The finite partition functions are dominated by the infinite ones -/

/-- **Lemma 2 gives a uniform bound on `A_paper`.** -/
lemma c_alpha_A_paper_le_one (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    c_alpha * A_paper T L xc ≤ 1 := by
  have h := stripEscapeFin_nonneg T L hT hL
  have hB := B_paper_nonneg T L xc xc_pos.le
  unfold stripEscapeFin at h
  linarith

/-- A finite family of infinite-strip `A`-walks that fits in `S_{T,L}` has
weight at most `A_paper T L xc`. -/
lemma A_inf_finset_sum_le_A_paper (T L : ℕ) (F : Finset (PaperSAW_A_inf T))
    (hfit : ∀ s ∈ F, ∀ v ∈ s.walk.1.support, PaperFinStrip T L v) :
    ∑ s ∈ F, xc ^ (s.walk.1.length + 1) ≤ A_paper T L xc := by
  classical
  haveI : Fintype (PaperSAW_A T L) := Fintype.ofFinite _
  have h_sum : ∑ s ∈ F, xc ^ (s.walk.1.length + 1) =
      ∑ t ∈ F.attach.image (fun s => paperSAW_A_inf_toFin T L s.1 (hfit s.1 s.2)),
        xc ^ (t.len + 1) := by
    rw [Finset.sum_image]
    · conv_lhs => rw [← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun s _ => by simp [paperSAW_A_inf_toFin]
    · intro a _ b _ hab
      exact Subtype.ext
        (paperSAW_A_inf_toFin_injective T L (hfit a.1 a.2) (hfit b.1 b.2) hab)
  rw [h_sum]
  have hle : ∑ t ∈ F.attach.image (fun s => paperSAW_A_inf_toFin T L s.1 (hfit s.1 s.2)),
      xc ^ (t.len + 1) ≤ ∑ t : PaperSAW_A T L, xc ^ (t.len + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun t _ => Finset.mem_univ t)
      (fun t _ _ => pow_nonneg xc_pos.le _)
  have hA : ∑ t : PaperSAW_A T L, xc ^ (t.len + 1) = A_paper T L xc := by
    unfold A_paper; exact (tsum_fintype _).symm
  linarith [hle, hA.le, hA.ge]

/-- The same for bridges: a finite family of bridges fitting in `S_{T,L}` has
weight at most `B_paper T L xc`. -/
lemma bridge_finset_sum_le_B_paper (T L : ℕ) (F : Finset (PaperBridge T))
    (hfit : ∀ b ∈ F, ∀ v ∈ b.walk.1.support, PaperFinStrip T L v) :
    ∑ b ∈ F, xc ^ (b.walk.1.length + 1) ≤ B_paper T L xc := by
  classical
  haveI : Fintype (PaperSAW_B T L) := Fintype.ofFinite _
  have h_sum : ∑ b ∈ F, xc ^ (b.walk.1.length + 1) =
      ∑ t ∈ F.attach.image (fun b => paperBridgeToSAWB T L b.1 (hfit b.1 b.2)),
        xc ^ (t.len + 1) := by
    rw [Finset.sum_image]
    · conv_lhs => rw [← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun b _ => by simp [paperBridgeToSAWB]
    · intro a _ b _ hab
      exact Subtype.ext
        (paperBridgeToSAWB_injective T L (hfit a.1 a.2) (hfit b.1 b.2) hab)
  rw [h_sum]
  have hle : ∑ t ∈ F.attach.image (fun b => paperBridgeToSAWB T L b.1 (hfit b.1 b.2)),
      xc ^ (t.len + 1) ≤ ∑ t : PaperSAW_B T L, xc ^ (t.len + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun t _ => Finset.mem_univ t)
      (fun t _ _ => pow_nonneg xc_pos.le _)
  have hB : ∑ t : PaperSAW_B T L, xc ^ (t.len + 1) = B_paper T L xc := by
    unfold B_paper; exact (tsum_fintype _).symm
  linarith [hle, hB.le, hB.ge]

/-- Any finite family of infinite-strip `A`-walks has weight at most `1 / c_α`:
it fits into one finite strip, where Lemma 2 applies. -/
lemma A_inf_partial_sum_le (T : ℕ) (hT : 1 ≤ T) (F : Finset (PaperSAW_A_inf T)) :
    ∑ s ∈ F, xc ^ (s.walk.1.length + 1) ≤ 1 / c_alpha := by
  classical
  set L : ℕ := F.sup (fun s => s.walk.1.length) + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have hfit : ∀ s ∈ F, ∀ v ∈ s.walk.1.support, PaperFinStrip T L v := by
    intro s hs
    refine paperSAW_A_inf_fits T L s ?_
    have h2 := Finset.le_sup (f := fun s : PaperSAW_A_inf T => s.walk.1.length) hs
    simp only at h2
    omega
  have hle := A_inf_finset_sum_le_A_paper T L F hfit
  have hbound := c_alpha_A_paper_le_one T L hT hL1
  have hca : 0 < c_alpha := c_alpha_pos
  rw [le_div_iff₀ hca]
  nlinarith [hle, hbound]

/-- The family defining `A_inf T xc` is summable: its partial sums are bounded,
because any finite set of walks in the infinite strip already fits in some
finite strip `S_{T,L}`, where Lemma 2 bounds them. -/
lemma A_inf_summable_xc (T : ℕ) (hT : 1 ≤ T) :
    Summable (fun s : PaperSAW_A_inf T => xc ^ (s.walk.1.length + 1)) :=
  summable_of_sum_le (fun _ => pow_nonneg xc_pos.le _) (A_inf_partial_sum_le T hT)

/-- The bridge family with the vertex-weight convention is summable. -/
lemma paper_bridge_summable_shifted (T : ℕ) (hT : 1 ≤ T) :
    Summable (fun b : PaperBridge T => xc ^ (b.walk.1.length + 1)) := by
  have h := (paper_bridge_summable T hT).mul_left xc
  refine h.congr fun b => ?_
  rw [pow_succ]; ring

/-- `xc · B_T` is the bridge partition function in the vertex convention. -/
lemma xc_bridge_partition_eq (T : ℕ) :
    xc * paper_bridge_partition T xc
      = ∑' b : PaperBridge T, xc ^ (b.walk.1.length + 1) := by
  unfold paper_bridge_partition
  rw [← tsum_mul_left]
  exact tsum_congr fun b => by rw [pow_succ]; ring

/-- Every walk counted by `A_paper T L` is counted by `A_inf T`, with the same
weight. -/
lemma A_paper_le_A_inf (T L : ℕ) (hT : 1 ≤ T) : A_paper T L xc ≤ A_inf T xc := by
  classical
  haveI : Fintype (PaperSAW_A T L) := Fintype.ofFinite _
  refine Summable.tsum_le_tsum_of_inj (paperSAW_A_toInf T L) (paperSAW_A_toInf_injective T L)
    (fun s _ => pow_nonneg xc_pos.le _) (fun s => ?_)
    (Summable.of_finite) (A_inf_summable_xc T hT)
  rw [paperSAW_A_toInf_len]

/-- Every walk counted by `B_paper T L` is a bridge of the infinite strip, with
the same weight (`B_paper` uses the vertex convention `x^{ℓ+1}`, the bridge
partition function the edge convention `x^ℓ`). -/
lemma B_paper_le_bridge_xc (T L : ℕ) (hT : 1 ≤ T) :
    B_paper T L xc ≤ xc * paper_bridge_partition T xc := by
  classical
  haveI : Fintype (PaperSAW_B T L) := Fintype.ofFinite _
  rw [xc_bridge_partition_eq]
  refine Summable.tsum_le_tsum_of_inj (paperSAW_B_toBridge T L) (paperSAW_B_toBridge_injective T L)
    (fun b _ => pow_nonneg xc_pos.le _) (fun s => ?_)
    (Summable.of_finite) (paper_bridge_summable_shifted T hT)
  rw [paperSAW_B_toBridge_len]

/-- The infinite escape defect is a lower bound for every finite one. -/
lemma stripEscapeInf_le_stripEscapeFin (T L : ℕ) (hT : 1 ≤ T) :
    stripEscapeInf T ≤ stripEscapeFin T L := by
  have hA := A_paper_le_A_inf T L hT
  have hB := B_paper_le_bridge_xc T L hT
  have hca : 0 < c_alpha := c_alpha_pos
  unfold stripEscapeInf stripEscapeFin
  nlinarith

/-- **The finite strips exhaust the infinite one.**  Every walk of the infinite
strip lies in `S_{T,L}` for `L` large, so the finite partition functions
approximate the infinite ones from below. -/
lemma exists_finite_strip_approx (T : ℕ) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ A_inf T xc ≤ A_paper T L xc + ε ∧
      xc * paper_bridge_partition T xc ≤ B_paper T L xc + ε := by
  classical
  have hAhas : HasSum (fun s : PaperSAW_A_inf T => xc ^ (s.walk.1.length + 1))
      (A_inf T xc) := (A_inf_summable_xc T hT).hasSum
  have hBhas : HasSum (fun b : PaperBridge T => xc ^ (b.walk.1.length + 1))
      (xc * paper_bridge_partition T xc) := by
    rw [xc_bridge_partition_eq]; exact (paper_bridge_summable_shifted T hT).hasSum
  obtain ⟨FA, hFA⟩ := Filter.eventually_atTop.mp
    (hAhas (Ioi_mem_nhds (show A_inf T xc - ε < A_inf T xc by linarith)))
  obtain ⟨FB, hFB⟩ := Filter.eventually_atTop.mp
    (hBhas (Ioi_mem_nhds
      (show xc * paper_bridge_partition T xc - ε < xc * paper_bridge_partition T xc by
        linarith)))
  set L : ℕ := max (FA.sup fun s => s.walk.1.length) (FB.sup fun b => b.walk.1.length) + 1
    with hLdef
  refine ⟨L, by omega, ?_, ?_⟩
  · have hfit : ∀ s ∈ FA, ∀ v ∈ s.walk.1.support, PaperFinStrip T L v := by
      intro s hs
      refine paperSAW_A_inf_fits T L s ?_
      have h2 := Finset.le_sup (f := fun s : PaperSAW_A_inf T => s.walk.1.length) hs
      simp only at h2
      have := le_max_left (FA.sup fun s : PaperSAW_A_inf T => s.walk.1.length)
        (FB.sup fun b : PaperBridge T => b.walk.1.length)
      omega
    have h1 := hFA FA le_rfl
    simp only [Set.mem_Ioi] at h1
    have h2 := A_inf_finset_sum_le_A_paper T L FA hfit
    linarith
  · have hfit : ∀ b ∈ FB, ∀ v ∈ b.walk.1.support, PaperFinStrip T L v := by
      intro b hb
      refine paperBridge_fits T L b ?_
      have h2 := Finset.le_sup (f := fun b : PaperBridge T => b.walk.1.length) hb
      simp only at h2
      have := le_max_right (FA.sup fun s : PaperSAW_A_inf T => s.walk.1.length)
        (FB.sup fun b : PaperBridge T => b.walk.1.length)
      omega
    have h1 := hFB FB le_rfl
    simp only [Set.mem_Ioi] at h1
    have h2 := bridge_finset_sum_le_B_paper T L FB hfit
    linarith

/-- The infinite escape defect is non-negative: it is the limit of the
non-negative finite ones. -/
lemma stripEscapeInf_nonneg (T : ℕ) (hT : 1 ≤ T) : 0 ≤ stripEscapeInf T := by
  by_contra hneg
  push_neg at hneg
  have hca : 0 < c_alpha := c_alpha_pos
  have hden : (0 : ℝ) < 2 * (c_alpha + 1) := by linarith
  set S : ℝ := stripEscapeInf T with hS
  set t : ℝ := -S / (2 * (c_alpha + 1)) with ht
  have hε : 0 < t := div_pos (by linarith) hden
  obtain ⟨L, hL, hA, hB⟩ := exists_finite_strip_approx T hT hε
  have hfin := stripEscapeFin_nonneg T L hT hL
  unfold stripEscapeFin at hfin
  have hSdef : S = 1 - c_alpha * A_inf T xc - xc * paper_bridge_partition T xc := by
    rw [hS, stripEscapeInf]
  have hmul : 2 * (c_alpha + 1) * t = -S := by
    rw [ht]; field_simp
  have h1 : c_alpha * A_inf T xc ≤ c_alpha * (A_paper T L xc + t) :=
    mul_le_mul_of_nonneg_left hA hca.le
  nlinarith [h1, hB, hfin, hmul, hSdef]

/-! ## The two branches -/

/-- **Second branch.**  If the escape defect of the infinite strip vanishes, the
identity assumed in `RequestProject/SAWRecurrenceProof.lean` holds. -/
lemma infinite_strip_identity_of_escapeInf_zero (T : ℕ) (h : stripEscapeInf T = 0) :
    1 = c_alpha * A_inf T xc + xc * paper_bridge_partition T xc := by
  unfold stripEscapeInf at h; linarith

/-- The escape defect of the finite strip *is* the real part of the sum of the
boundary terms over the escape mid-edges.  (This is the identity behind
`strip_identity_nonneg_rest`, with the escape term named.) -/
lemma stripEscapeFin_eq_escape_term (T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    stripEscapeFin T L
      = (∑ p ∈ (bdryPairs T L).filter (IsEPair T), bdryTerm T L p).re := by
  have h := congrArg Complex.re (bdry_split T L)
  rw [stripSum_eq_bdrySum T L hT hL] at h
  simp only [Complex.add_re] at h
  rw [bdry_start_eval T L hT hL, bdry_A_eval T L, bdry_B_eval T L] at h
  simp only [Complex.ofReal_re] at h
  unfold stripEscapeFin
  linarith

/-- **The divergence input for the first branch.**  If the partition function at
`x_c` converges, the escape defects of the finite strips have bounded partial
sums.  Reason: a configuration contributing to `E_{T,L}` leaves `S_{T,L}`
through its top or bottom side, so the largest `|x|`-coordinate along it is
exactly `L`; hence it contributes to exactly one width, and the sum over `L` is
dominated by a constant times `∑ₙ cₙ x_cⁿ` (`escape_partial_sum_le`). -/
lemma escapeFin_partial_sums_bounded (T : ℕ) (hT : 1 ≤ T)
    (hZ : Summable (fun n => (saw_count n : ℝ) * xc ^ n)) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ L ∈ Finset.range N, stripEscapeFin T (L + 1) ≤ C := by
  refine ⟨2 * xc * ∑' n, (saw_count n : ℝ) * xc ^ n, fun N => ?_⟩
  have hrw : ∑ L ∈ Finset.range N, stripEscapeFin T (L + 1)
      = ∑ L ∈ Finset.range N,
          (∑ p ∈ (bdryPairs T (L + 1)).filter (IsEPair T), bdryTerm T (L + 1) p).re :=
    Finset.sum_congr rfl fun L _ =>
      stripEscapeFin_eq_escape_term T (L + 1) hT (by omega)
  rw [hrw]
  exact escape_partial_sum_le T N hZ

/-- **First branch.**  If the escape defect of the infinite strip is positive
for some width, the partition function diverges at `x_c` — which is the half of
the main theorem that `infinite_strip_identity` is used for. -/
theorem Z_diverges_of_escapeInf_pos (T : ℕ) (hT : 1 ≤ T) (hpos : 0 < stripEscapeInf T) :
    ¬ Summable (fun n => (saw_count n : ℝ) * xc ^ n) := by
  intro hZ
  obtain ⟨C, hC⟩ := escapeFin_partial_sums_bounded T hT hZ
  -- every partial sum is at least `N * stripEscapeInf T`
  have hlow : ∀ N : ℕ, (N : ℝ) * stripEscapeInf T
      ≤ ∑ L ∈ Finset.range N, stripEscapeFin T (L + 1) := by
    intro N
    calc (N : ℝ) * stripEscapeInf T
        = ∑ _L ∈ Finset.range N, stripEscapeInf T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ L ∈ Finset.range N, stripEscapeFin T (L + 1) :=
          Finset.sum_le_sum fun L _ => stripEscapeInf_le_stripEscapeFin T (L + 1) hT
  obtain ⟨N, hN⟩ := exists_nat_gt (C / stripEscapeInf T)
  have h1 : (N : ℝ) * stripEscapeInf T ≤ C := le_trans (hlow N) (hC N)
  rw [div_lt_iff₀ hpos] at hN
  linarith

end
