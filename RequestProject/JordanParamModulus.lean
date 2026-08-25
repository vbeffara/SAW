/-
# A modulus of injectivity for a Jordan curve

Polygonal approximation of a Jordan curve needs the *converse* of uniform
continuity: two parameters whose values are close in the plane must be close on
the parameter circle.  This is a compactness statement and it is proved here in
two forms.

* `exists_modulus_of_injOn` — the general fact for a continuous injective map on
  a compact metric space: for every `δ > 0` there is `η > 0` such that
  `dist (f s) (f t) < η → dist s t < δ` for `s t` in the compact set.
* `exists_param_modulus` — the version for a closed loop, where the parameter
  distance has to be measured on the circle `ℝ / ℤ`; the circular gap is
  `circGap s t = min |s - t| (1 - |s - t|)`, which vanishes both for `s = t` and
  for `{s,t} = {0,1}`.

The hypothesis of `exists_param_modulus` is packaged as
`circGap_eq_zero_of_eq`: for a loop that is injective on `[0,1)`, equal values
force circular gap zero.

These statements are the quantitative input for choosing an inscribed polygon of
a Jordan curve whose edges cannot meet except in the way forced by the
parametrisation: two chords that intersect have endpoints that are close in the
plane, hence (by `exists_param_modulus`) close on the parameter circle.
-/

import RequestProject.Imports

open Set

noncomputable section

namespace JordanCurve

/-- The distance between two parameters measured on the circle `ℝ / ℤ`,
for parameters taken in `[0,1]`. -/
def circGap (s t : ℝ) : ℝ := min |s - t| (1 - |s - t|)

lemma circGap_comm (s t : ℝ) : circGap s t = circGap t s := by
  unfold circGap
  rw [abs_sub_comm]

lemma circGap_self (s : ℝ) : circGap s s = 0 := by simp [circGap]

lemma circGap_nonneg {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ circGap s t := by
  have h1 : |s - t| ≤ 1 := by
    rw [abs_le]; constructor <;> [linarith [hs.1, ht.2]; linarith [hs.2, ht.1]]
  exact le_min (abs_nonneg _) (by linarith)

lemma circGap_lt_iff {s t δ : ℝ} : circGap s t < δ ↔ |s - t| < δ ∨ 1 - |s - t| < δ :=
  min_lt_iff

lemma continuous_circGap : Continuous fun q : ℝ × ℝ => circGap q.1 q.2 := by
  unfold circGap
  fun_prop

/-- **A continuous injective map on a compact set has a uniformly continuous
inverse**, in `ε`-`δ` form. -/
theorem exists_modulus_of_injOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ K, ∀ t ∈ K, dist (f s) (f t) < η → dist s t < δ := by
  set C : Set (X × X) := (K ×ˢ K) ∩ {q | δ ≤ dist q.1 q.2} with hC
  have hCcompact : IsCompact C := by
    refine IsCompact.of_isClosed_subset (hK.prod hK) ?_ Set.inter_subset_left
    exact (hK.isClosed.prod hK.isClosed).inter (isClosed_le continuous_const continuous_dist)
  have hgcont : ContinuousOn (fun q : X × X => dist (f q.1) (f q.2)) C := by
    have h1 : ContinuousOn (fun q : X × X => f q.1) C :=
      hf.comp continuousOn_fst (fun q hq => hq.1.1)
    have h2 : ContinuousOn (fun q : X × X => f q.2) C :=
      hf.comp continuousOn_snd (fun q hq => hq.1.2)
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨1, one_pos, fun s hs t ht _ => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hmem : (s, t) ∈ C := ⟨⟨hs, ht⟩, hcon⟩
    rw [hCe] at hmem
    exact hmem
  · obtain ⟨q₀, hq₀, hmin⟩ := hCcompact.exists_isMinOn hCne hgcont
    have hpos : 0 < dist (f q₀.1) (f q₀.2) := by
      rw [dist_pos]
      intro hEq
      have heq : q₀.1 = q₀.2 := hinj hq₀.1.1 hq₀.1.2 hEq
      have hd : δ ≤ dist q₀.1 q₀.2 := hq₀.2
      rw [heq, dist_self] at hd
      linarith
    refine ⟨dist (f q₀.1) (f q₀.2), hpos, fun s hs t ht hst => ?_⟩
    by_contra hcon
    push_neg at hcon
    exact absurd hst (not_lt.2 (isMinOn_iff.1 hmin (s, t) ⟨⟨hs, ht⟩, hcon⟩))

/-- For a loop that is injective on `[0,1)`, two parameters with the same value
have circular gap zero. -/
lemma circGap_eq_zero_of_eq {γ : ℝ → ℂ} (hloop : γ 1 = γ 0)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hst : γ s = γ t) :
    circGap s t = 0 := by
  by_cases hs1 : s = 1 <;> by_cases ht1 : t = 1
  · subst hs1; rw [ht1]; simp [circGap]
  · subst hs1
    have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, one_pos⟩
    have h0t : (0 : ℝ) = t := hinj h0 ht' (by rw [← hloop]; exact hst)
    rw [← h0t]; simp [circGap]
  · subst ht1
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, one_pos⟩
    have hs0 : s = 0 := hinj hs' h0 (by rw [hst, hloop])
    rw [hs0]; simp [circGap]
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hst' : s = t := hinj hs' ht' hst
    rw [hst']; simp [circGap]

/-- **Modulus of injectivity of a closed curve.**  If equal values force
circular gap zero (e.g. for a Jordan curve, by `circGap_eq_zero_of_eq`), then
for every `δ > 0` there is `η > 0` such that points of the curve at distance
`< η` come from parameters at circular gap `< δ`. -/
theorem exists_param_modulus {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s = γ t → circGap s t = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) < η → circGap s t < δ := by
  set K : Set ℝ := Set.Icc 0 1
  set C : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {q | δ ≤ circGap q.1 q.2} with hC
  have hCcompact : IsCompact C := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_ Set.inter_subset_left
    exact (isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_le continuous_const continuous_circGap)
  have hgcont : ContinuousOn (fun q : ℝ × ℝ => dist (γ q.1) (γ q.2)) C := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => γ q.1) C :=
      hcont.comp continuousOn_fst (fun q hq => hq.1.1)
    have h2 : ContinuousOn (fun q : ℝ × ℝ => γ q.2) C :=
      hcont.comp continuousOn_snd (fun q hq => hq.1.2)
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨1, one_pos, fun s hs t ht _ => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hmem : (s, t) ∈ C := ⟨⟨hs, ht⟩, hcon⟩
    rw [hCe] at hmem
    exact hmem
  · obtain ⟨q₀, hq₀, hmin⟩ := hCcompact.exists_isMinOn hCne hgcont
    have hpos : 0 < dist (γ q₀.1) (γ q₀.2) := by
      rw [dist_pos]
      intro hEq
      have h0 : circGap q₀.1 q₀.2 = 0 := hsep _ hq₀.1.1 _ hq₀.1.2 hEq
      have hd : δ ≤ circGap q₀.1 q₀.2 := hq₀.2
      rw [h0] at hd
      linarith
    refine ⟨dist (γ q₀.1) (γ q₀.2), hpos, fun s hs t ht hst => ?_⟩
    by_contra hcon
    push_neg at hcon
    exact absurd hst (not_lt.2 (isMinOn_iff.1 hmin (s, t) ⟨⟨hs, ht⟩, hcon⟩))

end JordanCurve
