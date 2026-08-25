/-
# Two embedded honeycomb edges meet only at a shared vertex

The corner-orientation criterion `HexArea.corner_orient_of_third_edge`
(`RequestProject.SAWCornerOrient`) needs to move the base point of the winding
number along the *third* honeycomb edge at a corner.  The transport lemma
`HexArea.ptWind_eq_of_segment_avoids` then asks that the travelled segment
avoids every closed edge of the polygon, and that is exactly the statement that
two distinct embedded lattice edges are disjoint unless they share an endpoint.

The proof is metric and uses only two facts about the embedding:

* two distinct lattice vertices are at distance at least `1`
  (`hex_embed_dist_ge_one`), and
* an edge has length exactly `1` (`hex_edge_norm_one'`).

If `x` lies on both `[A,B]` and `[C,D]` then
`‖A-C‖ + ‖A-D‖ + ‖B-C‖ + ‖B-D‖ ≤ 2(‖x-A‖+‖x-B‖+‖x-C‖+‖x-D‖) = 4`, while each of
the four terms is at least `1`; so all the triangle inequalities are tight and
`x` lies on `[A,C]` and on `[A,D]`, forcing `C = D`.
-/

import RequestProject.Imports
import RequestProject.SAWCornerOrient

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-- A point of a segment splits its length. -/
lemma norm_add_norm_of_mem_segment {a b x : ℂ} (h : x ∈ segment ℝ a b) :
    ‖x - a‖ + ‖x - b‖ = ‖a - b‖ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  have h1 : s • a + t • b - a = t • (b - a) := by
    rw [show s = 1 - t by linarith]; module
  have h2 : s • a + t • b - b = s • (a - b) := by
    rw [show t = 1 - s by linarith]; module
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hs, abs_of_nonneg ht, show ‖b - a‖ = ‖a - b‖ from norm_sub_rev _ _]
  linear_combination ‖a - b‖ * hst

/-- Tight triangle inequality forces the middle point onto the segment. -/
lemma mem_segment_of_norm_add {a c x : ℂ} (h : ‖x - a‖ + ‖x - c‖ = ‖a - c‖) :
    x ∈ segment ℝ a c := by
  have hd : dist a x + dist x c = dist a c := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev a x]
    linarith [h]
  exact ((dist_add_dist_eq_iff (a := a) (b := x) (c := c)).mp hd).mem_segment

/-- **Two embedded honeycomb edges with no common endpoint are disjoint.** -/
lemma hex_edges_disjoint (a b c d : HexVertex)
    (hab : hexGraph.Adj a b) (hcd : hexGraph.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∀ x : ℂ, x ∈ segment ℝ (correctHexEmbed a) (correctHexEmbed b) →
      x ∉ segment ℝ (correctHexEmbed c) (correctHexEmbed d) := by
  intro x hx1 hx2
  set A := correctHexEmbed a
  set B := correctHexEmbed b
  set C := correctHexEmbed c
  set D := correctHexEmbed d
  have hAB : ‖A - B‖ = 1 := by
    rw [show A - B = -(B - A) by ring, norm_neg]
    exact hex_edge_norm_one' a b hab
  have hCD : ‖C - D‖ = 1 := by
    rw [show C - D = -(D - C) by ring, norm_neg]
    exact hex_edge_norm_one' c d hcd
  have h1 : ‖x - A‖ + ‖x - B‖ = 1 := by rw [norm_add_norm_of_mem_segment hx1, hAB]
  have h2 : ‖x - C‖ + ‖x - D‖ = 1 := by rw [norm_add_norm_of_mem_segment hx2, hCD]
  have tAC : ‖A - C‖ ≤ ‖x - A‖ + ‖x - C‖ := by
    calc ‖A - C‖ = ‖(A - x) + (x - C)‖ := by ring_nf
      _ ≤ ‖A - x‖ + ‖x - C‖ := norm_add_le _ _
      _ = ‖x - A‖ + ‖x - C‖ := by rw [norm_sub_rev A x]
  have tAD : ‖A - D‖ ≤ ‖x - A‖ + ‖x - D‖ := by
    calc ‖A - D‖ = ‖(A - x) + (x - D)‖ := by ring_nf
      _ ≤ ‖A - x‖ + ‖x - D‖ := norm_add_le _ _
      _ = ‖x - A‖ + ‖x - D‖ := by rw [norm_sub_rev A x]
  have tBC : ‖B - C‖ ≤ ‖x - B‖ + ‖x - C‖ := by
    calc ‖B - C‖ = ‖(B - x) + (x - C)‖ := by ring_nf
      _ ≤ ‖B - x‖ + ‖x - C‖ := norm_add_le _ _
      _ = ‖x - B‖ + ‖x - C‖ := by rw [norm_sub_rev B x]
  have tBD : ‖B - D‖ ≤ ‖x - B‖ + ‖x - D‖ := by
    calc ‖B - D‖ = ‖(B - x) + (x - D)‖ := by ring_nf
      _ ≤ ‖B - x‖ + ‖x - D‖ := norm_add_le _ _
      _ = ‖x - B‖ + ‖x - D‖ := by rw [norm_sub_rev B x]
  have gAC : 1 ≤ ‖A - C‖ := hex_embed_dist_ge_one a c hac
  have gAD : 1 ≤ ‖A - D‖ := hex_embed_dist_ge_one a d had
  have gBC : 1 ≤ ‖B - C‖ := hex_embed_dist_ge_one b c hbc
  have gBD : 1 ≤ ‖B - D‖ := hex_embed_dist_ge_one b d hbd
  -- all four triangle inequalities are tight
  have eAC : ‖A - C‖ = ‖x - A‖ + ‖x - C‖ := by linarith
  have eAD : ‖A - D‖ = ‖x - A‖ + ‖x - D‖ := by linarith
  have hAC1 : ‖A - C‖ = 1 := by linarith
  have hAD1 : ‖A - D‖ = 1 := by linarith
  have hxAC : x ∈ segment ℝ A C := mem_segment_of_norm_add (by linarith)
  have hxAD : x ∈ segment ℝ A D := mem_segment_of_norm_add (by linarith)
  -- read off `x` from the two representations
  obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, hx₁⟩ := hxAC
  obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, hx₂⟩ := hxAD
  have hxa1 : x - A = t₁ • (C - A) := by
    rw [← hx₁, show s₁ = 1 - t₁ by linarith]; module
  have hxa2 : x - A = t₂ • (D - A) := by
    rw [← hx₂, show s₂ = 1 - t₂ by linarith]; module
  have hn1 : ‖x - A‖ = t₁ := by
    rw [hxa1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁,
      show ‖C - A‖ = ‖A - C‖ from norm_sub_rev _ _, hAC1, mul_one]
  have hn2 : ‖x - A‖ = t₂ := by
    rw [hxa2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂,
      show ‖D - A‖ = ‖A - D‖ from norm_sub_rev _ _, hAD1, mul_one]
  rcases eq_or_lt_of_le (norm_nonneg (x - A)) with h0 | h0
  · -- `x = A`, so `A` lies on the edge `[C,D]`
    have hxA : x = A := by
      have : ‖x - A‖ = 0 := h0.symm
      have := norm_eq_zero.mp this
      linarith [sub_eq_zero.mp this]
    rw [hxA] at hx2
    exact hex_vertex_not_mem_edge a c d hcd hac had hx2
  · have ht1pos : 0 < t₁ := by rw [← hn1]; exact h0
    have ht12 : t₁ = t₂ := by rw [← hn1, ← hn2]
    have hEq : t₁ • (C - A) = t₁ • (D - A) := by
      rw [← hxa1, hxa2, ht12]
    have hCA : C - A = D - A := smul_right_injective ℂ (ne_of_gt ht1pos) hEq
    exact hcd.ne (correctHexEmbed_injective (sub_left_inj.mp hCA))

/-- **Two embedded honeycomb edges sharing the vertex `v` meet only at `v`.** -/
lemma hex_edges_share_vertex (v b c : HexVertex)
    (hvb : hexGraph.Adj v b) (hvc : hexGraph.Adj v c) (hbc : b ≠ c)
    (x : ℂ) (hx1 : x ∈ segment ℝ (correctHexEmbed v) (correctHexEmbed b))
    (hx2 : x ∈ segment ℝ (correctHexEmbed v) (correctHexEmbed c)) :
    x = correctHexEmbed v := by
  set V := correctHexEmbed v
  set B := correctHexEmbed b
  set C := correctHexEmbed c
  have hVB : ‖B - V‖ = 1 := hex_edge_norm_one' v b hvb
  have hVC : ‖C - V‖ = 1 := hex_edge_norm_one' v c hvc
  obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, hx₁⟩ := hx1
  obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, hx₂⟩ := hx2
  have hxa1 : x - V = t₁ • (B - V) := by
    rw [← hx₁, show s₁ = 1 - t₁ by linarith]; module
  have hxa2 : x - V = t₂ • (C - V) := by
    rw [← hx₂, show s₂ = 1 - t₂ by linarith]; module
  have hn1 : ‖x - V‖ = t₁ := by
    rw [hxa1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁, hVB, mul_one]
  have hn2 : ‖x - V‖ = t₂ := by
    rw [hxa2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂, hVC, mul_one]
  rcases eq_or_lt_of_le ht₁ with h0 | h0
  · have : x - V = 0 := by rw [hxa1, ← h0]; simp
    exact sub_eq_zero.mp this
  · exfalso
    have ht12 : t₁ = t₂ := by rw [← hn1, ← hn2]
    have hEq : t₁ • (B - V) = t₁ • (C - V) := by rw [← hxa1, hxa2, ht12]
    have hBC : B - V = C - V := smul_right_injective ℂ (ne_of_gt h0) hEq
    exact hbc (correctHexEmbed_injective (sub_left_inj.mp hBC))

/-- **The third edge at a corner meets the rest of the lattice only at the
corner.**  A point of the closed edge `v–w` other than `v` lies on no lattice
edge that does not have `w` as an endpoint. -/
lemma hex_third_edge_avoids (v w a b : HexVertex)
    (hvw : hexGraph.Adj v w) (hab : hexGraph.Adj a b)
    (hwa : w ≠ a) (hwb : w ≠ b)
    (x : ℂ) (hx : x ∈ segment ℝ (correctHexEmbed v) (correctHexEmbed w))
    (hxv : x ≠ correctHexEmbed v) :
    x ∉ segment ℝ (correctHexEmbed a) (correctHexEmbed b) := by
  intro hx2
  by_cases hva : v = a
  · subst hva
    exact hxv (hex_edges_share_vertex v w b hvw hab hwb x hx hx2)
  · by_cases hvb : v = b
    · subst hvb
      have hx2' : x ∈ segment ℝ (correctHexEmbed v) (correctHexEmbed a) := by
        rwa [segment_symm]
      exact hxv (hex_edges_share_vertex v w a hvw hab.symm hwa x hx hx2')
    · exact hex_edges_disjoint v w a b hvw hab hva hvb hwa hwb x hx hx2

end
