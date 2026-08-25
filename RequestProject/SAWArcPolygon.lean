/-
# The arc of a configuration as a planar polygon

This file closes the arc of a configuration into a *simple planar polygon* and
applies the planar Umlaufsatz (`polygon_umlaufsatz_final`) to it.  It is the
route to the last remaining geometric input of the boundary evaluation,
`freshTrail_boundary_winding_bound` (`|γ.winding| ≤ π`).

The arc of a configuration (`FreshTrail.arc`, `RequestProject.SAWBoundaryArc`)
is the vertex list

  `hexOrigin :: γ.walk.support ++ [next]`,

whose turning is `γ.winding`.  Outside the degenerate case `prev = paperStart`
it is a *simple* arc: its vertices are pairwise distinct, its two endpoints
`hexOrigin` and `next` lie outside the strip and all its other vertices lie
inside the strip, hence in the closed half plane `re ≥ 1`
(`strip_embed_re_ge_one`), while `correctHexEmbed hexOrigin = 0`.

**The left-exit case.**  When the configuration leaves the strip through the
*left* boundary — `next` a FALSE vertex on the diagonal `x + y = 0`, i.e. the
`α` family of Duminil-Copin–Smirnov — the exit point also has `re = 0`, so the
straight segment from `correctHexEmbed next` back to `0` runs inside the line
`re = 0` and meets no other edge of the arc.  The embedded arc is therefore
*already* a simple closed polygon, and the Umlaufsatz applies to it directly.
Reading the orientation off at the extreme vertex `0` (`extreme_corner_orient`)
and computing the two closing turns gives the exact value of the winding,

  `freshTrail_left_exit_winding : γ.winding = if 0 < (correctHexEmbed next).im
     then π else -π`,

which is the paper's "the winding of any self-avoiding walk from `a` to the
bottom part of `α` is `-π`, and to the top part is `π`".

The remaining exit families (`β` on the right and the two `ε` families on the
slanted sides) need a closing polyline running around the strip; they are not
treated here.
-/

import RequestProject.Imports
import RequestProject.SAWBoundaryArc
import RequestProject.SAWCornerOrient
import RequestProject.SAWUmlaufSignedArea
import RequestProject.SAWPairLoopOrientation

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## Segments and half planes -/

lemma re_ge_of_mem_segment {a b z : ℂ} {c : ℝ} (ha : c ≤ a.re) (hb : c ≤ b.re)
    (hz : z ∈ segment ℝ a b) : c ≤ z.re := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : u * c ≤ u * a.re := mul_le_mul_of_nonneg_left ha hu
  have h2 : v * c ≤ v * b.re := mul_le_mul_of_nonneg_left hb hv
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

lemma re_le_of_mem_segment {a b z : ℂ} {c : ℝ} (ha : a.re ≤ c) (hb : b.re ≤ c)
    (hz : z ∈ segment ℝ a b) : z.re ≤ c := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : u * a.re ≤ u * c := mul_le_mul_of_nonneg_left ha hu
  have h2 : v * b.re ≤ v * c := mul_le_mul_of_nonneg_left hb hv
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- Two segments separated by the strip `0 < re < 1` are disjoint. -/
lemma disjoint_segments_of_re {a b c d : ℂ} (ha : 1 ≤ a.re) (hb : 1 ≤ b.re)
    (hc : c.re ≤ 0) (hd : d.re ≤ 0) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 : (1:ℝ) ≤ z.re := re_ge_of_mem_segment ha hb hz
  have h2 : z.re ≤ 0 := re_le_of_mem_segment hc hd hz'
  linarith

/-! ## Basic shape of the arc -/

section Arc

variable {T L : ℕ} {prev next : HexVertex}

lemma freshTrail_arc_length (γ : FreshTrail T L prev next) :
    γ.arc.length = γ.walk.support.length + 2 := by
  simp [FreshTrail.arc, FreshTrail.fullSupport]

lemma freshTrail_arc_three_le (γ : FreshTrail T L prev next) : 3 ≤ γ.arc.length := by
  have h : 1 ≤ γ.walk.support.length := by simp
  rw [freshTrail_arc_length]
  omega

lemma freshTrail_arc_getLast (γ : FreshTrail T L prev next) :
    γ.arc.getLast? = some next := by
  simp [FreshTrail.arc, FreshTrail.fullSupport, List.getLast?_cons, List.getLast?_append]

lemma freshTrail_arc_eq_cons (γ : FreshTrail T L prev next) :
    γ.arc = hexOrigin :: paperStart :: (γ.walk.support.tail ++ [next]) := by
  rw [FreshTrail.arc, freshTrail_fullSupport_cons γ]

/-- Every vertex of the arc other than its two endpoints lies in the strip. -/
lemma freshTrail_arc_mem_strip (γ : FreshTrail T L prev next) {v : HexVertex}
    (hv : v ∈ γ.arc) (h1 : v ≠ hexOrigin) (h2 : v ≠ next) : PaperFinStrip T L v := by
  simp only [FreshTrail.arc, FreshTrail.fullSupport, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h
  · exact absurd h h1
  · exact γ.in_strip v h
  · exact absurd h h2

/-- Every vertex of the arc other than its two endpoints embeds into `re ≥ 1`. -/
lemma freshTrail_arc_re_ge_one (γ : FreshTrail T L prev next) {v : HexVertex}
    (hv : v ∈ γ.arc) (h1 : v ≠ hexOrigin) (h2 : v ≠ next) :
    1 ≤ (correctHexEmbed v).re :=
  strip_embed_re_ge_one T L v (freshTrail_arc_mem_strip γ hv h1 h2)

lemma freshTrail_arc_getElem_zero (γ : FreshTrail T L prev next) :
    γ.arc[0]'(by have := freshTrail_arc_three_le γ; omega) = hexOrigin := rfl

lemma freshTrail_arc_getElem_one (γ : FreshTrail T L prev next) :
    γ.arc[1]'(by have := freshTrail_arc_three_le γ; omega) = paperStart := by
  have h3 := freshTrail_arc_three_le γ
  have h : γ.arc[1]? = some paperStart := by rw [freshTrail_arc_eq_cons γ]; rfl
  rw [List.getElem?_eq_getElem (by omega)] at h
  exact Option.some_injective _ h

lemma freshTrail_arc_getElem_last (γ : FreshTrail T L prev next) :
    γ.arc[γ.arc.length - 1]'(by have := freshTrail_arc_three_le γ; omega) = next := by
  have h3 := freshTrail_arc_three_le γ
  have h : γ.arc.getLast? = some next := freshTrail_arc_getLast γ
  rw [List.getLast?_eq_getElem?] at h
  have := List.getElem?_eq_some_iff.mp h
  exact this.2.symm ▸ rfl

end Arc

/-! ## The embedded arc as a closed polygon -/

section ArcPoly

variable {T L : ℕ} {prev next : HexVertex}

/-- The planar polygon of a configuration: its arc, embedded in `ℂ`. -/
def FreshTrail.poly (γ : FreshTrail T L prev next) : List ℂ :=
  γ.arc.map correctHexEmbed

lemma freshTrail_poly_length (γ : FreshTrail T L prev next) :
    γ.poly.length = γ.arc.length := by simp [FreshTrail.poly]

lemma freshTrail_poly_getElem (γ : FreshTrail T L prev next) (k : ℕ)
    (hk : k < γ.poly.length) :
    γ.poly[k] = correctHexEmbed (γ.arc[k]'(by rwa [freshTrail_poly_length] at hk)) := by
  simp [FreshTrail.poly]

/-- Consecutive vertices of the arc are adjacent in the honeycomb. -/
lemma freshTrail_arc_adj (γ : FreshTrail T L prev next) (hnext : next ≠ hexOrigin)
    (k : ℕ) (hk : k + 1 < γ.arc.length) :
    hexGraph.Adj (γ.arc[k]'(by omega)) (γ.arc[k+1]'hk) :=
  hexTrailList_adj_get γ.arc (freshTrail_arc_hexTrailList γ hnext)
    (freshTrail_arc_three_le γ) k hk

lemma freshTrail_poly_nodup (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart) :
    γ.poly.Nodup :=
  (freshTrail_arc_nodup γ hout hprev).map correctHexEmbed_injective

/-- **The embedded arc of a left exit is a simple closed polygon.**  The closing
chord from `correctHexEmbed next` to `0` lies in the line `re = 0`, while every
edge of the arc not incident to one of the two endpoints lies in `re ≥ 1`. -/
lemma freshTrail_poly_polygonSimple (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (hre : (correctHexEmbed next).re ≤ 0) :
    PolygonSimple γ.poly := by
  have hnext : next ≠ hexOrigin := fun h => hprev (freshTrail_prev_eq_paperStart (h ▸ γ))
  have h3 : 3 ≤ γ.arc.length := freshTrail_arc_three_le γ
  have hlen : γ.poly.length = γ.arc.length := freshTrail_poly_length γ
  refine ⟨freshTrail_poly_nodup γ hout hprev, ?_⟩
  intro e₁ he₁ e₂ he₂ h11 h12 h21 h22
  obtain ⟨i, hi, rfl⟩ := (HexArea.mem_closedEdges_iff_getElem γ.poly e₁).mp he₁
  obtain ⟨j, hj, rfl⟩ := (HexArea.mem_closedEdges_iff_getElem γ.poly e₂).mp he₂
  -- the two edges, as pairs of hex vertices
  set n := γ.poly.length with hn
  have hin : i < γ.arc.length := by rwa [hlen] at hi
  have hjn : j < γ.arc.length := by rwa [hlen] at hj
  -- the successor index
  have hsucc : ∀ k : ℕ, k < n → (k + 1) % n < γ.poly.length := fun k hk =>
    Nat.mod_lt _ (by omega)
  -- every closed edge is either a honeycomb edge of the arc or the closing chord
  have key : ∀ k, ∀ hk : k < n,
      (∃ u v : HexVertex, γ.poly[k] = correctHexEmbed u ∧
          γ.poly[(k + 1) % n]'(hsucc k hk) = correctHexEmbed v ∧
          hexGraph.Adj u v ∧ u ∈ γ.arc ∧ v ∈ γ.arc)
      ∨ (γ.poly[k] = correctHexEmbed next ∧
          γ.poly[(k + 1) % n]'(hsucc k hk) = 0) := by
    intro k hk
    by_cases hlast : k = n - 1
    · right
      subst hlast
      have hnn : n - 1 = γ.arc.length - 1 := by omega
      have h1 : γ.poly[n - 1] = correctHexEmbed next := by
        rw [freshTrail_poly_getElem γ _ (by omega)]
        congr 1
        simp only [hnn]
        exact freshTrail_arc_getElem_last γ
      have hmod : (n - 1 + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      refine ⟨h1, ?_⟩
      simp only [hmod]
      rw [freshTrail_poly_getElem γ _ (by omega), freshTrail_arc_getElem_zero γ,
        correctHexEmbed_hexOrigin]
    · left
      have hk1 : k + 1 < γ.arc.length := by omega
      have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨γ.arc[k]'(by omega), γ.arc[k + 1]'hk1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [freshTrail_poly_getElem γ _ (by omega)]
      · simp only [hmod]
        rw [freshTrail_poly_getElem γ _ (by omega)]
      · exact freshTrail_arc_adj γ hnext k hk1
      · exact List.getElem_mem _
      · exact List.getElem_mem _
  simp only
  rcases key i hi with ⟨u₁, v₁, hu₁, hv₁, hadj₁, hum₁, hvm₁⟩ | ⟨hu₁, hv₁⟩ <;>
    rcases key j hj with ⟨u₂, v₂, hu₂, hv₂, hadj₂, hum₂, hvm₂⟩ | ⟨hu₂, hv₂⟩
  · -- both are honeycomb edges
    rw [hu₁, hv₁, hu₂, hv₂]
    rw [hu₁, hv₁, hu₂, hv₂] at h11 h12 h21 h22
    exact hexEdge_segments_disjoint u₁ v₁ u₂ v₂ hadj₁ hadj₂
      (fun h => h11 (by rw [h])) (fun h => h12 (by rw [h]))
      (fun h => h21 (by rw [h])) (fun h => h22 (by rw [h]))
  · -- the second edge is the closing chord
    rw [hu₁, hv₁, hu₂, hv₂]
    rw [hu₁, hv₁, hu₂, hv₂] at h11 h12 h21 h22
    refine disjoint_segments_of_re ?_ ?_ hre (by simp)
    · exact freshTrail_arc_re_ge_one γ hum₁ (fun h => h12 (by rw [h, correctHexEmbed_hexOrigin]))
        (fun h => h11 (by rw [h]))
    · exact freshTrail_arc_re_ge_one γ hvm₁ (fun h => h22 (by rw [h, correctHexEmbed_hexOrigin]))
        (fun h => h21 (by rw [h]))
  · -- the first edge is the closing chord
    rw [hu₁, hv₁, hu₂, hv₂]
    rw [hu₁, hv₁, hu₂, hv₂] at h11 h12 h21 h22
    refine (disjoint_segments_of_re ?_ ?_ hre (by simp)).symm
    · exact freshTrail_arc_re_ge_one γ hum₂ (fun h => h21 (by rw [h, correctHexEmbed_hexOrigin]))
        (fun h => h11 (by rw [h]))
    · exact freshTrail_arc_re_ge_one γ hvm₂ (fun h => h22 (by rw [h, correctHexEmbed_hexOrigin]))
        (fun h => h12 (by rw [h]))
  · -- both are the closing chord: impossible
    exact absurd (hu₁.trans hu₂.symm) h11

end ArcPoly

/-! ## Closing a polygonal chain: turning and non-degeneracy -/

/-- `polyNondeg` in index form: every consecutive triple has nonzero cross. -/
lemma polyNondeg_iff (P : List ℂ) :
    polyNondeg P ↔ ∀ i, ∀ h : i + 2 < P.length,
      HexArea.cross (P[i+1] - P[i]) (P[i+2] - P[i+1]) ≠ 0 := by
  induction P with
  | nil => simp [polyNondeg]
  | cons a P ih =>
    cases P with
    | nil => simp [polyNondeg]
    | cons b P =>
      cases P with
      | nil => simp [polyNondeg]
      | cons c P =>
        rw [polyNondeg_cons_cons_cons, ih]
        constructor
        · rintro ⟨h0, hrest⟩ i hi
          cases i with
          | zero => simpa using h0
          | succ k =>
            have := hrest k (by simp at hi ⊢; omega)
            simpa using this
        · intro h
          refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
          have := h (k+1) (by simp at hk ⊢; omega)
          simpa using this

/-- Non-degeneracy is preserved by appending two points, given the two new
corner conditions. -/
lemma polyNondeg_append_two (P : List ℂ) (a b : ℂ) (h2 : 2 ≤ P.length)
    (hP : polyNondeg P)
    (hc1 : HexArea.cross (P[P.length-1]'(by omega) - P[P.length-2]'(by omega))
        (a - P[P.length-1]'(by omega)) ≠ 0)
    (hc2 : HexArea.cross (a - P[P.length-1]'(by omega)) (b - a) ≠ 0) :
    polyNondeg (P ++ [a, b]) := by
  rw [polyNondeg_iff] at hP ⊢
  intro i hi
  have hilen : i + 2 < P.length + 2 := by simpa using hi
  by_cases hlt : i + 2 < P.length
  · have e0 : (P ++ [a,b])[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
    have e1 : (P ++ [a,b])[i+1]'(by omega) = P[i+1]'(by omega) := List.getElem_append_left (by omega)
    have e2 : (P ++ [a,b])[i+2]'(by omega) = P[i+2]'(by omega) := List.getElem_append_left (by omega)
    rw [e0, e1, e2]
    exact hP i hlt
  · by_cases heq : i + 2 = P.length
    · have e0 : (P ++ [a,b])[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
      have e1 : (P ++ [a,b])[i+1]'(by omega) = P[i+1]'(by omega) := List.getElem_append_left (by omega)
      have e2 : (P ++ [a,b])[i+2]'(by omega) = a := by
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      rw [e0, e1, e2]
      simp only [show i = P.length - 2 by omega,
        show P.length - 2 + 1 = P.length - 1 by omega]
      exact hc1
    · have hi2 : i + 2 = P.length + 1 := by omega
      have e0 : (P ++ [a,b])[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
      have e1 : (P ++ [a,b])[i+1]'(by omega) = a := by
        rw [List.getElem_append_right (by omega)]
        simp [show i + 1 - P.length = 0 by omega]
      have e2 : (P ++ [a,b])[i+2]'(by omega) = b := by
        rw [List.getElem_append_right (by omega)]
        simp [show i + 2 - P.length = 1 by omega]
      rw [e0, e1, e2]
      simp only [show i = P.length - 1 by omega]
      exact hc2

/-- The turning of a chain closed by two extra points: the chain's own turning
plus the two closing turns. -/
lemma polyWind_append_two (P : List ℂ) (h2 : 2 ≤ P.length) (a b : ℂ) :
    polyWind (P ++ [a, b]) = polyWind P
      + Complex.arg ((a - P[P.length-1]'(by omega)) /
          (P[P.length-1]'(by omega) - P[P.length-2]'(by omega)))
      + Complex.arg ((b - a) / (a - P[P.length-1]'(by omega))) := by
  have happ : P ++ [a, b] = (P ++ [a]) ++ [b] := by simp
  have hlen : (P ++ [a]).length = P.length + 1 := by simp
  have hidx1 : (P ++ [a]).length - 1 = P.length := by omega
  have hidx2 : (P ++ [a]).length - 2 = P.length - 1 := by omega
  have hW1 : (P ++ [a])[(P ++ [a]).length - 1]'(by omega) = a := by
    simp only [hidx1]
    rw [List.getElem_append_right (by omega)]
    simp
  have hW2 : (P ++ [a])[(P ++ [a]).length - 2]'(by omega) = P[P.length - 1]'(by omega) := by
    simp only [hidx2]
    rw [List.getElem_append_left (by omega)]
  rw [happ, polyWind_append_singleton (P ++ [a]) (by omega) b, hW1, hW2,
    polyWind_append_singleton P (by omega) a]

/-! ## The last two vertices of the arc -/

section ArcTail

variable {T L : ℕ} {prev next : HexVertex}

lemma freshTrail_arc_getElem_penult (γ : FreshTrail T L prev next) :
    γ.arc[γ.arc.length - 2]'(by have := freshTrail_arc_three_le γ; omega) = prev := by
  have hlen : γ.arc.length = γ.walk.support.length + 2 := freshTrail_arc_length γ
  have hs : 1 ≤ γ.walk.support.length := by simp
  have hlast : γ.walk.support[γ.walk.support.length - 1]? = some prev := by
    rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast (by simp)]
    exact congrArg some (SimpleGraph.Walk.getLast_support γ.walk)
  have h : γ.arc[γ.arc.length - 2]? = some prev := by
    have hidx : γ.arc.length - 2 = (γ.walk.support.length - 1) + 1 := by omega
    rw [hidx, FreshTrail.arc, FreshTrail.fullSupport, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega)]
    exact hlast
  rw [List.getElem?_eq_getElem (by omega)] at h
  exact Option.some_injective _ h

/-- At a left exit the last vertex of the walk is forced: it is the TRUE vertex
with the same coordinates as the exit point. -/
lemma freshTrail_prev_of_left_exit (γ : FreshTrail T L prev next)
    (hnf : next.2.2 = false) (hs : next.1 + next.2.1 = 0) :
    prev = (next.1, next.2.1, true) := by
  have hadj := γ.adj
  have hin := γ.in_strip prev γ.walk.end_mem_support
  obtain ⟨px, py, pb⟩ := prev
  obtain ⟨x, y, b⟩ := next
  simp only at hnf hs
  subst hnf
  obtain ⟨hinf, -⟩ := hin
  simp [hexGraph] at hadj
  obtain ⟨hb, h⟩ := hadj
  subst hb
  simp only [PaperInfStrip, if_true] at hinf
  simp only [Prod.mk.injEq, and_true]
  omega

end ArcTail

/-! ## Embedding facts at a left exit -/

lemma correctHexEmbed_re_left (v : HexVertex) (hf : v.2.2 = false) (hs : v.1 + v.2.1 = 0) :
    (correctHexEmbed v).re = 0 := by
  obtain ⟨x, y, b⟩ := v
  simp only at hf hs
  subst hf
  simp only [correctHexEmbed]
  have : ((x : ℝ) + y) = 0 := by exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) hs
  simp [this]

lemma correctHexEmbed_true_of_false (v : HexVertex) (hf : v.2.2 = false) :
    correctHexEmbed ((v.1, v.2.1, true) : HexVertex) = 1 + correctHexEmbed v := by
  obtain ⟨x, y, b⟩ := v
  simp only at hf
  subst hf
  simp [correctHexEmbed, Complex.ext_iff]
  ring

lemma correctHexEmbed_im_ne_zero_left (v : HexVertex) (hf : v.2.2 = false)
    (hs : v.1 + v.2.1 = 0) (hne : v ≠ hexOrigin) : (correctHexEmbed v).im ≠ 0 := by
  obtain ⟨x, y, b⟩ := v
  simp only at hf hs
  subst hf
  have hx : ¬ (x = 0 ∧ y = 0) := by
    intro h; exact hne (by simp [hexOrigin, h.1, h.2])
  have hxy : x ≠ y := by omega
  have hxne : (x : ℝ) - y ≠ 0 := by
    intro hc
    apply hxy
    have : (x : ℝ) = y := by linarith
    exact_mod_cast this
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  show ((x : ℝ) - y) * Real.sqrt 3 / 2 ≠ 0
  intro hc
  rcases mul_eq_zero.mp (by linarith : ((x : ℝ) - y) * Real.sqrt 3 = 0) with h | h
  · exact hxne h
  · linarith

/-! ## The winding at a left exit -/

section LeftExit

variable {T L : ℕ} {prev next : HexVertex}

/-- **The winding of a configuration leaving the strip on the left is `±π`.**
This is the paper's "the winding of any self-avoiding walk from `a` to the
bottom part of `α` is `-π`, while the winding to the top part is `π`". -/
theorem freshTrail_left_exit_winding (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (hnf : next.2.2 = false) (hs : next.1 + next.2.1 = 0) :
    γ.winding = if 0 < (correctHexEmbed next).im then Real.pi else -Real.pi := by
  classical
  set q : ℂ := correctHexEmbed next with hqdef
  set hh : ℝ := q.im with hhdef
  have hnexthex : next ≠ hexOrigin := fun h => hprev (freshTrail_prev_eq_paperStart (h ▸ γ))
  have hqre : q.re = 0 := correctHexEmbed_re_left next hnf hs
  have hqim : hh ≠ 0 := correctHexEmbed_im_ne_zero_left next hnf hs hnexthex
  have hprevemb : correctHexEmbed prev = 1 + q := by
    rw [freshTrail_prev_of_left_exit γ hnf hs]
    exact correctHexEmbed_true_of_false next hnf
  have h3 : 3 ≤ γ.arc.length := freshTrail_arc_three_le γ
  have hplen : γ.poly.length = γ.arc.length := freshTrail_poly_length γ
  have h3' : 3 ≤ γ.poly.length := by omega
  -- the four relevant vertices of the polygon
  have hV0 : γ.poly[0]'(by omega) = 0 := by
    rw [freshTrail_poly_getElem γ 0 (by omega), freshTrail_arc_getElem_zero γ,
      correctHexEmbed_hexOrigin]
  have hV1 : γ.poly[1]'(by omega) = 1 := by
    rw [freshTrail_poly_getElem γ 1 (by omega), freshTrail_arc_getElem_one γ,
      correctHexEmbed_paperStart]
  have hVn1 : γ.poly[γ.poly.length - 1]'(by omega) = q := by
    rw [freshTrail_poly_getElem γ _ (by omega)]
    congr 1
    simp only [show γ.poly.length - 1 = γ.arc.length - 1 by omega]
    exact freshTrail_arc_getElem_last γ
  have hVn2 : γ.poly[γ.poly.length - 2]'(by omega) = 1 + q := by
    rw [freshTrail_poly_getElem γ _ (by omega)]
    rw [show γ.arc[γ.poly.length - 2]'(by omega) = prev from by
      simp only [show γ.poly.length - 2 = γ.arc.length - 2 by omega]
      exact freshTrail_arc_getElem_penult γ]
    exact hprevemb
  -- the polygon is simple and non-degenerate
  have hsimple : PolygonSimple γ.poly :=
    freshTrail_poly_polygonSimple γ hout hprev (by rw [hqre])
  have hnondeg : polyNondeg γ.poly :=
    hexTrailList_map_emb_polyNondeg γ.arc (freshTrail_arc_hexTrailList γ hnexthex)
  have hcross1 : HexArea.cross (γ.poly[γ.poly.length-1]'(by omega)
      - γ.poly[γ.poly.length-2]'(by omega))
      (γ.poly[0]'(by omega) - γ.poly[γ.poly.length-1]'(by omega)) ≠ 0 := by
    rw [hV0, hVn1, hVn2]
    have : HexArea.cross (q - (1 + q)) (0 - q) = hh := by
      simp [HexArea.cross, hqre, hhdef]
    rw [this]
    exact hqim
  have hcross2 : HexArea.cross (γ.poly[0]'(by omega) - γ.poly[γ.poly.length-1]'(by omega))
      (γ.poly[1]'(by omega) - γ.poly[0]'(by omega)) ≠ 0 := by
    rw [hV0, hV1, hVn1]
    have : HexArea.cross (0 - q) (1 - 0) = hh := by
      simp [HexArea.cross, hqre, hhdef]
    rw [this]
    exact hqim
  have hnondeg2 : polyNondeg (γ.poly ++ [γ.poly[0]'(by omega), γ.poly[1]'(by omega)]) :=
    polyNondeg_append_two γ.poly _ _ (by omega) hnondeg hcross1 hcross2
  -- the Umlaufsatz
  have hum := polygon_umlaufsatz_final γ.poly h3' hsimple hnondeg2
  have hsplit := polyWind_append_two γ.poly (by omega) (γ.poly[0]'(by omega))
    (γ.poly[1]'(by omega))
  have hpolyV : polyWind γ.poly = γ.winding := by
    rw [FreshTrail.poly, ← hexWalkWinding_eq_polyWind, FreshTrail.winding_eq_arc]
  -- the two closing turns
  have hterm1 : Complex.arg ((γ.poly[0]'(by omega) - γ.poly[γ.poly.length-1]'(by omega)) /
      (γ.poly[γ.poly.length-1]'(by omega) - γ.poly[γ.poly.length-2]'(by omega))) =
      if 0 < hh then Real.pi / 2 else -(Real.pi / 2) := by
    rw [hV0, hVn1, hVn2]
    have hden : q - (1 + q) = -1 := by ring
    rw [hden]
    have : (0 - q) / (-1 : ℂ) = q := by ring
    rw [this]
    by_cases hpos : 0 < hh
    · rw [if_pos hpos]
      exact Complex.arg_eq_pi_div_two_iff.2 ⟨hqre, hpos⟩
    · rw [if_neg hpos]
      exact Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hqre, lt_of_le_of_ne (not_lt.1 hpos) hqim⟩
  have hterm2 : Complex.arg ((γ.poly[1]'(by omega) - γ.poly[0]'(by omega)) /
      (γ.poly[0]'(by omega) - γ.poly[γ.poly.length-1]'(by omega))) =
      if 0 < hh then Real.pi / 2 else -(Real.pi / 2) := by
    rw [hV0, hV1, hVn1]
    have hz : ((1 : ℂ) - 0) / (0 - q) = ((1 : ℂ)) / (-q) := by ring_nf
    have hqne : q ≠ 0 := by
      intro h
      exact hqim (by rw [hhdef, h]; simp)
    have hre2 : (((1 : ℂ) - 0) / (0 - q)).re = 0 := by
      rw [hz]
      simp [hqre]
    have him2 : (((1 : ℂ) - 0) / (0 - q)).im = hh / Complex.normSq q := by
      rw [hz]
      simp [hhdef]
      ring
    have hnsq : 0 < Complex.normSq q := Complex.normSq_pos.2 hqne
    by_cases hpos : 0 < hh
    · rw [if_pos hpos]
      exact Complex.arg_eq_pi_div_two_iff.2 ⟨hre2, by rw [him2]; positivity⟩
    · rw [if_neg hpos]
      have hneg : hh < 0 := lt_of_le_of_ne (not_lt.1 hpos) hqim
      refine Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hre2, ?_⟩
      rw [him2]
      exact div_neg_of_neg_of_pos hneg hnsq
  -- the orientation, read off at the extreme vertex `0`
  have horient : (0 < HexArea.shoelace2 γ.poly) ↔ 0 < hh := by
    classical
    set rest : List ℂ := (γ.walk.support.tail ++ [next]).map correctHexEmbed with hrestdef
    have hcons : γ.poly = 0 :: 1 :: rest := by
      rw [FreshTrail.poly, freshTrail_arc_eq_cons γ, hrestdef]
      simp [correctHexEmbed_hexOrigin, correctHexEmbed_paperStart]
    set sgn : ℝ := if 0 < hh then 1 else -1 with hsgndef
    set K : ℝ := 1 + (γ.poly.map (fun y => |y.im|)).sum with hKdef
    have hnn : ∀ x ∈ γ.poly.map (fun y : ℂ => |y.im|), (0:ℝ) ≤ x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact abs_nonneg _
    have hsumnn : 0 ≤ (γ.poly.map (fun y : ℂ => |y.im|)).sum := List.sum_nonneg hnn
    have hK1 : 1 ≤ K := by rw [hKdef]; linarith
    set d : ℂ := ⟨K, sgn⟩ with hddef
    have hcdot : ∀ w : ℂ, HexArea.cdot d w = w.re * K + w.im * sgn := by
      intro w
      simp [HexArea.cdot, Complex.mul_re, hddef]
    have hsgnabs : ∀ t : ℝ, -|t| ≤ t * sgn := by
      intro t
      rw [hsgndef]
      by_cases h : 0 < hh
      · simp only [if_pos h, mul_one]
        exact neg_abs_le t
      · simp only [if_neg h]
        have := le_abs_self t
        linarith
    have hposd : ∀ y ∈ γ.poly, y ≠ 0 → 0 < HexArea.cdot d (y - 0) := by
      intro y hy hy0
      have hyim : |y.im| ≤ K - 1 := by
        have hmem : |y.im| ∈ γ.poly.map (fun y : ℂ => |y.im|) := List.mem_map_of_mem hy
        have := List.single_le_sum hnn _ hmem
        rw [hKdef]; linarith
      simp only [sub_zero, hcdot]
      obtain ⟨v, hv, hveq⟩ : ∃ v, v ∈ γ.arc ∧ correctHexEmbed v = y := by
        simpa [FreshTrail.poly, List.mem_map] using hy
      subst hveq
      by_cases hvn : v = next
      · subst hvn
        have hre0 : (correctHexEmbed v).re = 0 := hqre
        have hhv : (correctHexEmbed v).im = hh := hhdef.symm
        rw [hre0, hhv, zero_mul, zero_add, hsgndef]
        rcases lt_or_gt_of_ne hqim with hneg | hpos
        · simp only [if_neg (not_lt.2 hneg.le)]
          linarith
        · simp only [if_pos hpos]
          linarith
      · have hv0 : v ≠ hexOrigin := by
          intro h
          apply hy0
          rw [h, correctHexEmbed_hexOrigin]
        have hre1 : 1 ≤ (correctHexEmbed v).re := freshTrail_arc_re_ge_one γ hv hv0 hvn
        have h1 : K ≤ (correctHexEmbed v).re * K := by nlinarith
        have h2 : -(K - 1) ≤ (correctHexEmbed v).im * sgn :=
          le_trans (by linarith [hyim]) (hsgnabs (correctHexEmbed v).im)
        linarith
    have hlast : γ.poly.getLast? = some q := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hVn1]
    have hX : HexArea.cross (q - 0) ((1:ℂ) - 0) ≠ 0 := by
      have : HexArea.cross (q - 0) ((1:ℂ) - 0) = -hh := by
        simp [HexArea.cross, hqre, hhdef]
      rw [this]
      simpa using hqim
    have hmain := HexArea.extreme_corner_orient_final 0 1 q d rest
      (by rw [← hcons]; omega) (by rw [← hcons]; exact hsimple)
      (by rw [← hcons]; exact hlast) (by rw [← hcons]; exact hposd) hX
    rw [← hcons] at hmain
    rw [hmain]
    have hc : HexArea.cross ((0:ℂ) - q) ((1:ℂ) - 0) = hh := by
      simp [HexArea.cross, hqre, hhdef]
    rw [hc]
  -- assemble
  rw [hterm1, hterm2, hpolyV] at hsplit
  rw [hsplit] at hum
  by_cases hpos : 0 < hh
  · rw [if_pos hpos] at hum
    rw [if_pos (horient.2 hpos)] at hum
    have : γ.winding = Real.pi := by linarith
    rw [this, if_pos hpos]
  · rw [if_neg hpos] at hum
    rw [if_neg (fun hc => hpos (horient.1 hc))] at hum
    have : γ.winding = -Real.pi := by linarith
    rw [this, if_neg hpos]

end LeftExit
