/-
# The winding at the three remaining exit families

`RequestProject.SAWArcClosure` closes a simple arc running from `0` (via `1`)
to an exit point `q` by the polyline `q → A → B → 0` and computes the turning
of the arc exactly,

  `polyWind V = ±π/2 - arg (i·s / (q - pen))`.

This file feeds the embedded arc of a configuration
(`RequestProject.SAWArcPolygon`) into that machinery, for the three exit
families that the direct chord of `SAWArcPolygon` cannot handle:

* `β`  — `next` a TRUE vertex with `x + y = -T` (right boundary);
* `ε₁` — `next` a TRUE vertex with `x = -L` (lower slanted side);
* `ε₂` — `next` a FALSE vertex with `x = L` (upper slanted side).

The separating functionals are
`re` (plus a small multiple of `im`) for `β`, and `±(im - re/√3)` — constant on
the slanted sides of the strip — for `ε₁`, `ε₂`.
-/

import RequestProject.Imports
import RequestProject.SAWArcClosure

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

namespace ExitWinding

variable {T L : ℕ} {prev next : HexVertex}

/-! ## The arc of a configuration is a simple arc -/

/-- Distinct non-adjacent edges of the embedded arc are disjoint segments. -/
lemma freshTrail_poly_edges_disjoint (γ : FreshTrail T L prev next)
    (hnext : next ≠ hexOrigin) (i j : ℕ)
    (hi : i + 1 < γ.poly.length) (hj : j + 1 < γ.poly.length)
    (h11 : γ.poly[i]'(by omega) ≠ γ.poly[j]'(by omega))
    (h12 : γ.poly[i]'(by omega) ≠ γ.poly[j+1])
    (h21 : γ.poly[i+1] ≠ γ.poly[j]'(by omega))
    (h22 : γ.poly[i+1] ≠ γ.poly[j+1]) :
    Disjoint (segment ℝ (γ.poly[i]'(by omega)) (γ.poly[i+1]))
      (segment ℝ (γ.poly[j]'(by omega)) (γ.poly[j+1])) := by
  have hlen : γ.poly.length = γ.arc.length := freshTrail_poly_length γ
  have hi' : i + 1 < γ.arc.length := by omega
  have hj' : j + 1 < γ.arc.length := by omega
  have e1 : γ.poly[i]'(by omega) = correctHexEmbed (γ.arc[i]'(by omega)) :=
    freshTrail_poly_getElem γ i (by omega)
  have e2 : γ.poly[i+1] = correctHexEmbed (γ.arc[i+1]'hi') :=
    freshTrail_poly_getElem γ (i+1) (by omega)
  have e3 : γ.poly[j]'(by omega) = correctHexEmbed (γ.arc[j]'(by omega)) :=
    freshTrail_poly_getElem γ j (by omega)
  have e4 : γ.poly[j+1] = correctHexEmbed (γ.arc[j+1]'hj') :=
    freshTrail_poly_getElem γ (j+1) (by omega)
  rw [e1, e2, e3, e4]
  simp only [e1, e2, e3, e4] at h11 h12 h21 h22
  exact hexEdge_segments_disjoint _ _ _ _
    (freshTrail_arc_adj γ hnext i hi') (freshTrail_arc_adj γ hnext j hj')
    (fun hc => h11 (by rw [hc])) (fun hc => h12 (by rw [hc]))
    (fun hc => h21 (by rw [hc])) (fun hc => h22 (by rw [hc]))

/-! ## The escape height -/

/-- A height strictly above (in modulus) every vertex of the embedded arc. -/
def escBound (γ : FreshTrail T L prev next) : ℝ :=
  1 + (γ.poly.map (fun y => |y.im|)).sum

lemma escBound_ge_one (γ : FreshTrail T L prev next) : 1 ≤ escBound γ := by
  have hnn : ∀ x ∈ γ.poly.map (fun y : ℂ => |y.im|), (0:ℝ) ≤ x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact abs_nonneg _
  have := List.sum_nonneg hnn
  rw [escBound]
  linarith

lemma escBound_lt (γ : FreshTrail T L prev next) {y : ℂ} (hy : y ∈ γ.poly) :
    |y.im| < escBound γ := by
  have hnn : ∀ x ∈ γ.poly.map (fun y : ℂ => |y.im|), (0:ℝ) ≤ x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨z, _, rfl⟩ := hx
    exact abs_nonneg _
  have hmem : |y.im| ∈ γ.poly.map (fun y : ℂ => |y.im|) := List.mem_map_of_mem hy
  have := List.single_le_sum hnn _ hmem
  rw [escBound]
  linarith

/-! ## The bridge to the abstract closure -/

/-- **Every configuration whose exit point admits a separating functional
satisfies the hypotheses of the abstract closure.** -/
theorem freshTrail_closureHyp (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (c d : ℝ) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (hesc : 0 < sg * d)
    (hqre : 1 ≤ (correctHexEmbed next).re)
    (hsep : ∀ v ∈ γ.arc, v ≠ next →
      c * (correctHexEmbed v).re + d * (correctHexEmbed v).im
        < c * (correctHexEmbed next).re + d * (correctHexEmbed next).im) :
    ArcClosure.ClosureHyp γ.poly (correctHexEmbed next) (correctHexEmbed prev)
      c d (sg * escBound γ) := by
  have hnext : next ≠ hexOrigin := fun hc => hprev (freshTrail_prev_eq_paperStart (hc ▸ γ))
  have h3 : 3 ≤ γ.arc.length := freshTrail_arc_three_le γ
  have hlen : γ.poly.length = γ.arc.length := freshTrail_poly_length γ
  have hM1 : 1 ≤ escBound γ := escBound_ge_one γ
  have habs : |sg * escBound γ| = escBound γ := by
    rcases hsg with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
  refine
    { three := by omega
      nodup := freshTrail_poly_nodup γ hout hprev
      head := ?_
      second := ?_
      last := ?_
      penult := ?_
      re_ge := ?_
      im_lt := ?_
      arc_disj := ?_
      nondeg := hexTrailList_map_emb_polyNondeg γ.arc (freshTrail_arc_hexTrailList γ hnext)
      esc := by
        have : 0 < sg * d * escBound γ := mul_pos hesc (by linarith)
        calc (0:ℝ) < sg * d * escBound γ := this
          _ = sg * escBound γ * d := by ring
      sep := ?_ }
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [freshTrail_poly_getElem γ 0 (by omega), freshTrail_arc_getElem_zero γ,
      correctHexEmbed_hexOrigin]
  · rw [List.getElem?_eq_getElem (by omega)]
    rw [freshTrail_poly_getElem γ 1 (by omega), freshTrail_arc_getElem_one γ,
      correctHexEmbed_paperStart]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [freshTrail_poly_getElem γ _ (by omega)]
    congr 2
    simp only [show γ.poly.length - 1 = γ.arc.length - 1 by omega]
    exact freshTrail_arc_getElem_last γ
  · rw [List.getElem?_eq_getElem (by omega)]
    rw [freshTrail_poly_getElem γ _ (by omega)]
    congr 2
    simp only [show γ.poly.length - 2 = γ.arc.length - 2 by omega]
    exact freshTrail_arc_getElem_penult γ
  · intro y hy hy0
    obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ γ.arc ∧ correctHexEmbed v = y := by
      simpa [FreshTrail.poly, List.mem_map] using hy
    by_cases hvn : v = next
    · rw [hvn]; exact hqre
    · refine freshTrail_arc_re_ge_one γ hv ?_ hvn
      intro hc
      exact hy0 (by rw [hc, correctHexEmbed_hexOrigin])
  · intro y hy
    rw [habs]
    exact escBound_lt γ hy
  · intro i j hi hj h11 h12 h21 h22
    exact freshTrail_poly_edges_disjoint γ hnext i j hi hj h11 h12 h21 h22
  · intro y hy hyq
    obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ γ.arc ∧ correctHexEmbed v = y := by
      simpa [FreshTrail.poly, List.mem_map] using hy
    exact hsep v hv (fun hc => hyq (by rw [hc]))

/-- **The winding of a configuration closed by an escape polyline.** -/
theorem freshTrail_exit_winding (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (c d : ℝ) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (hesc : 0 < sg * d)
    (hqre : 1 ≤ (correctHexEmbed next).re)
    (hsep : ∀ v ∈ γ.arc, v ≠ next →
      c * (correctHexEmbed v).re + d * (correctHexEmbed v).im
        < c * (correctHexEmbed next).re + d * (correctHexEmbed next).im)
    (hnd : HexArea.cross (correctHexEmbed next - correctHexEmbed prev)
      (Complex.I * ((sg * escBound γ : ℝ) : ℂ)) ≠ 0) :
    γ.winding = (if 0 < sg then Real.pi / 2 else -(Real.pi / 2))
      - Complex.arg (Complex.I * ((sg * escBound γ : ℝ) : ℂ) /
        (correctHexEmbed next - correctHexEmbed prev)) := by
  have hM1 : 1 ≤ escBound γ := escBound_ge_one γ
  have hhyp := freshTrail_closureHyp γ hout hprev c d sg hsg hesc hqre hsep
  have hw := ArcClosure.closure_winding hhyp hnd
  have hpolyV : polyWind γ.poly = γ.winding := by
    rw [FreshTrail.poly, ← hexWalkWinding_eq_polyWind, FreshTrail.winding_eq_arc]
  rw [hpolyV] at hw
  rw [hw]
  congr 1
  rcases hsg with rfl | rfl
  · rw [if_pos (by linarith : (0:ℝ) < 1 * escBound γ), if_pos (by norm_num : (0:ℝ) < 1)]
  · rw [if_neg (by nlinarith : ¬ (0:ℝ) < (-1) * escBound γ),
      if_neg (by norm_num : ¬ (0:ℝ) < (-1:ℝ))]

/-! ## Coordinates of the embedding -/

lemma embed_re (x y : ℤ) (b : Bool) :
    (correctHexEmbed (x, y, b)).re = (-3 * ((x:ℝ) + y)) / 2 + (if b then 1 else 0) := by
  cases b <;> simp [correctHexEmbed]

lemma embed_im (x y : ℤ) (b : Bool) :
    (correctHexEmbed (x, y, b)).im = ((x:ℝ) - y) * Real.sqrt 3 / 2 := by
  cases b <;> simp [correctHexEmbed]

lemma sqrt3_pos : (0:ℝ) < Real.sqrt 3 := by positivity

lemma sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The functional `im - re/√3`, constant on the slanted sides of the strip. -/
lemma embed_slant (x y : ℤ) (b : Bool) :
    (correctHexEmbed (x, y, b)).im - (correctHexEmbed (x, y, b)).re / Real.sqrt 3
      = Real.sqrt 3 * x - (if b then 1 else 0) / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
  rw [embed_re, embed_im]
  field_simp
  rw [h3]; ring

/-- Every vertex of the strip embeds into `re ≤ 3T/2`. -/
lemma strip_embed_re_le (T L : ℕ) (v : HexVertex) (hv : PaperFinStrip T L v) :
    (correctHexEmbed v).re ≤ 3 * (T:ℝ) / 2 := by
  obtain ⟨x, y, b⟩ := v
  obtain ⟨hinf, -⟩ := hv
  cases b
  · simp only [PaperInfStrip, if_false, Bool.false_eq_true] at hinf
    have h : -(T:ℤ) ≤ x + y := hinf.1
    have : -(T:ℝ) ≤ (x : ℝ) + y := by exact_mod_cast h
    rw [embed_re]
    simp only [if_false, Bool.false_eq_true, add_zero]
    linarith
  · simp only [PaperInfStrip, if_true] at hinf
    have h : -((T:ℤ) - 1) ≤ x + y := hinf.1
    have : -((T:ℝ) - 1) ≤ (x : ℝ) + y := by exact_mod_cast h
    rw [embed_re]
    simp only [if_true]
    linarith

/-! ## Hex edges are never vertical -/

/-- The three honeycomb edge directions have real part `±1` or `∓1/2`; in
particular no edge of the lattice is vertical. -/
lemma hexEdge_re_ne (u v : HexVertex) (hadj : hexGraph.Adj u v) :
    (correctHexEmbed v - correctHexEmbed u).re ≠ 0 := by
  obtain ⟨x, y, b⟩ := u
  obtain ⟨x', y', b'⟩ := v
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3 <;>
    subst h1 <;> subst h2 <;>
    rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha <;> subst hb <;>
    simp only [correctHexEmbed, Complex.sub_re] <;> push_cast <;> intro hc <;> norm_num at hc <;>
    linarith

/-! ## The two winding bounds -/

/-- **The winding bound for an upward escape.** -/
theorem freshTrail_exit_bound_up (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (c d : ℝ) (hd : 0 < d)
    (hqre : 1 ≤ (correctHexEmbed next).re)
    (hsep : ∀ v ∈ γ.arc, v ≠ next →
      c * (correctHexEmbed v).re + d * (correctHexEmbed v).im
        < c * (correctHexEmbed next).re + d * (correctHexEmbed next).im)
    (hdir : 0 ≤ (correctHexEmbed next - correctHexEmbed prev).im ∨
      0 ≤ (correctHexEmbed next - correctHexEmbed prev).re) :
    |γ.winding| ≤ Real.pi := by
  set w : ℂ := correctHexEmbed next - correctHexEmbed prev with hwdef
  have hM1 : 1 ≤ escBound γ := escBound_ge_one γ
  have hMpos : 0 < escBound γ := by linarith
  have hwre : w.re ≠ 0 := hexEdge_re_ne prev next γ.adj
  have hwne : w ≠ 0 := by
    intro hc
    exact hwre (by rw [hc]; simp)
  have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.2 hwne
  have hnd : HexArea.cross w (Complex.I * ((1 * escBound γ : ℝ) : ℂ)) ≠ 0 := by
    have he : HexArea.cross w (Complex.I * ((1 * escBound γ : ℝ) : ℂ)) = w.re * escBound γ := by
      simp [HexArea.cross]
    rw [he]
    exact mul_ne_zero hwre (ne_of_gt hMpos)
  have hW := freshTrail_exit_winding γ hout hprev c d 1 (Or.inl rfl) (by linarith) hqre hsep hnd
  rw [if_pos (by norm_num : (0:ℝ) < 1)] at hW
  set θ : ℝ := Complex.arg (Complex.I * ((1 * escBound γ : ℝ) : ℂ) / w) with hθdef
  have hzre : (Complex.I * ((1 * escBound γ : ℝ) : ℂ) / w).re
      = (1 * escBound γ) * w.im / Complex.normSq w := by
    simp [Complex.div_re]
  have hzim : (Complex.I * ((1 * escBound γ : ℝ) : ℂ) / w).im
      = (1 * escBound γ) * w.re / Complex.normSq w := by
    simp [Complex.div_im]
  have hlow : -(Real.pi / 2) ≤ θ := by
    rw [hθdef]
    refine Complex.neg_pi_div_two_le_arg_iff.2 ?_
    rcases hdir with him | hre
    · left
      rw [hzre]
      have : 0 ≤ (1 * escBound γ) * w.im := by
        rw [one_mul]; exact mul_nonneg (le_of_lt hMpos) him
      positivity
    · right
      rw [hzim]
      have : 0 ≤ (1 * escBound γ) * w.re := by
        rw [one_mul]; exact mul_nonneg (le_of_lt hMpos) hre
      positivity
  have hhigh : θ ≤ Real.pi := Complex.arg_le_pi _
  rw [hW]
  rw [abs_le]
  constructor <;> [linarith [Real.pi_pos]; linarith]

/-- **The winding bound for a downward escape.** -/
theorem freshTrail_exit_bound_down (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (c d : ℝ) (hd : d < 0)
    (hqre : 1 ≤ (correctHexEmbed next).re)
    (hsep : ∀ v ∈ γ.arc, v ≠ next →
      c * (correctHexEmbed v).re + d * (correctHexEmbed v).im
        < c * (correctHexEmbed next).re + d * (correctHexEmbed next).im)
    (hdir : (correctHexEmbed next - correctHexEmbed prev).im ≤ 0 ∨
      0 < (correctHexEmbed next - correctHexEmbed prev).re) :
    |γ.winding| ≤ Real.pi := by
  set w : ℂ := correctHexEmbed next - correctHexEmbed prev with hwdef
  have hM1 : 1 ≤ escBound γ := escBound_ge_one γ
  have hMpos : 0 < escBound γ := by linarith
  have hwre : w.re ≠ 0 := hexEdge_re_ne prev next γ.adj
  have hwne : w ≠ 0 := by
    intro hc
    exact hwre (by rw [hc]; simp)
  have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.2 hwne
  have hnd : HexArea.cross w (Complex.I * (((-1) * escBound γ : ℝ) : ℂ)) ≠ 0 := by
    have he : HexArea.cross w (Complex.I * (((-1) * escBound γ : ℝ) : ℂ))
        = w.re * (-(escBound γ)) := by
      simp [HexArea.cross]
    rw [he]
    exact mul_ne_zero hwre (by linarith)
  have hW := freshTrail_exit_winding γ hout hprev c d (-1) (Or.inr rfl) (by linarith) hqre hsep hnd
  rw [if_neg (by norm_num : ¬ (0:ℝ) < -1)] at hW
  set θ : ℝ := Complex.arg (Complex.I * (((-1) * escBound γ : ℝ) : ℂ) / w) with hθdef
  have hzre : (Complex.I * (((-1) * escBound γ : ℝ) : ℂ) / w).re
      = ((-1) * escBound γ) * w.im / Complex.normSq w := by
    simp [Complex.div_re]
  have hzim : (Complex.I * (((-1) * escBound γ : ℝ) : ℂ) / w).im
      = ((-1) * escBound γ) * w.re / Complex.normSq w := by
    simp [Complex.div_im]
  have hhigh : θ ≤ Real.pi / 2 := by
    rw [hθdef]
    refine Complex.arg_le_pi_div_two_iff.2 ?_
    rcases hdir with him | hre
    · left
      rw [hzre]
      have hnum : 0 ≤ ((-1) * escBound γ) * w.im := by
        have : 0 ≤ escBound γ * (-w.im) := mul_nonneg (le_of_lt hMpos) (by linarith)
        nlinarith
      positivity
    · right
      rw [hzim]
      have hnum : ((-1) * escBound γ) * w.re < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum hnsq
  have hlow : -Real.pi < θ := Complex.neg_pi_lt_arg _
  rw [hW, abs_le]
  constructor <;> [linarith; linarith [Real.pi_pos]]

end ExitWinding

end
