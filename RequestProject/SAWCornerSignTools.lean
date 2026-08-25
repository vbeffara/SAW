/-
# Sign tools for the corner of a honeycomb polygon

Small, reusable facts needed to turn the orientation criterion
`HexArea.corner_orient_of_third_edge` (`RequestProject.SAWCornerOrient`) into a
statement about the *turn* at a corner:

* `hex_corner_cross_ne_zero` — two distinct edge directions at a honeycomb
  vertex are never parallel;
* `midEdgeDir_sum_zero` and `midEdgeDir_third` — the three edge directions at a
  vertex sum to `0`, so the third one is `-(dᵢ + dⱼ)`;
* `arg_pos_of_cross_pos` / `arg_neg_of_cross_neg` — the sign of the turn
  `arg (z / w)` is the sign of the cross product `cross w z`;
* `closedEdges_fst_mem` / `closedEdges_snd_mem` — both endpoints of a closed
  edge of a polygon are vertices of that polygon.
-/

import RequestProject.Imports
import RequestProject.SAWHexEdgeGeometry

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## The three directions at a honeycomb vertex -/

/-- Two distinct edge directions at a honeycomb vertex are not parallel. -/
lemma hex_corner_cross_ne_zero (v : HexVertex) (i j : Fin 3) (hij : i ≠ j) :
    HexArea.cross (midEdgeDir v i) (midEdgeDir v j) ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases v with ⟨x, y, b⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all (config := { decide := true }) only [ne_eq] <;>
    simp [midEdgeDir, hexNeighbors3, trueNeighbors, falseNeighbors, correctHexEmbed,
      HexArea.cross] <;> nlinarith [h3]

/-- The three edge directions at a honeycomb vertex sum to zero. -/
lemma midEdgeDir_sum_zero (v : HexVertex) :
    midEdgeDir v 0 + midEdgeDir v 1 + midEdgeDir v 2 = 0 := by
  rcases v with ⟨x, y, b⟩
  cases b <;>
    simp [midEdgeDir, hexNeighbors3, trueNeighbors, falseNeighbors, correctHexEmbed,
      Complex.ext_iff] <;> constructor <;> ring

/-- The third direction at a honeycomb vertex is minus the sum of the other
two. -/
lemma midEdgeDir_third (v : HexVertex) (m i j : Fin 3) (hmi : m ≠ i) (hmj : m ≠ j)
    (hij : i ≠ j) : midEdgeDir v m = -(midEdgeDir v i + midEdgeDir v j) := by
  have h := midEdgeDir_sum_zero v
  fin_cases m <;> fin_cases i <;> fin_cases j <;> simp_all <;> linear_combination h

/-! ## The sign of a turn -/

/-- A positive cross product means a positive turn. -/
lemma arg_pos_of_cross_pos (w z : ℂ) (hw : w ≠ 0) (h : 0 < HexArea.cross w z) :
    0 < Complex.arg (z / w) := by
  rw [HexArea.cross] at h
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have him : (z / w).im = (w.re * z.im - w.im * z.re) / Complex.normSq w := by
    rw [Complex.div_im]; field_simp
  have hpos : 0 < (z / w).im := by rw [him]; positivity
  rcases lt_trichotomy (Complex.arg (z / w)) 0 with h1 | h1 | h1
  · exact absurd (Complex.arg_neg_iff.mp h1) (by linarith)
  · rw [Complex.arg_eq_zero_iff] at h1; linarith [h1.2]
  · exact h1

/-- A negative cross product means a negative turn. -/
lemma arg_neg_of_cross_neg (w z : ℂ) (hw : w ≠ 0) (h : HexArea.cross w z < 0) :
    Complex.arg (z / w) < 0 := by
  rw [HexArea.cross] at h
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have him : (z / w).im = (w.re * z.im - w.im * z.re) / Complex.normSq w := by
    rw [Complex.div_im]; field_simp
  refine Complex.arg_neg_iff.mpr ?_
  rw [him]
  exact div_neg_of_neg_of_pos h hns

/-! ## Endpoints of a closed edge -/

lemma closedEdges_fst_mem (V : List ℂ) (e : ℂ × ℂ) (he : e ∈ closedEdges V) : e.1 ∈ V :=
  (List.of_mem_zip he).1

lemma closedEdges_snd_mem (V : List ℂ) (e : ℂ × ℂ) (he : e ∈ closedEdges V) : e.2 ∈ V := by
  have h := (List.of_mem_zip he).2
  simpa using (List.mem_rotate (l := V) (n := 1)).mp h

end
