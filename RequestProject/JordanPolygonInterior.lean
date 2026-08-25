/-
# A simple polygon has an interior

The polygon side of the Jordan curve theorem, in the form needed by the
continuous development: **a simple closed polygon with at least four vertices
has a point of non-zero winding number**, i.e. its complement is disconnected.

The proof is the classical "jump across an edge" argument, and it uses only
material already available in the polygon files:

* `HexArea.ptWind_jump_edge` (`RequestProject.SAWUmlaufWindJump`) — the winding
  numbers of two points on opposite sides of an edge, close to a fixed interior
  point `m` of that edge, differ by exactly `2π`;
* `simple_edge_openSegment_not_mem` (`RequestProject.SAWUmlaufCycleAdjacent`) —
  an interior point of one edge of a simple polygon lies on no other edge;
* `exists_clearance` (`RequestProject.SAWUmlaufJordanDichotomy`) — a whole ball
  around `m` misses all the other edges.

Since the two winding numbers differ by `2π ≠ 0`, at least one of them is
non-zero.  This is the statement consumed by the Jordan separation step of
`RequestProject.JordanCurveTheorem`.
-/

import RequestProject.Imports
import RequestProject.SAWUmlaufJordanDichotomy
import RequestProject.SAWUmlaufWindJump
import RequestProject.SAWUmlaufCycleAdjacent

open Real Complex

noncomputable section

namespace JordanCurve

/-- Two points arbitrarily close to an interior point `m` of the segment
`[a, b]`, strictly on the two sides of the line through `a` and `b`. -/
lemma exists_perturb_edge (a b m : ℂ) (hab : a ≠ b) (hm : m ∈ openSegment ℝ a b)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ y z : ℂ, dist y m < ρ ∧ dist z m < ρ ∧
      0 < HexArea.cross (b - a) (y - a) ∧ HexArea.cross (b - a) (z - a) < 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hnorm : 0 < ‖b - a‖ := norm_pos_iff.2 hba
  set t : ℝ := ρ / (2 * ‖b - a‖) with ht
  have htpos : 0 < t := by positivity
  set u : ℂ := (t : ℂ) * (Complex.I * (b - a)) with hu
  have hunorm : ‖u‖ = t * ‖b - a‖ := by
    rw [hu, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos htpos]
  have hulen : ‖u‖ < ρ := by
    have hval : t * ‖b - a‖ = ρ / 2 := by
      rw [ht]; field_simp
    rw [hunorm, hval]
    linarith
  -- the cross product of the offset with the edge direction
  have hcross : HexArea.cross (b - a) u = t * Complex.normSq (b - a) := by
    rw [hu, cross_real_mul, cross_I_mul_self]
  have hma : HexArea.cross (b - a) (m - a) = 0 := by
    obtain ⟨p, q, hp, hq, hpq, hm'⟩ := hm
    have hm'' : m - a = (q : ℂ) * (b - a) := by
      rw [← hm']
      have : (p : ℝ) = 1 - q := by linarith
      simp [Complex.real_smul, this]
      ring
    rw [hm'', cross_real_mul, HexArea.cross_eq_zero_self, mul_zero]
  have hnsq : 0 < Complex.normSq (b - a) := by
    rw [Complex.normSq_pos]
    exact hba
  refine ⟨m + u, m - u, ?_, ?_, ?_, ?_⟩
  · rw [Complex.dist_eq]
    simpa using hulen
  · rw [Complex.dist_eq]
    have : m - u - m = -u := by ring
    rw [this, norm_neg]
    exact hulen
  · have : m + u - a = (m - a) + u := by ring
    rw [this, HexArea.cross_add_right, hma, hcross, zero_add]
    positivity
  · have : m - u - a = (m - a) + (-u) := by ring
    rw [this, HexArea.cross_add_right, hma, zero_add]
    have hneg : HexArea.cross (b - a) (-u) = - HexArea.cross (b - a) u := by
      simp [HexArea.cross, Complex.neg_re, Complex.neg_im]
      ring
    rw [hneg, hcross]
    nlinarith

/-- **A simple closed polygon with at least four vertices has a point of
non-zero winding number.**  Equivalently: it has an interior. -/
theorem exists_ptWind_ne_zero_of_simple (L : List ℂ) (h4 : 4 ≤ L.length)
    (hsimple : PolygonSimple L) :
    ∃ x : ℂ, (∀ e ∈ HexArea.cycleEdges L, x ∉ segment ℝ e.1 e.2) ∧
      HexArea.ptWind x L ≠ 0 := by
  classical
  -- present the polygon as `a :: b :: R`
  obtain ⟨a, b, R, rfl⟩ : ∃ (a b : ℂ) (R : List ℂ), L = a :: b :: R := by
    match L, h4 with
    | a :: b :: R, _ => exact ⟨a, b, R, rfl⟩
  have hnd : (a :: b :: R).Nodup := hsimple.1
  have hab : a ≠ b := by
    simp only [List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h)
  have habE : (a, b) ∈ closedEdges (a :: b :: R) := by
    have h := cycleEdges_cons_cons a b R
    rw [HexArea.cycleEdges_eq_closedEdges] at h
    rw [h]; exact List.mem_cons_self
  -- the midpoint of the leading edge
  set m : ℂ := ((2⁻¹ : ℝ) : ℂ) * a + ((2⁻¹ : ℝ) : ℂ) * b with hmdef
  have hm : m ∈ openSegment ℝ a b := by
    refine ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [hmdef, Complex.real_smul]
  -- the other edges avoid `m`
  set T : List (ℂ × ℂ) := (b :: (R ++ [a])).zip ((b :: (R ++ [a])).drop 1) with hT
  have hpath : ∀ p ∈ T, m ∉ segment ℝ p.1 p.2 := by
    intro p hp
    obtain ⟨hpE, hpne⟩ := mem_closedEdges_of_mem_tail_zip a b R hnd p hp
    exact simple_edge_openSegment_not_mem (a :: b :: R) h4 hsimple a b p.1 p.2
      habE hpE hpne m hm
  obtain ⟨δ, hδpos, hjump⟩ := HexArea.ptWind_jump_edge a b R m hab hm hpath
  obtain ⟨ε, hεpos, hclear⟩ := exists_clearance T m hpath
  obtain ⟨y, z, hym, hzm, hcy, hcz⟩ :=
    exists_perturb_edge a b m hab hm (min δ ε) (lt_min hδpos hεpos)
  -- both perturbed points lie off all closed edges
  have hoff : ∀ w : ℂ, dist w m < min δ ε → HexArea.cross (b - a) (w - a) ≠ 0 →
      ∀ e ∈ HexArea.cycleEdges (a :: b :: R), w ∉ segment ℝ e.1 e.2 := by
    intro w hw hcw e he
    rw [cycleEdges_cons_cons] at he
    rcases List.mem_cons.mp he with rfl | he'
    · intro hmem
      exact hcw (HexArea.cross_combo_segment a b w hmem)
    · exact hclear w (lt_of_lt_of_le hw (min_le_right _ _)) e he'
  have hoffy : ∀ e ∈ HexArea.cycleEdges (a :: b :: R), y ∉ segment ℝ e.1 e.2 :=
    hoff y hym (ne_of_gt hcy)
  have hoffz : ∀ e ∈ HexArea.cycleEdges (a :: b :: R), z ∉ segment ℝ e.1 e.2 :=
    hoff z hzm (ne_of_lt hcz)
  have hvy : ∀ v ∈ (a :: b :: R), v ≠ y :=
    fun v hv => HexArea.vertices_ne_of_avoids_cycleEdges _ y hoffy v hv
  have hvz : ∀ v ∈ (a :: b :: R), v ≠ z :=
    fun v hv => HexArea.vertices_ne_of_avoids_cycleEdges _ z hoffz v hv
  have hjmp : HexArea.ptWind y (a :: b :: R) - HexArea.ptWind z (a :: b :: R)
      = 2 * Real.pi :=
    hjump y z (lt_of_lt_of_le hym (min_le_left _ _)) (lt_of_lt_of_le hzm (min_le_left _ _))
      hvy hvz hcy hcz
  -- the two winding numbers differ, so one of them is non-zero
  by_cases hy0 : HexArea.ptWind y (a :: b :: R) = 0
  · refine ⟨z, hoffz, ?_⟩
    intro hz0
    rw [hy0, hz0] at hjmp
    linarith [Real.pi_pos]
  · exact ⟨y, hoffy, hy0⟩

end JordanCurve
