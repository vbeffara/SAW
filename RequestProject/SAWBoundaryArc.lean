/-
# The arc of a configuration that leaves the strip

This file prepares the single remaining geometric input of the boundary
evaluation, `freshTrail_boundary_winding_bound` (`|γ.winding| ≤ π` for a
configuration whose final mid-edge leaves the strip).  It supplies the
structural facts about the *arc* of a configuration,

  `γ.arc = hexOrigin :: γ.walk.support ++ [next]`,

the vertex list whose turning is, by definition, `γ.winding`:

* `freshTrail_T_pos`, `freshTrail_L_pos` — a configuration can only exist when
  `1 ≤ T` and `1 ≤ L` (for `T = 0` or `L = 0` the strip contains no `TRUE`
  vertex at all, so it does not even contain `paperStart`).  This means the two
  positivity hypotheses need not be threaded through the boundary evaluation.
* `freshTrail_next_eq_hexOrigin_iff` — the arc is *degenerate* (its two
  endpoints `hexOrigin` and `next` coincide) exactly when the configuration
  returns to `paperStart`.  This splits the winding bound into the *loop case*
  and the *simple-arc case*.
* `freshTrail_arc_hexTrailList` — the arc is a honeycomb trail list (its
  consecutive vertices are adjacent and it never backtracks), so the turning
  machinery of `SAWTurningNumber` applies to it;
* `freshTrail_arc_nodup` — in the simple-arc case the arc has *distinct*
  vertices, i.e. it is a simple arc, with both endpoints outside the strip and
  all interior vertices inside it.  This is the hypothesis of the planar
  Umlaufsatz-style argument that yields the winding bound;
* `freshTrail_winding_quantized` — consequently the winding is `(π/3)` times an
  integer signed-turn count, so the bound `|γ.winding| ≤ π` is equivalent to
  the integer bound `|signed turn count| ≤ 3`.

The remaining gap is then isolated as the two statements
`freshTrail_loop_winding_bound` and `freshTrail_simple_winding_bound` of
`RequestProject.SAWBoundaryWindingBound`.
-/

import RequestProject.Imports
import RequestProject.SAWFreshWindingAngle
import RequestProject.SAWTurningNumber

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## The strip is empty of `TRUE` vertices unless `1 ≤ T` and `1 ≤ L` -/

/-- A configuration only exists when the strip has positive width. -/
lemma freshTrail_T_pos {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : 1 ≤ T := by
  have h := γ.in_strip paperStart γ.walk.start_mem_support
  rw [PaperFinStrip, PaperInfStrip] at h
  simp [paperStart] at h
  omega

/-- A configuration only exists when the strip has positive length. -/
lemma freshTrail_L_pos {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : 1 ≤ L := by
  have h := γ.in_strip paperStart γ.walk.start_mem_support
  rw [PaperFinStrip] at h
  simp [paperStart] at h
  omega

/-! ## The arc of a configuration -/

/-- The vertex list whose turning is the winding of the configuration: the
support of the walk, with the outside endpoint `hexOrigin` of the initial
mid-edge prepended and the outside endpoint `next` of the final mid-edge
appended. -/
def FreshTrail.arc {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : List HexVertex :=
  hexOrigin :: γ.fullSupport

lemma FreshTrail.winding_eq_arc {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : γ.winding = hexWalkWinding γ.arc := rfl

lemma freshTrail_hexOrigin_notMem {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : hexOrigin ∉ γ.walk.support := by
  intro h
  exact hexOrigin_not_in_strip T (γ.in_strip _ h).1

lemma freshTrail_next_notMem {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next) :
    next ∉ γ.walk.support := fun h => hout (γ.in_strip _ h)

/-- Only `paperStart` can be the last vertex of a configuration whose final
mid-edge is the initial mid-edge `a`. -/
lemma freshTrail_prev_eq_paperStart {T L : ℕ} {prev : HexVertex}
    (γ : FreshTrail T L prev hexOrigin) : prev = paperStart := by
  have hadj := γ.adj
  have hin := γ.in_strip prev γ.walk.end_mem_support
  rcases prev with ⟨x, y, b⟩
  rw [PaperFinStrip, PaperInfStrip] at hin
  simp [hexGraph, hexOrigin] at hadj
  obtain ⟨hb, h⟩ := hadj
  subst hb
  simp at hin
  obtain ⟨hx, hy⟩ : x = 0 ∧ y = 0 := by omega
  subst hx; subst hy; rfl

/-- Conversely, a configuration that returns to `paperStart` and leaves the
strip must leave through the initial mid-edge `a`. -/
lemma freshTrail_next_eq_hexOrigin {T L : ℕ} {next : HexVertex}
    (γ : FreshTrail T L paperStart next) (hout : ¬ PaperFinStrip T L next) :
    next = hexOrigin := by
  have hT := freshTrail_T_pos γ
  have hL := freshTrail_L_pos γ
  have hadj := γ.adj
  rcases next with ⟨x, y, b⟩
  simp [hexGraph, paperStart] at hadj
  obtain ⟨hb, h⟩ := hadj
  subst hb
  simp only [hexOrigin, Prod.mk.injEq]
  by_contra hne
  simp only [and_true] at hne
  have hxy : (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact absurd ⟨hx, hy⟩ hne
    · left; omega
    · right; omega
  refine hout ⟨?_, ?_⟩
  · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst hx <;> subst hy <;>
      simp [PaperInfStrip] <;> omega
  · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst hx <;> subst hy <;>
      simp <;> omega

/-! ## The arc is a honeycomb trail list -/

/-- Closing the final mid-edge of a configuration gives a trail. -/
lemma freshTrail_concat_isTrail {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : (γ.walk.concat γ.adj).IsTrail := by
  rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat,
    List.concat_eq_append]
  refine List.nodup_append.mpr ⟨γ.is_trail.edges_nodup, by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  intro h
  exact γ.fresh (h ▸ ha)

/-- The vertex list of a configuration is a honeycomb trail list. -/
lemma freshTrail_fullSupport_hexTrailList {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : HexTrailList γ.fullSupport := by
  have h : (γ.walk.concat γ.adj).support = γ.fullSupport := by
    rw [SimpleGraph.Walk.support_concat]; simp [FreshTrail.fullSupport]
  rw [← h]
  exact walk_support_is_hex_trail_list' _ (freshTrail_concat_isTrail γ)

lemma freshTrail_fullSupport_head {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : γ.fullSupport.head? = some paperStart := by
  rw [freshTrail_fullSupport_cons γ]; rfl

/-- The second vertex of the vertex list of a configuration is either a vertex
of the walk or the outside endpoint `next`. -/
lemma freshTrail_fullSupport_snd {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) {v : HexVertex}
    (hv : v ∈ γ.fullSupport.tail.head?) : v ∈ γ.walk.support ∨ v = next := by
  have htail : γ.fullSupport.tail = γ.walk.support.tail ++ [next] := by
    rw [FreshTrail.fullSupport, γ.walk.support_eq_cons]; rfl
  rw [htail] at hv
  rcases hst : γ.walk.support.tail with _ | ⟨w, t⟩
  · rw [hst] at hv; simp at hv; exact Or.inr hv.symm
  · rw [hst] at hv
    simp at hv
    subst hv
    exact Or.inl (List.mem_of_mem_tail (hst ▸ List.mem_cons_self ..))

lemma hexOrigin_adj_paperStart : hexGraph.Adj hexOrigin paperStart := by
  simp [hexGraph, hexOrigin, paperStart]

/-- The walk of the arc: the configuration, closed by its final mid-edge and
opened at the front by the initial mid-edge. -/
def FreshTrail.arcWalk {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : hexGraph.Walk hexOrigin next :=
  SimpleGraph.Walk.cons hexOrigin_adj_paperStart (γ.walk.concat γ.adj)

lemma freshTrail_arcWalk_support {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) : γ.arcWalk.support = γ.arc := by
  simp [FreshTrail.arcWalk, FreshTrail.arc, FreshTrail.fullSupport,
    SimpleGraph.Walk.support_concat]

/-- The arc walk is a trail, as soon as the configuration does not leave
through the initial mid-edge. -/
lemma freshTrail_arcWalk_isTrail {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hne : next ≠ hexOrigin) :
    γ.arcWalk.IsTrail := by
  rw [FreshTrail.arcWalk, SimpleGraph.Walk.isTrail_cons]
  refine ⟨freshTrail_concat_isTrail γ, ?_⟩
  intro hmem
  have hsupp : hexOrigin ∈ (γ.walk.concat γ.adj).support :=
    SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem
  rw [SimpleGraph.Walk.support_concat] at hsupp
  simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hsupp
  rcases hsupp with h | h
  · exact freshTrail_hexOrigin_notMem γ h
  · exact hne h.symm

/-- **The arc of a configuration is a honeycomb trail list**, as soon as it does
not leave through the initial mid-edge. -/
lemma freshTrail_arc_hexTrailList {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hne : next ≠ hexOrigin) :
    HexTrailList γ.arc := by
  rw [← freshTrail_arcWalk_support γ]
  exact walk_support_is_hex_trail_list' _ (freshTrail_arcWalk_isTrail γ hne)

/-! ## The arc is simple -/

/-- **The arc of a configuration is a simple arc**: outside the degenerate case
`prev = paperStart` its vertices are pairwise distinct.  Its two endpoints
`hexOrigin` and `next` lie outside the strip and all its other vertices lie
inside the strip. -/
lemma freshTrail_arc_nodup {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hout : ¬ PaperFinStrip T L next)
    (hne : prev ≠ paperStart) : γ.arc.Nodup := by
  have hnext : next ≠ hexOrigin := fun h => hne (freshTrail_prev_eq_paperStart (h ▸ γ))
  have hpath : γ.walk.IsPath := freshTrail_isPath γ hne
  have hsupp : γ.walk.support.Nodup := hpath.support_nodup
  have h1 : next ∉ γ.walk.support := freshTrail_next_notMem γ hout
  have h2 : hexOrigin ∉ γ.walk.support := freshTrail_hexOrigin_notMem γ
  rw [FreshTrail.arc, FreshTrail.fullSupport, List.nodup_cons, List.nodup_append]
  refine ⟨?_, hsupp, List.nodup_singleton _, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact h2 h
    · exact hnext h.symm
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun h => h1 (h ▸ ha)

/-! ## Quantisation of the winding -/

/-- **The winding of a configuration is `(π/3)` times an integer.**  Hence the
bound `|γ.winding| ≤ π` is equivalent to the integer bound
`|hexSignedTurnCount γ.arc| ≤ 3`. -/
lemma freshTrail_winding_quantized {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hne : next ≠ hexOrigin) :
    γ.winding = (Real.pi / 3) * (hexSignedTurnCount γ.arc : ℝ) :=
  hexWalkWinding_eq_signedTurnCount _ (freshTrail_arc_hexTrailList γ hne)

lemma freshTrail_winding_bound_iff {T L : ℕ} {prev next : HexVertex}
    (γ : FreshTrail T L prev next) (hne : next ≠ hexOrigin) :
    |γ.winding| ≤ Real.pi ↔ |hexSignedTurnCount γ.arc| ≤ 3 := by
  have hpi := Real.pi_pos
  set c : ℤ := hexSignedTurnCount γ.arc with hc
  rw [freshTrail_winding_quantized γ hne, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < Real.pi / 3)]
  have hcast : |(c : ℝ)| = ((|c| : ℤ) : ℝ) := by push_cast; ring
  rw [hcast]
  constructor
  · intro h
    have h3 : ((|c| : ℤ) : ℝ) ≤ 3 := by nlinarith
    exact_mod_cast h3
  · intro h
    have h3 : ((|c| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast h
    nlinarith

end
