/-
# The loop of a configuration that returns to `paperStart`

A configuration `γ : FreshTrail T L prev paperStart` is a trail from
`paperStart` to `prev` together with the fresh mid-edge `(prev, paperStart)`.
Closing that mid-edge turns it into a *closed* hex trail

  `paperStart :: nex :: Mt ++ [paperStart]`,

which is exactly the shape consumed by `hex_loop_turning_at_paperStart` in
`RequestProject.SAWStartVertexOrientation`.  This file performs that structural
decomposition; the arithmetic that pins `paperStart_inner_winding_one/two` then
lives in `RequestProject.SAWStartVertex`.
-/

import RequestProject.Imports
import RequestProject.SAWStartVertexOrientation
import RequestProject.SAWFreshTrailPath

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-- Closing the final mid-edge of a configuration that returns to `paperStart`
gives a closed trail. -/
lemma freshTrail_close_isTrail {T L : ℕ} {prev : HexVertex}
    (γ : FreshTrail T L prev paperStart) : (γ.walk.concat γ.adj).IsTrail := by
  rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat,
    List.concat_eq_append]
  refine List.nodup_append.mpr ⟨γ.is_trail.edges_nodup, by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  intro h
  exact γ.fresh (h ▸ ha)

/-- The closed vertex list of a configuration returning to `paperStart` is a
hex trail list. -/
lemma freshTrail_loop_hexTrailList {T L : ℕ} {prev : HexVertex}
    (γ : FreshTrail T L prev paperStart) :
    HexTrailList (γ.walk.support ++ [paperStart]) := by
  have h : (γ.walk.concat γ.adj).support = γ.walk.support ++ [paperStart] := by
    rw [SimpleGraph.Walk.support_concat]; simp
  rw [← h]
  exact walk_support_is_hex_trail_list' _ (freshTrail_close_isTrail γ)

/-- **Structure of the loop of a configuration returning to `paperStart`.** -/
lemma paperStart_loop_decomp {T L : ℕ} {prev : HexVertex}
    (γ : FreshTrail T L prev paperStart) (hne : prev ≠ paperStart) :
    ∃ (nex : HexVertex) (Mt : List HexVertex),
      γ.walk.support = paperStart :: nex :: Mt ∧
      1 ≤ Mt.length ∧
      (nex :: Mt).getLast (List.cons_ne_nil _ _) = prev ∧
      HexTrailList (paperStart :: ((nex :: Mt) ++ [paperStart])) ∧
      (nex :: Mt).Nodup ∧
      hexGraph.Adj paperStart nex ∧ nex ≠ prev := by
  have hpath : γ.walk.IsPath := freshTrail_isPath γ hne
  have hTL := freshTrail_loop_hexTrailList γ
  have hlast : γ.walk.support.getLast (by simp) = prev := γ.walk.getLast_support
  have hfresh := γ.fresh
  obtain ⟨w, hw⟩ : ∃ w : hexGraph.Walk paperStart prev, γ.walk = w := ⟨_, rfl⟩
  rw [hw] at hpath hTL hfresh
  rw [hw] at hlast
  rw [hw]
  clear hw
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ b _ h q =>
    have hbne : b ≠ prev := by
      rintro rfl
      refine hfresh ?_
      simp [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
    have hq1 : 1 ≤ q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0) hbne
      · exact h0
    have hsupp : (SimpleGraph.Walk.cons h q).support
        = paperStart :: b :: q.support.tail := by
      rw [SimpleGraph.Walk.support_cons, ← SimpleGraph.Walk.support_eq_cons]
    have htailcons : b :: q.support.tail = q.support :=
      (SimpleGraph.Walk.support_eq_cons q).symm
    have hnd := hpath.support_nodup
    rw [hsupp] at hnd hTL
    refine ⟨b, q.support.tail, hsupp, ?_, ?_, hTL, ?_, h, hbne⟩
    · have hlen : q.support.length = q.length + 1 := q.length_support
      have hst : q.support.tail.length = q.length := by
        rw [List.length_tail, hlen]
        omega
      omega
    · simp only [htailcons]
      exact q.getLast_support
    · exact (List.nodup_cons.mp hnd).2

end
