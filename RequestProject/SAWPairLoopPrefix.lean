/-
# The prefix of a pair configuration escapes the loop

This file supplies the two combinatorial/geometric bricks that the orientation
argument of `RequestProject.SAWPairLoopOrientation` needs in order to know that
the third neighbour `n_m` of `v` (the vertex the prefix arrives from) lies
*outside* the loop that the configuration cuts out at `v`:

* `pair_prefix_vertex_not_mem_loop` — **no vertex of the prefix, other than `v`
  itself, is a vertex of the loop.**  This is 3-regularity again: a loop vertex
  already uses two of its three edges for the loop, and a prefix visit to it
  would use two more (the prefix has both its endpoints elsewhere: `paperStart`
  is not on the loop, and `v` is excluded by hypothesis).  At the far end `n_k`
  of the loop only two walk edges are available at all, and one of them is
  already used by the loop.

* `hex_ptWind_eq_of_chain` — **the point-winding number of an embedded hex
  polygon is constant along a lattice path avoiding the polygon's vertices.**
  Two embedded honeycomb edges with no common endpoint are disjoint
  (`hex_edges_disjoint`), so each step of the path is a segment avoiding every
  closed edge of the polygon and `HexArea.ptWind_eq_of_segment_avoids` applies.

Together they transport the known value `ptWind (embed paperStart) = 0` along
the prefix to `ptWind (embed n_m) = 0`, which is `pairLoop_ptWind_arrive_of_start`.
-/

import RequestProject.Imports
import RequestProject.SAWPairLoopWinding
import RequestProject.SAWHexEdgeGeometry
import RequestProject.SAWVEdgeCountAux
import RequestProject.SAWUmlaufPtWindMove
import RequestProject.SAWCornerOrient
import RequestProject.SAWCornerSignTools

open Real Complex ComplexConjugate Filter Topology
open HexArea

noncomputable section

set_option maxHeartbeats 1600000

variable {T L : ℕ} {v : HexVertex} {k : Fin 3}

/-! ## No prefix vertex other than `v` lies on the loop -/

/-- **The prefix avoids the loop.**  A vertex of the prefix other than `v` is
not a vertex of the loop: the loop uses two of its three edges and the prefix,
which neither starts nor ends there, would use two more. -/
lemma pair_prefix_vertex_not_mem_loop (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k)
    (hps : paperStart ∉ (v :: (pairInner hv_ne γ).support))
    (w : HexVertex) (hw : w ∈ (pairPrefix hv_ne γ).support) (hwv : w ≠ v) :
    w ∉ (v :: (pairInner hv_ne γ).support) := by
  intro hmem
  have hwinner : w ∈ (pairInner hv_ne γ).support := by
    rcases List.mem_cons.1 hmem with h | h
    · exact absurd h hwv
    · exact h
  have hwps : w ≠ paperStart := by rintro rfl; exact hps hmem
  set Q := SimpleGraph.Walk.cons (hexNeighbors3_adj v (pairExitIdx hv_ne γ))
      (pairInner hv_ne γ) with hQ
  have hsum : vEdgeCount w γ.1.walk
      = vEdgeCount w (pairPrefix hv_ne γ) + vEdgeCount w Q := by
    conv_lhs => rw [pairDecomp hv_ne γ]
    exact vEdgeCount_append w _ _
  have hP1 : 0 < vEdgeCount w (pairPrefix hv_ne γ) :=
    vEdgeCount_pos_of_mem_support_ne_start _ w hw hwps
  have hPpar := vEdgeCount_parity paperStart v (pairPrefix hv_ne γ) w
  rw [if_neg hwps, if_neg hwv] at hPpar
  have hP2 : 2 ≤ vEdgeCount w (pairPrefix hv_ne γ) := by omega
  have hQmem : w ∈ Q.support := by
    rw [hQ, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ hwinner
  have hQ1 : 0 < vEdgeCount w Q :=
    vEdgeCount_pos_of_mem_support_ne_start Q w hQmem hwv
  by_cases hnk : w = hexNeighbors3 v k
  · have h2 : vEdgeCount w γ.1.walk ≤ 2 := by
      rw [hnk]; exact pair_walk_vEdgeCount_nk_le_two γ
    omega
  · have hQpar := vEdgeCount_parity v (hexNeighbors3 v k) Q w
    rw [if_neg hwv, if_neg hnk] at hQpar
    have h3 := pair_walk_vEdgeCount_le_three γ w
    omega

/-! ## The winding is constant along a lattice path off the polygon -/

/-- **The point-winding number is constant along a lattice path avoiding the
polygon.**  If every closed edge of the polygon `P` is an embedded lattice edge
between two vertices of `loopVerts`, and `l` is a lattice path none of whose
vertices belongs to `loopVerts`, then `ptWind` is the same at both ends of
`l`. -/
lemma hex_ptWind_eq_of_chain (P : List ℂ) (loopVerts : List HexVertex)
    (hedges : ∀ e ∈ HexArea.cycleEdges P, ∃ c d : HexVertex, hexGraph.Adj c d ∧
        c ∈ loopVerts ∧ d ∈ loopVerts ∧ e = (correctHexEmbed c, correctHexEmbed d)) :
    ∀ (l : List HexVertex) (hne : l ≠ []), List.IsChain hexGraph.Adj l →
      (∀ w ∈ l, w ∉ loopVerts) →
      HexArea.ptWind (correctHexEmbed (l.head hne)) P
        = HexArea.ptWind (correctHexEmbed (l.getLast hne)) P := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a t ih =>
    intro _ hchain hoff
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hab, hrest⟩ := hchain
      have hstep : HexArea.ptWind (correctHexEmbed a) P
          = HexArea.ptWind (correctHexEmbed b) P := by
        refine HexArea.ptWind_eq_of_segment_avoids P _ _ ?_
        intro e he
        obtain ⟨c, d, hcd, hc, hd, rfl⟩ := hedges e he
        rw [Set.disjoint_left]
        intro x hx hx2
        have hac : a ≠ c := by rintro rfl; exact hoff a (by simp) hc
        have had : a ≠ d := by rintro rfl; exact hoff a (by simp) hd
        have hbc : b ≠ c := by rintro rfl; exact hoff b (by simp) hc
        have hbd : b ≠ d := by rintro rfl; exact hoff b (by simp) hd
        exact hex_edges_disjoint a b c d hab hcd hac had hbc hbd x hx hx2
      have hIH := ih (List.cons_ne_nil b t') hrest
        (fun w hw => hoff w (List.mem_cons_of_mem _ hw))
      simp only [List.head_cons] at hIH ⊢
      rw [hstep, hIH, List.getLast_cons (List.cons_ne_nil b t')]

end
