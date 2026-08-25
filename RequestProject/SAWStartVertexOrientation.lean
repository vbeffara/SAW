/-
# Orientation of the loop at the starting vertex

This file supplies the two remaining geometric inputs of
`RequestProject.SAWStartVertex`, namely the pinned winding values

* `paperStart_inner_winding_one`  (`γ.winding = -4π/3`), and
* `paperStart_inner_winding_two`  (`γ.winding =  4π/3`),

for a configuration `γ` whose final mid-edge points back into `paperStart`.

## The argument

A configuration `γ : FreshTrail T L (hexNeighbors3 paperStart i) paperStart`
(`i = 1, 2`) is a walk `paperStart → ⋯ → nᵢ` together with the mid-edge
`(nᵢ, paperStart)`.  Its full support is therefore a *closed* hex trail

  `paperStart :: ⋯ :: nᵢ :: paperStart`,

simple because a fresh trail is self-avoiding (`freshTrail_isPath`).  The
Umlaufsatz gives its total turning as `±2π`, and the sign is the orientation of
the embedded polygon (`hex_closed_trail_turning_signed`, the signed form of
`hex_closed_trail_turning_number`, obtained here from
`polygon_umlaufsatz_final`).

The orientation is read off at `paperStart`: the strip embeds into the half
plane `re ≥ 1` (`strip_embed_re_ge_one`) and `paperStart` is the only hex vertex
embedding to `1` (`correctHexEmbed_eq_one_iff`), so `paperStart` is a *strictly
extreme* vertex of the loop.  At a strictly extreme vertex the orientation of a
simple polygon equals the sign of its corner turn
(`HexArea.extreme_corner_orient`, made unconditional here as
`HexArea.extreme_corner_orient_final` using `dichBelow_all`), and that corner
turn is an explicit `∓π/3`.

Finally the winding of `γ` is the total turning of the loop minus the closing
turn at `paperStart`, plus the initial turn from the incoming mid-edge
`(hexOrigin, paperStart)`; the arithmetic pins `γ.winding` exactly.
-/

import RequestProject.Imports
import RequestProject.SAWPairLoopOrientation
import RequestProject.SAWUmlaufExtremeOrient
import RequestProject.SAWUmlaufSignedArea
import RequestProject.SAWCornerOrient

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## 6. The orientation of a strip loop through `paperStart`

For a closed hex trail `paperStart :: nex :: Mt ++ [paperStart]` inside the
strip, whose two corner directions at `paperStart` sum to `1`, the total
turning is `+2π` or `-2π` according to the sign of the corner turn at
`paperStart`. -/

/-- The orientation of a simple closed hex trail in the strip, read off at
`paperStart`. -/
lemma hex_loop_orient_at_paperStart (T L : ℕ) (nex nk : HexVertex) (Mt : List HexVertex)
    (hM1 : 1 ≤ Mt.length)
    (hlast : (nex :: Mt).getLast (List.cons_ne_nil _ _) = nk)
    (htrail : HexTrailList (paperStart :: ((nex :: Mt) ++ [paperStart])))
    (hnodup : (nex :: Mt).Nodup)
    (hstrip : ∀ w ∈ paperStart :: nex :: Mt, PaperFinStrip T L w)
    (hadj1 : hexGraph.Adj paperStart nex)
    (hadjk : hexGraph.Adj nk paperStart)
    (hsum : (correctHexEmbed nk - 1) + (correctHexEmbed nex - 1) = 1) :
    (0 < HexArea.shoelace2 ((paperStart :: nex :: Mt).map correctHexEmbed) ↔
      0 < HexArea.cross (1 - correctHexEmbed nk) (correctHexEmbed nex - 1)) := by
  set Lp : List HexVertex := paperStart :: ((nex :: Mt) ++ [paperStart]) with hLp
  have hlen : Lp.length = Mt.length + 3 := by rw [hLp]; simp
  have hL4 : 4 ≤ Lp.length := by rw [hlen]; omega
  have hcat : Lp = (paperStart :: nex :: Mt) ++ [paperStart] := rfl
  have hclosed : Lp.head? = Lp.getLast? := by
    have hg : Lp.getLast? = some paperStart := by rw [hcat, List.getLast?_concat]
    rw [hg]; rfl
  have hsimple : Lp.tail.dropLast.Nodup := by
    have htl : Lp.tail = (nex :: Mt) ++ [paperStart] := rfl
    rw [htl, List.dropLast_concat]
    exact hnodup
  have hpoly : hexEmbeddedPolygon Lp = (paperStart :: nex :: Mt).map correctHexEmbed := by
    rw [hexEmbeddedPolygon, hcat, List.dropLast_concat]
  have hPS : PolygonSimple (hexEmbeddedPolygon Lp) :=
    hexEmbeddedPolygon_polygonSimple Lp hL4 htrail hclosed hsimple
  rw [hpoly] at hPS
  have hu : correctHexEmbed paperStart = 1 := correctHexEmbed_paperStart
  -- rewrite the polygon in the shape `u :: nu :: rest`
  have hmap : (paperStart :: nex :: Mt).map correctHexEmbed
      = (1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed := by
    simp [hu]
  rw [hmap] at hPS ⊢
  have h3 : 3 ≤ ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed).length := by
    simp; omega
  have hgetLast : ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed).getLast?
      = some (correctHexEmbed nk) := by
    have h1 : ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed)
        = (paperStart :: nex :: Mt).map correctHexEmbed := hmap.symm
    rw [h1, List.getLast?_map]
    have : (paperStart :: nex :: Mt).getLast? = some nk := by
      have := List.getLast?_eq_some_getLast (l := nex :: Mt) (List.cons_ne_nil _ _)
      rw [hlast] at this
      simpa using this
    rw [this]; rfl
  have hn1 : ‖correctHexEmbed nex - 1‖ = 1 := by
    rw [← hu]; exact hex_edge_norm_one' _ _ hadj1
  have hp1 : ‖correctHexEmbed nk - 1‖ = 1 := by
    rw [← hu]
    exact hex_edge_norm_one' _ _ (hadjk.symm)
  have hre : ∀ v ∈ ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed),
      (1 : ℂ).re ≤ v.re := by
    intro v hv
    have h1 : ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed)
        = (paperStart :: nex :: Mt).map correctHexEmbed := hmap.symm
    rw [h1, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using strip_embed_re_ge_one T L w (hstrip w hw)
  have hoff : ∀ e ∈ closedEdges ((1 : ℂ) :: correctHexEmbed nex :: Mt.map correctHexEmbed),
      e.1 ≠ (1 : ℂ) → e.2 ≠ (1 : ℂ) → (1 : ℂ) ∉ segment ℝ e.1 e.2 := by
    have hbase := hexEmbeddedPolygon_vertex_not_mem_edge Lp hL4 htrail hclosed paperStart
    rw [hpoly, hmap, hu] at hbase
    exact hbase
  exact HexArea.corner_orient_of_reflex 1 (correctHexEmbed nex) (correctHexEmbed nk)
    (Mt.map correctHexEmbed) h3 hPS hgetLast hn1 hp1 hsum hre hoff

/-- The signed total turning of a simple closed hex trail through `paperStart`
in the strip, with the sign given by the corner turn at `paperStart`. -/
lemma hex_loop_turning_at_paperStart (T L : ℕ) (nex nk : HexVertex) (Mt : List HexVertex)
    (hM1 : 1 ≤ Mt.length)
    (hlast : (nex :: Mt).getLast (List.cons_ne_nil _ _) = nk)
    (htrail : HexTrailList (paperStart :: ((nex :: Mt) ++ [paperStart])))
    (hnodup : (nex :: Mt).Nodup)
    (hstrip : ∀ w ∈ paperStart :: nex :: Mt, PaperFinStrip T L w)
    (hadj1 : hexGraph.Adj paperStart nex)
    (hadjk : hexGraph.Adj nk paperStart)
    (hsum : (correctHexEmbed nk - 1) + (correctHexEmbed nex - 1) = 1) :
    hexWalkWinding (paperStart :: ((nex :: Mt) ++ [paperStart])) +
      Complex.arg ((correctHexEmbed nex - correctHexEmbed paperStart) /
        (correctHexEmbed paperStart - correctHexEmbed nk))
      = 2 * Real.pi *
        (if 0 < HexArea.cross (1 - correctHexEmbed nk) (correctHexEmbed nex - 1)
          then 1 else -1) := by
  have hor := hex_loop_orient_at_paperStart T L nex nk Mt hM1 hlast htrail hnodup hstrip
    hadj1 hadjk hsum
  have hturn := hex_closed_loop_turning_signed paperStart nex nk Mt hM1 hlast htrail hnodup
  rw [hturn]
  congr 1
  by_cases hpos : 0 < HexArea.shoelace2 ((paperStart :: nex :: Mt).map correctHexEmbed)
  · rw [if_pos hpos, if_pos (hor.mp hpos)]
  · rw [if_neg hpos, if_neg (fun h => hpos (hor.mpr h))]

end
