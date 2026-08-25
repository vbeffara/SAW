/-
# Orientation of a simple honeycomb polygon read off at one corner

This file is the geometric engine behind the two remaining sign inputs of the
parafermionic argument.  It contains

* `hex_closed_trail_turning_signed` — the *signed* form of the discrete
  Umlaufsatz for a simple closed hex trail: the total turning is
  `2π · sign (shoelace2 …)`;
* `HexArea.extreme_corner_orient_final` — the unconditional form of the
  classical criterion "the orientation of a simple polygon is the sign of the
  corner turn at a strictly extreme vertex";
* `HexArea.corner_orient_of_escape` — a **local** replacement of strict
  extremality: the same conclusion holds as soon as `u` lies on no other closed
  edge and the outer collar of the corner is not wound around;
* `HexArea.corner_orient_of_third_edge` — the packaged version whose only
  input is that the polygon does not wind around the points of the *third*
  honeycomb edge at `u` near `u`;
* `HexArea.corner_orient_of_reflex` — the special case of a *left-most* corner,
  where the third edge points in the direction `-1` and the escape is free.

The left-most case is used at `paperStart` (see
`RequestProject.SAWStartVertexOrientation`); the third-edge case is the form
needed at a general vertex `v` of the pair loop.
-/

import RequestProject.Imports
import RequestProject.SAWUmlaufJordanInduction
import RequestProject.SAWUmlaufPolygon
import RequestProject.SAWUmlaufExtremeOrient
import RequestProject.SAWUmlaufJordanDichotomy
import RequestProject.SAWUmlaufEmbed
import RequestProject.SAWTurningNumber
import RequestProject.SAWUmlaufPtWindHalfPlane
import RequestProject.SAWUmlaufPtWindMove
import RequestProject.SAWUmlaufWindJump
import RequestProject.SAWUmlaufSignedArea
import RequestProject.SAWUmlaufPolyBase

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## 1. The signed form of the discrete Umlaufsatz

`hex_closed_trail_turning_number` only gives the disjunction `±2π`.  The
following refinement, an immediate consequence of the unconditional planar
Umlaufsatz, pins the sign by the orientation of the embedded polygon. -/

theorem hex_closed_trail_turning_signed (L : List HexVertex)
    (hL : 4 ≤ L.length)
    (h_trail : HexTrailList L)
    (h_closed : L.head? = L.getLast?)
    (h_simple : L.tail.dropLast.Nodup) :
    hexWalkWinding L +
      Complex.arg
        ((correctHexEmbed (L.get ⟨1, by omega⟩) - correctHexEmbed (L.get ⟨0, by omega⟩)) /
          (correctHexEmbed (L.get ⟨0, by omega⟩) -
            correctHexEmbed (L.get ⟨L.length - 2, by omega⟩)))
      = 2 * Real.pi * (if 0 < HexArea.shoelace2 (hexEmbeddedPolygon L) then 1 else -1) := by
  have hlen3 : 3 ≤ (hexEmbeddedPolygon L).length := by
    rw [hexEmbeddedPolygon_length]; omega
  have hsimple' : PolygonSimple (hexEmbeddedPolygon L) :=
    hexEmbeddedPolygon_polygonSimple L hL h_trail h_closed h_simple
  have hnd' := hexEmbeddedPolygon_polyNondeg L hL h_trail h_closed h_simple
  have hum := polygon_umlaufsatz_final (hexEmbeddedPolygon L) hlen3 hsimple' hnd'
  rw [polyWind_hexEmbedded_cyclic L hL h_closed] at hum
  exact hum

/-- The loop-shaped version of `hex_closed_trail_turning_signed`, matching
`hex_closed_loop_turning`. -/
lemma hex_closed_loop_turning_signed (u nex nk : HexVertex) (Mt : List HexVertex)
    (hM1 : 1 ≤ Mt.length)
    (hlast : (nex :: Mt).getLast (List.cons_ne_nil _ _) = nk)
    (htrail : HexTrailList (u :: ((nex :: Mt) ++ [u])))
    (hnodup : (nex :: Mt).Nodup) :
    hexWalkWinding (u :: ((nex :: Mt) ++ [u])) +
      Complex.arg ((correctHexEmbed nex - correctHexEmbed u) /
        (correctHexEmbed u - correctHexEmbed nk))
      = 2 * Real.pi *
        (if 0 < HexArea.shoelace2 ((u :: nex :: Mt).map correctHexEmbed) then 1 else -1) := by
  have hlen : (u :: ((nex :: Mt) ++ [u])).length = Mt.length + 3 := by simp
  have hL4 : 4 ≤ (u :: ((nex :: Mt) ++ [u])).length := by rw [hlen]; omega
  have hcat : (u :: ((nex :: Mt) ++ [u])) = (u :: nex :: Mt) ++ [u] := rfl
  have hclosed : (u :: ((nex :: Mt) ++ [u])).head?
      = (u :: ((nex :: Mt) ++ [u])).getLast? := by
    have hg : (u :: ((nex :: Mt) ++ [u])).getLast? = some u := by
      rw [hcat, List.getLast?_concat]
    rw [hg]
    rfl
  have hsimple : (u :: ((nex :: Mt) ++ [u])).tail.dropLast.Nodup := by
    have htl : (u :: ((nex :: Mt) ++ [u])).tail = (nex :: Mt) ++ [u] := rfl
    rw [htl, List.dropLast_concat]
    exact hnodup
  have h := hex_closed_trail_turning_signed (u :: ((nex :: Mt) ++ [u])) hL4 htrail hclosed hsimple
  have e0 : (u :: ((nex :: Mt) ++ [u])).get ⟨0, by omega⟩ = u := rfl
  have e1 : (u :: ((nex :: Mt) ++ [u])).get ⟨1, by omega⟩ = nex := rfl
  have e2 : (u :: ((nex :: Mt) ++ [u])).get
      ⟨(u :: ((nex :: Mt) ++ [u])).length - 2, by rw [hlen]; omega⟩ = nk := by
    have h1 : (u :: ((nex :: Mt) ++ [u])).length - 2 = Mt.length + 1 := by rw [hlen]; omega
    simp only [List.get_eq_getElem, h1, List.getElem_cons_succ]
    have hgo : ((nex :: Mt) ++ [u])[Mt.length]'(by simp) = nk := by
      rw [List.getElem_append_left (by simp)]
      rw [← hlast, List.getLast_eq_getElem]
      congr 1
    exact hgo
  have hpoly : hexEmbeddedPolygon (u :: ((nex :: Mt) ++ [u]))
      = (u :: nex :: Mt).map correctHexEmbed := by
    rw [hexEmbeddedPolygon, hcat, List.dropLast_concat]
  simp only [e0, e1, e2, hpoly] at h
  exact h

/-! ## 2. The unconditional extreme-corner orientation criterion -/

namespace HexArea

/-- **The orientation of a simple polygon is read off at any strictly extreme
vertex**, unconditional form (the point-in-polygon dichotomy is now a theorem,
`dichBelow_all`). -/
theorem extreme_corner_orient_final (u nu pu d : ℂ) (rest : List ℂ)
    (h3 : 3 ≤ (u :: nu :: rest).length)
    (hsimple : PolygonSimple (u :: nu :: rest))
    (hpu : (u :: nu :: rest).getLast? = some pu)
    (hpos : ∀ y ∈ (u :: nu :: rest), y ≠ u → 0 < cdot d (y - u))
    (hX : cross (pu - u) (nu - u) ≠ 0) :
    (0 < shoelace2 (u :: nu :: rest) ↔ 0 < cross (u - pu) (nu - u)) :=
  extreme_corner_orient ((u :: nu :: rest).length + 1)
    (dichBelow_all ((u :: nu :: rest).length + 1)) u nu pu d rest (by omega) h3 hsimple hpu
    hpos hX

/-! ### A local replacement for strict extremality

`extreme_corner_orient` reads the orientation of a simple polygon off the corner
at a *strictly extreme* vertex.  The corner we have to treat sits at
`paperStart`, which is **not** extreme for the loop: the whole left boundary of
the strip embeds onto the line `re = 1`.

The following variant replaces the global extremality by two purely local
inputs:

* `hoff` — the vertex `u` lies on no closed edge of the polygon other than the
  two edges incident to it (in the honeycomb this is immediate from the fact
  that distinct lattice vertices are at distance at least one); and
* `hesc` — the points `u + t·(nu - u) - δ·(pu - u)`, which sit just outside the
  corner cone next to the edge `u–nu`, are not wound around by the polygon, for
  all sufficiently small `t, δ > 0`.

Both are available at `paperStart`, and the conclusion is the same. -/

/-- **Orientation at a corner with an escaping outer collar.**  A local form of
`extreme_corner_orient`: the polygon is positively oriented exactly when the
corner turn `pu → u → nu` is positive, provided `u` lies on no other closed edge
and the outer collar of the corner escapes. -/
theorem corner_orient_of_escape (u nu pu : ℂ) (rest : List ℂ)
    (h3 : 3 ≤ (u :: nu :: rest).length)
    (hsimple : PolygonSimple (u :: nu :: rest))
    (hpu : (u :: nu :: rest).getLast? = some pu)
    (hX : cross (pu - u) (nu - u) ≠ 0)
    (hoff : ∀ e ∈ closedEdges (u :: nu :: rest), e.1 ≠ u → e.2 ≠ u →
      u ∉ segment ℝ e.1 e.2)
    (hesc : ∃ η > 0, ∀ t δ : ℝ, 0 < t → 0 < δ → t + δ < η →
      ptWind (u + t • (nu - u) - δ • (pu - u)) (u :: nu :: rest) = 0) :
    (0 < shoelace2 (u :: nu :: rest) ↔ 0 < cross (u - pu) (nu - u)) := by
  classical
  obtain ⟨η, hη, hescape'⟩ := hesc
  set P : List ℂ := u :: nu :: rest with hPdef
  have hnd : P.Nodup := hsimple.1
  have hlenP : P.length = rest.length + 2 := by simp [hPdef]
  have hrest : 1 ≤ rest.length := by simp [hlenP] at h3 ⊢; omega
  have hP0 : P[0]'(by omega) = u := by simp [hPdef]
  have hP1 : P[1]'(by omega) = nu := by simp [hPdef]
  have hPlast : P[P.length - 1]'(by omega) = pu := by
    have := List.getLast?_eq_getElem? (l := P)
    rw [hpu] at this
    have h' : P[P.length - 1]? = some pu := this.symm
    exact (List.getElem?_eq_some_iff.mp h').2 ▸ rfl
  have hnuP : nu ∈ P := by simp [hPdef]
  have hpuP : pu ∈ P := hPlast ▸ List.getElem_mem _
  have hnuu : nu ≠ u := by
    intro hh
    have h01 : P[1]'(by omega) = P[0]'(by omega) := by rw [hP0, hP1, hh]
    exact absurd (hnd.getElem_inj_iff.mp h01) (by omega)
  have hpuu : pu ≠ u := by
    intro hh
    have h01 : P[P.length - 1]'(by omega) = P[0]'(by omega) := by rw [hP0, hPlast, hh]
    have := hnd.getElem_inj_iff.mp h01
    omega
  set p : ℂ := pu - u with hpdef
  set n : ℂ := nu - u with hndef
  set X : ℝ := cross p n with hXdef
  have hXne : X ≠ 0 := hX
  have hn0 : n ≠ 0 := sub_ne_zero.mpr hnuu
  have hp0 : p ≠ 0 := sub_ne_zero.mpr hpuu
  have hnnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hUX : cross (u - pu) n = -X := by
    rw [hXdef, hpdef, hndef]; simp [cross]; ring
  have hnp : cross n p = -X := by rw [hXdef]; simp [cross]; ring
  -- the closed edges of `P` not incident to `u`
  set Efar : List (ℂ × ℂ) :=
    (closedEdges P).filter (fun e => decide (e.1 ≠ u ∧ e.2 ≠ u)) with hEfar
  have hEfarmem : ∀ e ∈ Efar, e ∈ closedEdges P ∧ e.1 ≠ u ∧ e.2 ≠ u := by
    intro e he
    rw [hEfar, List.mem_filter] at he
    exact ⟨he.1, by simpa using he.2⟩
  obtain ⟨ε, hε, hclear⟩ :=
    exists_clearance Efar u (fun e he =>
      hoff e (hEfarmem e he).1 (hEfarmem e he).2.1 (hEfarmem e he).2.2)
  -- a point close to `u` and off the two lines through the corner is off every edge
  have hoffedge : ∀ w : ℂ, dist w u < ε → cross n (w - u) ≠ 0 → cross p (w - u) ≠ 0 →
      ∀ e ∈ closedEdges P, w ∉ segment ℝ e.1 e.2 := by
    intro w hwd hwn hwp e he hmem
    rcases closedEdges_incident_head P (by omega) hnd e he with hav | heq | heq
    · rw [hP0] at hav
      refine hclear w hwd e ?_ hmem
      rw [hEfar, List.mem_filter]
      exact ⟨he, by simpa using hav⟩
    · rw [heq] at hmem
      simp only [hP0, hP1] at hmem
      obtain ⟨a, b, ha, hb, hab, heq2⟩ := hmem
      apply hwn
      have hwu : w - u = b • n := by
        rw [← heq2, affine_sub a b hab u nu u, hndef]; simp
      rw [hwu]
      have : cross n (b • n) = b * cross n n := by
        simpa using cross_comb_right (0 : ℝ) b n n n
      rw [this, cross_eq_zero_self, mul_zero]
    · rw [heq] at hmem
      simp only [hP0, hPlast] at hmem
      obtain ⟨a, b, ha, hb, hab, heq2⟩ := hmem
      apply hwp
      have hwu : w - u = a • p := by
        rw [← heq2, affine_sub a b hab pu u u, hpdef]; simp
      rw [hwu]
      have : cross p (a • p) = a * cross p p := by
        simpa using cross_comb_right (0 : ℝ) a p p p
      rw [this, cross_eq_zero_self, mul_zero]
  -- the same, for the edges not *starting* at `u` (used for the base point `m`)
  have hoffT : ∀ w : ℂ, dist w u < ε → cross p (w - u) ≠ 0 →
      ∀ e ∈ closedEdges P, e.1 ≠ u → w ∉ segment ℝ e.1 e.2 := by
    intro w hwd hwp e he h1 hmem
    rcases closedEdges_incident_head P (by omega) hnd e he with hav | heq | heq
    · rw [hP0] at hav
      refine hclear w hwd e ?_ hmem
      rw [hEfar, List.mem_filter]
      exact ⟨he, by simpa using hav⟩
    · rw [heq] at h1; simp only [hP0] at h1; exact h1 rfl
    · rw [heq] at hmem
      simp only [hP0, hPlast] at hmem
      obtain ⟨a, b, ha, hb, hab, heq2⟩ := hmem
      apply hwp
      have hwu : w - u = a • p := by
        rw [← heq2, affine_sub a b hab pu u u, hpdef]; simp
      rw [hwu]
      have : cross p (a • p) = a * cross p p := by
        simpa using cross_comb_right (0 : ℝ) a p p p
      rw [this, cross_eq_zero_self, mul_zero]
  -- the base point on the edge `u–nu`
  set t : ℝ := min (min (η / 4) (1 / 2)) (ε / (4 * ‖n‖)) with htdef
  have ht0 : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have htη : t ≤ η / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have htn : t * ‖n‖ ≤ ε / 4 := by
    have hle : t ≤ ε / (4 * ‖n‖) := min_le_right _ _
    have hstep : t * ‖n‖ ≤ (ε / (4 * ‖n‖)) * ‖n‖ := by nlinarith
    have hq : (ε / (4 * ‖n‖)) * ‖n‖ = ε / 4 := by field_simp
    linarith [hq ▸ hstep]
  set m : ℂ := u + t • n with hmdef
  have hmu : m - u = t • n := by rw [hmdef]; abel
  have hmdist : dist m u < ε := by
    rw [dist_eq_norm, hmu, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    linarith
  have hcpm : cross p (m - u) = t * X := by
    rw [hmu]
    have : cross p (t • n) = t * cross p n := by
      simpa using cross_comb_right (0 : ℝ) t n n p
    rw [this, ← hXdef]
  have hcpmne : cross p (m - u) ≠ 0 := by
    rw [hcpm]; exact mul_ne_zero (ne_of_gt ht0) hXne
  have hmoff : ∀ e ∈ closedEdges P, e.1 ≠ u → m ∉ segment ℝ e.1 e.2 :=
    fun e he h1 => hoffT m hmdist hcpmne e he h1
  set Tl : List (ℂ × ℂ) := (nu :: rest).zip (rest ++ [u]) with hTdef
  have hCE : closedEdges P = (u, nu) :: Tl := closedEdges_cons_cons u nu rest
  have hunotin : u ∉ nu :: rest := by
    have hnd' := hnd
    rw [hPdef, List.nodup_cons] at hnd'
    exact hnd'.1
  have hT1 : ∀ e ∈ Tl, e.1 ≠ u := by
    intro e he hcon
    have h1 := (List.of_mem_zip he).1
    rw [hcon] at h1
    exact hunotin h1
  have hTsub : ∀ e ∈ Tl, e ∈ closedEdges P := by
    intro e he; rw [hCE]; exact List.mem_cons_of_mem _ he
  have hpathT : ∀ e ∈ Tl, m ∉ segment ℝ e.1 e.2 :=
    fun e he => hmoff e (hTsub e he) (hT1 e he)
  have hjlist : (nu :: (rest ++ [u])).zip ((nu :: (rest ++ [u])).drop 1) = Tl := by
    rw [List.drop_one, List.tail_cons]
    have hcons : nu :: (rest ++ [u]) = (nu :: rest) ++ [u] := by simp
    rw [hcons, zip_append_singleton_left (nu :: rest) u (rest ++ [u]) (by simp)]
  have hpath : ∀ pr ∈ (nu :: (rest ++ [u])).zip ((nu :: (rest ++ [u])).drop 1),
      m ∉ segment ℝ pr.1 pr.2 := by rw [hjlist]; exact hpathT
  have hmopen : m ∈ openSegment ℝ u nu := by
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    rw [hmdef, hndef]; module
  obtain ⟨δ₀, hδ₀, hjump⟩ := ptWind_jump_edge u nu rest m (Ne.symm hnuu) hmopen hpath
  -- the collar radius
  set δ : ℝ := min (min (η / 4) (ε / (4 * ‖p‖))) (δ₀ / (2 * ‖p‖)) with hδdef
  have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by positivity)) (by positivity)
  have hδη : δ ≤ η / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδp : δ * ‖p‖ ≤ ε / 4 := by
    have hle : δ ≤ ε / (4 * ‖p‖) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hstep : δ * ‖p‖ ≤ (ε / (4 * ‖p‖)) * ‖p‖ := by nlinarith
    have hq : (ε / (4 * ‖p‖)) * ‖p‖ = ε / 4 := by field_simp
    linarith [hq ▸ hstep]
  have hδd : δ * ‖p‖ < δ₀ := by
    have hle : δ ≤ δ₀ / (2 * ‖p‖) := min_le_right _ _
    have hstep : δ * ‖p‖ ≤ (δ₀ / (2 * ‖p‖)) * ‖p‖ := by nlinarith
    have hq : (δ₀ / (2 * ‖p‖)) * ‖p‖ = δ₀ / 2 := by field_simp
    have : δ * ‖p‖ ≤ δ₀ / 2 := by linarith [hq ▸ hstep]
    linarith
  set win : ℂ := m + δ • p with hwindef
  set wout : ℂ := m - δ • p with hwoutdef
  have hwinu : win - u = t • n + δ • p := by rw [hwindef, hmdef]; abel
  have hwoutu : wout - u = t • n + (-δ) • p := by rw [hwoutdef, hmdef, neg_smul]; abel
  have hwinm : win - m = δ • p := by rw [hwindef]; abel
  have hwoutm : wout - m = (-δ) • p := by rw [hwoutdef, neg_smul]; abel
  have hdin : dist win m < δ₀ := by
    rw [dist_eq_norm, hwinm, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]; exact hδd
  have hdout : dist wout m < δ₀ := by
    rw [dist_eq_norm, hwoutm, norm_smul, Real.norm_eq_abs,
      abs_of_neg (neg_neg_iff_pos.mpr hδpos), neg_neg]
    exact hδd
  have hdistu : ∀ c : ℝ, |c| = δ → dist (m + c • p) u < ε := by
    intro c hc
    have : m + c • p - u = t • n + c • p := by rw [hmdef]; abel
    rw [dist_eq_norm, this]
    calc ‖t • n + c • p‖ ≤ ‖t • n‖ + ‖c • p‖ := norm_add_le _ _
      _ = t * ‖n‖ + δ * ‖p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, hc]
      _ ≤ ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith
  have hdinu : dist win u < ε := by
    have : win = m + δ • p := rfl
    rw [this]; exact hdistu δ (abs_of_pos hδpos)
  have hdoutu : dist wout u < ε := by
    have : wout = m + (-δ) • p := by rw [hwoutdef, neg_smul]; abel
    rw [this]
    exact hdistu (-δ) (by rw [abs_of_neg (neg_neg_iff_pos.mpr hδpos), neg_neg])
  have hcin : cross n (win - u) = -δ * X := by
    rw [hwinu, cross_comb_right, cross_eq_zero_self, hnp]; ring
  have hcout : cross n (wout - u) = δ * X := by
    rw [hwoutu, cross_comb_right, cross_eq_zero_self, hnp]; ring
  have hcpin : cross p (win - u) = t * X := by
    rw [hwinu, cross_comb_right, cross_eq_zero_self, ← hXdef]; ring
  have hcpout : cross p (wout - u) = t * X := by
    rw [hwoutu, cross_comb_right, cross_eq_zero_self, ← hXdef]; ring
  have hcinne : cross n (win - u) ≠ 0 := by
    rw [hcin]; exact mul_ne_zero (by simpa using ne_of_gt hδpos) hXne
  have hcoutne : cross n (wout - u) ≠ 0 := by
    rw [hcout]; exact mul_ne_zero (ne_of_gt hδpos) hXne
  have hcpinne : cross p (win - u) ≠ 0 := by
    rw [hcpin]; exact mul_ne_zero (ne_of_gt ht0) hXne
  have hcpoutne : cross p (wout - u) ≠ 0 := by
    rw [hcpout]; exact mul_ne_zero (ne_of_gt ht0) hXne
  have hwinoff : ∀ e ∈ closedEdges P, win ∉ segment ℝ e.1 e.2 :=
    hoffedge win hdinu hcinne hcpinne
  have hwoutoff : ∀ e ∈ closedEdges P, wout ∉ segment ℝ e.1 e.2 :=
    hoffedge wout hdoutu hcoutne hcpoutne
  -- no vertex of `P` is one of the collar points
  have hvertoff : ∀ w : ℂ, (∀ e ∈ closedEdges P, w ∉ segment ℝ e.1 e.2) →
      ∀ v ∈ P, v ≠ w := by
    intro w hw v hv hvw
    obtain ⟨e, he, he1⟩ := exists_closedEdge_fst P v hv
    exact hw e he (by rw [← hvw, ← he1]; exact left_mem_segment ℝ e.1 e.2)
  have hvwin : ∀ v ∈ P, v ≠ win := hvertoff win hwinoff
  have hvwout : ∀ v ∈ P, v ≠ wout := hvertoff wout hwoutoff
  -- the escape
  have hescape : ptWind wout P = 0 := by
    have hw : wout = u + t • n - δ • p := by rw [hwoutdef, hmdef]
    rw [hw]
    exact hescape' t δ ht0 hδpos (by linarith)
  -- the dichotomy at the inner collar point
  have hdich : PolyDichotomy P := polygon_ptWind_dichotomy_final P h3 hsimple
  have hdichwin := hdich win (by
    intro e he
    rw [cycleEdges_eq_closedEdges] at he
    exact hwinoff e he)
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hXne with hXneg | hXpos
  · have hj := hjump win wout hdin hdout hvwin hvwout
      (by rw [hcin]; exact mul_pos_of_neg_of_neg (by linarith) hXneg)
      (by rw [hcout]; exact mul_neg_of_pos_of_neg hδpos hXneg)
    rw [hescape, sub_zero] at hj
    have hpos' : (0:ℝ) < shoelace2 P := by
      rcases hdichwin with h0 | h0
      · exfalso; rw [h0] at hj; linarith
      · rw [hj] at h0
        by_contra hcon
        rw [if_neg hcon] at h0
        linarith
    rw [hUX]
    exact ⟨fun _ => by linarith, fun _ => hpos'⟩
  · have hj := hjump wout win hdout hdin hvwout hvwin
      (by rw [hcout]; exact mul_pos hδpos hXpos)
      (by rw [hcin]; exact mul_neg_of_neg_of_pos (by linarith) hXpos)
    rw [hescape, zero_sub] at hj
    have hwin2 : ptWind win P = -(2 * Real.pi) := by linarith
    have hneg : ¬ ((0:ℝ) < shoelace2 P) := by
      intro hcon
      rcases hdichwin with h0 | h0
      · rw [h0] at hwin2; linarith
      · rw [if_pos hcon] at h0; rw [h0] at hwin2; linarith
    rw [hUX]
    exact ⟨fun hcon => absurd hcon hneg, fun hcon => by linarith⟩

end HexArea

/-! ## 3. Honeycomb inputs: lattice vertices are one apart

The hypothesis `hoff` of `HexArea.corner_orient_of_escape` is, for a honeycomb
polygon, a consequence of the fact that two distinct lattice vertices embed at
distance at least `1`, while an edge has length exactly `1`. -/

/-- The integer core of the minimal-distance estimate. -/
lemma hex_lattice_int_bound (S D C : ℤ) (hC : C = 0 ∨ C = 1 ∨ C = -1)
    (hpar : S % 2 = D % 2) (hne : ¬(S = 0 ∧ D = 0 ∧ C = 0)) :
    4 ≤ (2 * C - 3 * S) ^ 2 + 3 * D ^ 2 := by
  have hDcases : D = 0 ∨ D = 1 ∨ D = -1 ∨ 2 ≤ D ∨ D ≤ -2 := by omega
  rcases hDcases with rfl | rfl | rfl | hd | hd
  · -- `D = 0`, so `S` is even
    rcases eq_or_ne S 0 with rfl | hS
    · have hC0 : C ≠ 0 := fun h => hne ⟨rfl, rfl, h⟩
      rcases hC with h | h | h
      · exact absurd h hC0
      · subst h; norm_num
      · subst h; norm_num
    · have hS2 : 4 ≤ 2 * C - 3 * S ∨ 2 * C - 3 * S ≤ -4 := by
        rcases hC with h | h | h <;> subst h <;> omega
      rcases hS2 with h | h <;> nlinarith
  · -- `D = 1`, so `S` is odd and `2C - 3S` is odd
    have hS1 : 1 ≤ 2 * C - 3 * S ∨ 2 * C - 3 * S ≤ -1 := by
      rcases hC with h | h | h <;> subst h <;> omega
    rcases hS1 with h | h <;> nlinarith
  · have hS1 : 1 ≤ 2 * C - 3 * S ∨ 2 * C - 3 * S ≤ -1 := by
      rcases hC with h | h | h <;> subst h <;> omega
    rcases hS1 with h | h <;> nlinarith
  · nlinarith [sq_nonneg (2 * C - 3 * S)]
  · nlinarith [sq_nonneg (2 * C - 3 * S)]

/-- **Distinct honeycomb vertices embed at distance at least one.** -/
lemma hex_embed_dist_ge_one (a b : HexVertex) (hab : a ≠ b) :
    1 ≤ ‖correctHexEmbed a - correctHexEmbed b‖ := by
  obtain ⟨x₁, y₁, c₁⟩ := a
  obtain ⟨x₂, y₂, c₂⟩ := b
  set S : ℤ := (x₁ + y₁) - (x₂ + y₂) with hS
  set D : ℤ := (x₁ - y₁) - (x₂ - y₂) with hD
  set C : ℤ := (if c₁ then 1 else 0) - (if c₂ then 1 else 0) with hC
  have hCcases : C = 0 ∨ C = 1 ∨ C = -1 := by
    rw [hC]; cases c₁ <;> cases c₂ <;> norm_num
  have hpar : S % 2 = D % 2 := by rw [hS, hD]; omega
  have hne : ¬(S = 0 ∧ D = 0 ∧ C = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hab
    have hx : x₁ = x₂ := by rw [hS] at h1; rw [hD] at h2; omega
    have hy : y₁ = y₂ := by rw [hS] at h1; rw [hD] at h2; omega
    have hc : c₁ = c₂ := by
      rw [hC] at h3; cases c₁ <;> cases c₂ <;> simp_all
    simp [hx, hy, hc]
  have hint := hex_lattice_int_bound S D C hCcases hpar hne
  have hintR : (4:ℝ) ≤ (2 * (C:ℝ) - 3 * (S:ℝ)) ^ 2 + 3 * (D:ℝ) ^ 2 := by
    have : ((4:ℤ):ℝ) ≤ (((2 * C - 3 * S) ^ 2 + 3 * D ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at this
    linarith
  set z : ℂ := correctHexEmbed (x₁, y₁, c₁) - correctHexEmbed (x₂, y₂, c₂) with hz
  have hre : z.re = (C : ℝ) - 3 * (S : ℝ) / 2 := by
    rw [hz, hC, hS]
    cases c₁ <;> cases c₂ <;> simp [correctHexEmbed] <;> ring
  have him : z.im = (D : ℝ) * Real.sqrt 3 / 2 := by
    rw [hz, hD]
    cases c₁ <;> cases c₂ <;> simp [correctHexEmbed] <;> ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : (1:ℝ) ≤ Complex.normSq z := by
    rw [Complex.normSq_apply, hre, him]
    nlinarith [hintR, h3]
  have := Complex.normSq_eq_norm_sq z
  nlinarith [norm_nonneg z, hnsq]

/-- A honeycomb vertex lies on no embedded lattice edge except the ones it is an
endpoint of. -/
lemma hex_vertex_not_mem_edge (u a b : HexVertex) (hab : hexGraph.Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) :
    correctHexEmbed u ∉ segment ℝ (correctHexEmbed a) (correctHexEmbed b) := by
  rintro ⟨s, t, hs, ht, hst, heq⟩
  have hlen : ‖correctHexEmbed b - correctHexEmbed a‖ = 1 := hex_edge_norm_one' a b hab
  have h1 : correctHexEmbed u - correctHexEmbed a
      = t • (correctHexEmbed b - correctHexEmbed a) := by
    rw [← heq, show s = 1 - t by linarith]
    module
  have h2 : correctHexEmbed u - correctHexEmbed b
      = s • (correctHexEmbed a - correctHexEmbed b) := by
    rw [← heq, show t = 1 - s by linarith]
    module
  have hlen' : ‖correctHexEmbed a - correctHexEmbed b‖ = 1 := by
    rw [show correctHexEmbed a - correctHexEmbed b
        = -(correctHexEmbed b - correctHexEmbed a) by ring, norm_neg, hlen]
  have hna : 1 ≤ ‖correctHexEmbed u - correctHexEmbed a‖ :=
    hex_embed_dist_ge_one u a hua
  have hnb : 1 ≤ ‖correctHexEmbed u - correctHexEmbed b‖ :=
    hex_embed_dist_ge_one u b hub
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hlen] at hna
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hlen'] at hnb
  linarith

/-- Every closed edge of an embedded honeycomb polygon is an embedded lattice
edge. -/
lemma hexEmbeddedPolygon_closedEdge_adj (L : List HexVertex) (hL : 4 ≤ L.length)
    (h_trail : HexTrailList L) (h_closed : L.head? = L.getLast?) :
    ∀ e ∈ closedEdges (hexEmbeddedPolygon L),
      ∃ a b : HexVertex, hexGraph.Adj a b ∧
        e = (correctHexEmbed a, correctHexEmbed b) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := (HexArea.mem_closedEdges_iff_getElem _ e).mp he
  have hlenV : (hexEmbeddedPolygon L).length = L.length - 1 := hexEmbeddedPolygon_length L
  have hi' : i < L.length - 1 := by rw [hlenV] at hi; exact hi
  have hget : ∀ k, ∀ hk : k < (hexEmbeddedPolygon L).length,
      (hexEmbeddedPolygon L)[k]'hk = correctHexEmbed (L[k]'(by rw [hlenV] at hk; omega)) := by
    intro k hk
    have hk' : k < (L.dropLast.map correctHexEmbed).length := hk
    show (L.dropLast.map correctHexEmbed)[k]'hk' = _
    rw [List.getElem_map, List.getElem_dropLast]
  set j : ℕ := (i + 1) % (hexEmbeddedPolygon L).length with hj
  have hjlt : j < (hexEmbeddedPolygon L).length := Nat.mod_lt _ (by omega)
  refine ⟨L[i]'(by omega), L[j]'(by rw [hlenV] at hjlt; omega), ?_, ?_⟩
  · by_cases hcase : i + 1 < L.length - 1
    · have hjv : j = i + 1 := by
        rw [hj, hlenV]; exact Nat.mod_eq_of_lt (by omega)
      have := hexTrailList_adj_get L h_trail (by omega) i (by omega)
      simp only [List.get_eq_getElem] at this
      simpa [hjv] using this
    · have hie : i = L.length - 2 := by omega
      have hjv : j = 0 := by
        rw [hj, hlenV, hie]
        have : L.length - 2 + 1 = L.length - 1 := by omega
        rw [this, Nat.mod_self]
      have := (hex_closure_adj L hL h_trail h_closed).1
      simp only [List.get_eq_getElem] at this
      simpa [hie, hjv] using this
  · rw [hget i hi, hget j hjlt]

/-- The `hoff` hypothesis of `HexArea.corner_orient_of_escape` for an embedded
honeycomb polygon. -/
lemma hexEmbeddedPolygon_vertex_not_mem_edge (L : List HexVertex) (hL : 4 ≤ L.length)
    (h_trail : HexTrailList L) (h_closed : L.head? = L.getLast?) (u : HexVertex) :
    ∀ e ∈ closedEdges (hexEmbeddedPolygon L),
      e.1 ≠ correctHexEmbed u → e.2 ≠ correctHexEmbed u →
      correctHexEmbed u ∉ segment ℝ e.1 e.2 := by
  intro e he h1 h2
  obtain ⟨a, b, hadj, rfl⟩ := hexEmbeddedPolygon_closedEdge_adj L hL h_trail h_closed e he
  exact hex_vertex_not_mem_edge u a b hadj
    (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))

namespace HexArea

/-! ## 4. The escape through the reflex sector

At a honeycomb corner the third edge direction is `-(n + p)`.  If the polygon
lies in the closed half plane `re ≥ u.re`, the ray from `u` along that third
direction leaves the half plane immediately, so the whole reflex sector near `u`
escapes: this gives the `hesc` hypothesis of
`HexArea.corner_orient_of_escape`. -/

/-- Two unit vectors summing to `1` are never parallel. -/
lemma cross_ne_zero_of_unit_sum (n p : ℂ) (hn1 : ‖n‖ = 1) (hp1 : ‖p‖ = 1)
    (hnp : p + n = 1) : cross p n ≠ 0 := by
  have hp1' : p = 1 - n := by rw [← hnp]; ring
  have hXn : cross p n = n.im := by
    rw [hp1']
    simp [cross]
    ring
  rw [hXn]
  intro h
  have hnsq : Complex.normSq n = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn1]; ring
  have hpsq : Complex.normSq p = 1 := by
    rw [Complex.normSq_eq_norm_sq, hp1]; ring
  rw [Complex.normSq_apply] at hnsq hpsq
  have hpre : p.re = 1 - n.re := by rw [hp1']; simp
  have hpim : p.im = -n.im := by rw [hp1']; simp
  rw [hpre, hpim, h] at hpsq
  rw [h] at hnsq
  nlinarith [hnsq, hpsq]

/-- **The outer collar of a honeycomb corner escapes, general form.**  `n` and
`p` are the two unit corner directions, points near `u` on the far side of the
corner cone lie on no closed edge, and the polygon does not wind around the
point `u - ρ·p - ρ·n` on the third edge (`ρ = t + δ`).  Then it does not wind
around the outer collar point `u + t·n - δ·p` either. -/
lemma ptWind_escape_of_reflex_gen (P : List ℂ) (u n p : ℂ) (ε : ℝ)
    (hn1 : ‖n‖ = 1) (hp1 : ‖p‖ = 1) (hX : HexArea.cross p n ≠ 0)
    (hclear : ∀ w : ℂ, dist w u < ε →
        0 < HexArea.cross n (w - u) * HexArea.cross p n →
        ∀ e ∈ closedEdges P, w ∉ segment ℝ e.1 e.2)
    (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (hsmall : t + δ < ε / 4)
    (hzero : ptWind (u - (t + δ) • p - (t + δ) • n) P = 0) :
    ptWind (u + t • n - δ • p) P = 0 := by
  set X : ℝ := HexArea.cross p n with hXdef
  have hXne : X ≠ 0 := by rw [hXdef]; exact hX
  set ρ : ℝ := t + δ with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  set wout : ℂ := u + t • n - δ • p with hwout
  set z : ℂ := u - ρ • p - ρ • n with hzdef
  have hzu : z - u = (-ρ) • p + (-ρ) • n := by rw [hzdef]; module
  have hwoutu : wout - u = (-δ) • p + t • n := by rw [hwout]; module
  have hzwind : ptWind z P = 0 := hzero
  rw [← hzwind]
  refine ptWind_eq_of_segment_avoids P wout z ?_
  intro e he
  rw [Set.disjoint_left]
  intro w hw
  obtain ⟨s₁, s₂, hs₁, hs₂, hs, hweq⟩ := hw
  have hwu : w - u = s₁ • (wout - u) + s₂ • (z - u) := by
    rw [← hweq, HexArea.affine_sub s₁ s₂ hs]
  have hcn : HexArea.cross n (wout - u) = δ * X := by
    rw [hwoutu, HexArea.cross_comb_right, HexArea.cross_eq_zero_self]
    have : HexArea.cross n p = -X := by rw [hXdef]; simp [HexArea.cross]; ring
    rw [this]; ring
  have hcz : HexArea.cross n (z - u) = ρ * X := by
    rw [hzu, HexArea.cross_comb_right, HexArea.cross_eq_zero_self]
    have : HexArea.cross n p = -X := by rw [hXdef]; simp [HexArea.cross]; ring
    rw [this]; ring
  have hcw : HexArea.cross n (w - u) = (s₁ * δ + s₂ * ρ) * X := by
    rw [hwu, HexArea.cross_comb_right, hcn, hcz]; ring
  have hXsq : 0 < (s₁ * δ + s₂ * ρ) := by nlinarith
  have hpos : 0 < HexArea.cross n (w - u) * X := by
    rw [hcw]
    have hX2 : 0 < X * X := by
      rcases lt_or_gt_of_ne hXne with h | h
      · nlinarith
      · nlinarith
    nlinarith [mul_pos hXsq hX2]
  have hdist : dist w u < ε := by
    have hnw : ‖wout - u‖ ≤ 2 * ρ := by
      rw [hwoutu]
      calc ‖(-δ) • p + t • n‖ ≤ ‖(-δ) • p‖ + ‖t • n‖ := norm_add_le _ _
        _ = δ + t := by
            rw [norm_smul, norm_smul, hp1, hn1, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_neg (neg_neg_iff_pos.mpr hδ), abs_of_pos ht]; ring
        _ ≤ 2 * ρ := by rw [hρ]; linarith
    have hnz : ‖z - u‖ ≤ 2 * ρ := by
      rw [hzu]
      calc ‖(-ρ) • p + (-ρ) • n‖ ≤ ‖(-ρ) • p‖ + ‖(-ρ) • n‖ := norm_add_le _ _
        _ = 2 * ρ := by
            rw [norm_smul, norm_smul, hp1, hn1, Real.norm_eq_abs,
              abs_of_neg (neg_neg_iff_pos.mpr hρ0)]; ring
    rw [dist_eq_norm, hwu]
    calc ‖s₁ • (wout - u) + s₂ • (z - u)‖ ≤ ‖s₁ • (wout - u)‖ + ‖s₂ • (z - u)‖ :=
          norm_add_le _ _
      _ = s₁ * ‖wout - u‖ + s₂ * ‖z - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hs₁, abs_of_nonneg hs₂]
      _ ≤ s₁ * (2 * ρ) + s₂ * (2 * ρ) := by nlinarith
      _ = 2 * ρ := by nlinarith
      _ < ε := by rw [hρ]; linarith
  rw [cycleEdges_eq_closedEdges] at he
  exact hclear w hdist hpos e he


/-- **The outer collar of a left-most honeycomb corner escapes.**  `n` and `p`
are the two unit corner directions with `p + n = 1` (so the third direction at
the corner is `-1`), the polygon lies in `re ≥ u.re`, and points near `u` on the
far side of the corner cone lie on no closed edge.  Then the polygon does not
wind around the outer collar point `u + t·n - δ·p`. -/
lemma ptWind_escape_of_reflex (P : List ℂ) (u n p : ℂ) (ε : ℝ)
    (hn1 : ‖n‖ = 1) (hp1 : ‖p‖ = 1) (hnp : p + n = 1)
    (hre : ∀ v ∈ P, u.re ≤ v.re)
    (hclear : ∀ w : ℂ, dist w u < ε →
        0 < HexArea.cross n (w - u) * HexArea.cross p n →
        ∀ e ∈ closedEdges P, w ∉ segment ℝ e.1 e.2)
    (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (hsmall : t + δ < ε / 4) :
    ptWind (u + t • n - δ • p) P = 0 := by
  refine ptWind_escape_of_reflex_gen P u n p ε hn1 hp1
    (cross_ne_zero_of_unit_sum n p hn1 hp1 hnp) hclear t δ ht hδ hsmall ?_
  refine ptWind_eq_zero_of_halfplane _ 1 P ?_
  intro v hv
  have hv' := hre v hv
  have hzre : (u - (t + δ) • p - (t + δ) • n).re = u.re - (t + δ) := by
    have h1 : u - (t + δ) • p - (t + δ) • n = u - ((t + δ : ℝ) : ℂ) * (p + n) := by
      push_cast [Complex.real_smul]; ring
    rw [h1, hnp]
    simp
  simp only [mul_one, Complex.sub_re, hzre]
  linarith

/-! ## 5. The orientation criterion at a left-most honeycomb corner

Combining `corner_orient_of_escape` with `ptWind_escape_of_reflex` gives the
form we actually use: at a corner `pu → u → nu` of a simple polygon whose two
corner directions are unit vectors summing to `1` (so the third honeycomb
direction at `u` is `-1`), with the whole polygon in the half plane
`re ≥ u.re`, the orientation is the sign of the corner turn. -/

/-- **Orientation read off at a corner whose third edge escapes.**  No strict
extremality is needed; the input is that the polygon does not wind around the
points of the third edge at `u` near `u`. -/
theorem corner_orient_of_third_edge (u nu pu : ℂ) (rest : List ℂ)
    (h3 : 3 ≤ (u :: nu :: rest).length)
    (hsimple : PolygonSimple (u :: nu :: rest))
    (hpu : (u :: nu :: rest).getLast? = some pu)
    (hn1 : ‖nu - u‖ = 1) (hp1 : ‖pu - u‖ = 1)
    (hX : cross (pu - u) (nu - u) ≠ 0)
    (hoff : ∀ e ∈ closedEdges (u :: nu :: rest), e.1 ≠ u → e.2 ≠ u →
      u ∉ segment ℝ e.1 e.2)
    (hzero : ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ρ < η →
      ptWind (u - ρ • (pu - u) - ρ • (nu - u)) (u :: nu :: rest) = 0) :
    (0 < shoelace2 (u :: nu :: rest) ↔ 0 < cross (u - pu) (nu - u)) := by
  classical
  set P : List ℂ := u :: nu :: rest with hPdef
  set n : ℂ := nu - u with hndef
  set p : ℂ := pu - u with hpdef
  set X : ℝ := cross p n with hXdef
  have hXne : X ≠ 0 := by rw [hXdef]; exact hX
  have hnd : P.Nodup := hsimple.1
  have hlenP : P.length = rest.length + 2 := by simp [hPdef]
  have hrest : 1 ≤ rest.length := by simp [hlenP] at h3 ⊢; omega
  have hP0 : P[0]'(by omega) = u := by simp [hPdef]
  have hP1 : P[1]'(by omega) = nu := by simp [hPdef]
  have hPlast : P[P.length - 1]'(by omega) = pu := by
    have := List.getLast?_eq_getElem? (l := P)
    rw [hpu] at this
    have h' : P[P.length - 1]? = some pu := this.symm
    exact (List.getElem?_eq_some_iff.mp h').2 ▸ rfl
  have hnpc : cross n p = -X := by rw [hXdef]; simp [cross]; ring
  set Efar : List (ℂ × ℂ) :=
    (closedEdges P).filter (fun e => decide (e.1 ≠ u ∧ e.2 ≠ u)) with hEfar
  have hEfarmem : ∀ e ∈ Efar, e ∈ closedEdges P ∧ e.1 ≠ u ∧ e.2 ≠ u := by
    intro e he
    rw [hEfar, List.mem_filter] at he
    exact ⟨he.1, by simpa using he.2⟩
  obtain ⟨ε, hε, hclear0⟩ :=
    exists_clearance Efar u (fun e he =>
      hoff e (hEfarmem e he).1 (hEfarmem e he).2.1 (hEfarmem e he).2.2)
  have hclear : ∀ w : ℂ, dist w u < ε → 0 < cross n (w - u) * X →
      ∀ e ∈ closedEdges P, w ∉ segment ℝ e.1 e.2 := by
    intro w hwd hwpos e he hmem
    rcases closedEdges_incident_head P (by omega) hnd e he with hav | heq | heq
    · rw [hP0] at hav
      refine hclear0 w hwd e ?_ hmem
      rw [hEfar, List.mem_filter]
      exact ⟨he, by simpa using hav⟩
    · rw [heq] at hmem
      simp only [hP0, hP1] at hmem
      obtain ⟨a, b, ha, hb, hab, heq2⟩ := hmem
      have hwu : w - u = b • n := by
        rw [← heq2, affine_sub a b hab u nu u, hndef]; simp
      have hz : cross n (w - u) = 0 := by
        rw [hwu]
        have : cross n (b • n) = b * cross n n := by
          simpa using cross_comb_right (0 : ℝ) b n n n
        rw [this, cross_eq_zero_self, mul_zero]
      rw [hz] at hwpos; simp at hwpos
    · rw [heq] at hmem
      simp only [hP0, hPlast] at hmem
      obtain ⟨a, b, ha, hb, hab, heq2⟩ := hmem
      have hwu : w - u = a • p := by
        rw [← heq2, affine_sub a b hab pu u u, hpdef]; simp
      have hz : cross n (w - u) = a * (-X) := by
        rw [hwu]
        have : cross n (a • p) = a * cross n p := by
          simpa using cross_comb_right (0 : ℝ) a p p n
        rw [this, hnpc]
      rw [hz] at hwpos
      nlinarith [hwpos, ha, sq_nonneg X, mul_self_nonneg X]
  obtain ⟨η, hη, hz⟩ := hzero
  refine corner_orient_of_escape u nu pu rest h3 hsimple hpu hXne hoff
    ⟨min (ε / 4) η, lt_min (by positivity) hη, ?_⟩
  intro t δ ht hδ hsum
  exact ptWind_escape_of_reflex_gen P u n p ε hn1 hp1 hXne hclear t δ ht hδ
    (lt_of_lt_of_le hsum (min_le_left _ _))
    (hz (t + δ) (by linarith) (lt_of_lt_of_le hsum (min_le_right _ _)))


/-- **Orientation read off at a left-most honeycomb corner.**  No strict
extremality is needed: the polygon may have many other vertices on the line
`re = u.re`. -/
theorem corner_orient_of_reflex (u nu pu : ℂ) (rest : List ℂ)
    (h3 : 3 ≤ (u :: nu :: rest).length)
    (hsimple : PolygonSimple (u :: nu :: rest))
    (hpu : (u :: nu :: rest).getLast? = some pu)
    (hn1 : ‖nu - u‖ = 1) (hp1 : ‖pu - u‖ = 1)
    (hnp : (pu - u) + (nu - u) = 1)
    (hre : ∀ v ∈ (u :: nu :: rest), u.re ≤ v.re)
    (hoff : ∀ e ∈ closedEdges (u :: nu :: rest), e.1 ≠ u → e.2 ≠ u →
      u ∉ segment ℝ e.1 e.2) :
    (0 < shoelace2 (u :: nu :: rest) ↔ 0 < cross (u - pu) (nu - u)) := by
  refine corner_orient_of_third_edge u nu pu rest h3 hsimple hpu hn1 hp1
    (cross_ne_zero_of_unit_sum _ _ hn1 hp1 hnp) hoff ⟨1, one_pos, ?_⟩
  intro rho hrho _
  refine ptWind_eq_zero_of_halfplane _ 1 _ ?_
  intro v hv
  have hv' := hre v hv
  have hzre : (u - rho • (pu - u) - rho • (nu - u)).re = u.re - rho := by
    have h1 : u - rho • (pu - u) - rho • (nu - u)
        = u - ((rho : ℝ) : ℂ) * ((pu - u) + (nu - u)) := by
      push_cast [Complex.real_smul]; ring
    rw [h1, hnp]
    simp
  simp only [mul_one, Complex.sub_re, hzre]
  linarith

end HexArea

end
