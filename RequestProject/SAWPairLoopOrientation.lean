/-
# Orientation of the pair loop: the corner at `v` is convex

This file finishes the geometric route to `pair_winding_relation`.  It sits
between `RequestProject.SAWPairLoopWinding` (which builds the loop, proves it is
a simple closed hex trail and applies the Umlaufsatz to it) and
`RequestProject.SAWPairCancellation` (which consumes `pair_winding_relation`).

## What is missing and why

`pair_loop_umlauf` gives `W(loop) + τ_corner = ±2π`; the local angle
bookkeeping gives `τ_corner = ±π/3`.  The assembly of Lemma 1 needs the *sign*
to be matched, i.e. `W(loop) + τ_corner = 6 · τ_corner`, equivalently
`W(loop) = 5 · τ_corner`.  Geometrically this says that the corner of the loop
at `v` is **convex** for the loop's own orientation.

The argument:

1. At a honeycomb vertex the three edge directions are `120°` apart, so the two
   loop edges at `v` span a `120°` sector on one side and a `240°` sector on the
   other, and the *third* edge at `v` always points into the `240°` (reflex)
   sector.  Hence the corner at `v` is convex **iff** the third neighbour
   `n_m := hexNeighbors3 v (pairArriveIdx …)` lies **outside** the loop.
2. The third edge at `v` is the last edge of the prefix, which runs back to
   `paperStart`.  Because the honeycomb is 3-regular and the loop already uses
   two edges at each of its vertices, the prefix cannot touch the loop except at
   `v` (a prefix visit to a loop vertex would need two more free edges there).
   So `n_m` and `paperStart` lie in the same component of the complement.
3. `paperStart` is outside the loop: every strip vertex embeds with real part
   `≥ 1` (`strip_embed_re_ge_one`) and `correctHexEmbed paperStart = 1`, so the
   horizontal ray from `paperStart` in the direction `-1` meets no point of the
   loop; `ptWind_eq_zero_of_ray_avoids` then gives winding `0`.

Steps 1–3 are recorded below as `pair_corner_turn_sign` (the single remaining
geometric sorry, packaging 1–3) together with the two facts that are already
proved here, `strip_embed_re_ge_one` and `correctHexEmbed_paperStart`.

Everything after `pair_loop_turning_eq` is the local angle bookkeeping at `v`
and the final assembly, moved here unchanged from
`RequestProject.SAWPairLoopWinding`.
-/

import Mathlib
import RequestProject.SAWPairLoopWinding
import RequestProject.SAWPairLoopPrefix
import RequestProject.SAWUmlaufPtWindRay
import RequestProject.SAWVEdgeCountAux
import RequestProject.SAWCornerOrient
import RequestProject.SAWHexEdgeGeometry
import RequestProject.SAWCornerSignTools

open Real Complex ComplexConjugate Filter Topology
open HexArea

noncomputable section

set_option maxHeartbeats 1600000

variable {T L : ℕ} {v : HexVertex} {k : Fin 3}

/-! ## Preparation: the strip lies in the half plane `re ≥ 1` -/

/-- The embedding of `paperStart` is `1`. -/
lemma correctHexEmbed_paperStart : correctHexEmbed paperStart = 1 := by
  simp [correctHexEmbed, paperStart, Complex.ext_iff]

/-- Every vertex of the strip embeds into the closed half plane `re ≥ 1`.
This is what makes the leftward ray from `paperStart` escape: it is the
separation input for `pair_corner_turn_sign`. -/
lemma strip_embed_re_ge_one (T L : ℕ) (u : HexVertex) (hu : PaperFinStrip T L u) :
    1 ≤ (correctHexEmbed u).re := by
  obtain ⟨x, y, b⟩ := u
  obtain ⟨hinf, -⟩ := hu
  cases b
  · simp only [PaperInfStrip] at hinf
    have h : x + y ≤ -1 := hinf.2
    have : ((x : ℝ) + y) ≤ -1 := by exact_mod_cast h
    simp only [correctHexEmbed]
    norm_num
    linarith
  · simp only [PaperInfStrip, if_true] at hinf
    have h : x + y ≤ 0 := hinf.2
    have : ((x : ℝ) + y) ≤ 0 := by exact_mod_cast h
    simp only [correctHexEmbed]
    norm_num
    linarith

/-- `paperStart` is the **only** hex vertex embedding to `1`.  Together with
`strip_embed_re_ge_one` this says that the leftward ray from `correctHexEmbed
paperStart` meets no vertex of the strip, which is the separation input for
`pair_corner_turn_sign`. -/
lemma correctHexEmbed_eq_one_iff (u : HexVertex) :
    correctHexEmbed u = 1 ↔ u = paperStart := by
  obtain ⟨x, y, b⟩ := u
  constructor
  · intro h
    cases b
    · exfalso
      have hre : (-3 * ((x : ℝ) + y)) / 2 = 1 := by
        simpa [correctHexEmbed, Complex.ext_iff] using congrArg Complex.re h
      have : ((3 * (x + y) : ℤ) : ℝ) = -2 := by push_cast; linarith
      have : (3 * (x + y) : ℤ) = -2 := by exact_mod_cast this
      omega
    · have hre : (-3 * ((x : ℝ) + y)) / 2 + 1 = 1 := by
        simpa [correctHexEmbed, Complex.ext_iff] using congrArg Complex.re h
      have him : ((x : ℝ) - y) * Real.sqrt 3 / 2 = 0 := by
        simpa [correctHexEmbed, Complex.ext_iff] using congrArg Complex.im h
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hxy : ((x : ℝ) + y) = 0 := by linarith
      have hxy' : ((x : ℝ) - y) = 0 := by
        rcases mul_eq_zero.1 (by linarith : ((x : ℝ) - y) * Real.sqrt 3 = 0) with h | h
        · exact h
        · exact absurd h h3
      have hx : (x : ℝ) = 0 := by linarith
      have hy : (y : ℝ) = 0 := by linarith
      have hx' : x = 0 := by exact_mod_cast hx
      have hy' : y = 0 := by exact_mod_cast hy
      simp [paperStart, hx', hy']
  · intro h
    rw [h]
    exact correctHexEmbed_paperStart

/-! ## A leftward-ray separation criterion

A closed polygon contained in the closed half plane `re ≥ x.re`, avoiding `x`
itself and having no edge with *both* endpoints on the line `re = x.re`, has
winding number `0` around `x`: the ray from `x` in the direction `-1` escapes
without meeting the polygon. -/

lemma ptWind_eq_zero_of_left_ray (x : ℂ) (V : List ℂ)
    (hV : ∀ w ∈ V, x.re ≤ w.re)
    (hne : ∀ w ∈ V, w ≠ x)
    (hnoedge : ∀ p ∈ (V ++ V.take 1).zip ((V ++ V.take 1).drop 1),
        p.1.re = x.re → x.re < p.2.re) :
    ptWind x V = 0 := by
  refine ptWind_eq_zero_of_ray_avoids x 1 one_ne_zero V hne ?_
  intro p hp z hz
  rintro ⟨hzim, hzre⟩
  have hmemV : ∀ w ∈ V ++ V.take 1, x.re ≤ w.re := by
    intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hV w h
    · exact hV w (List.mem_of_mem_take h)
  have hmemV' : ∀ w ∈ V ++ V.take 1, w ≠ x := by
    intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hne w h
    · exact hne w (List.mem_of_mem_take h)
  have h1 : p.1 ∈ V ++ V.take 1 := (List.of_mem_zip hp).1
  have h2 : p.2 ∈ V ++ V.take 1 := List.mem_of_mem_drop (List.of_mem_zip hp).2
  have ha : x.re ≤ p.1.re := hmemV _ h1
  have hb : x.re ≤ p.2.re := hmemV _ h2
  simp only [div_one] at hz
  obtain ⟨s, t, hs, ht, hst, hz'⟩ := hz
  have hzre' : z.re = s * (p.1.re - x.re) + t * (p.2.re - x.re) := by
    rw [← hz']; simp [Complex.add_re, Complex.sub_re]
  have hs0 : s * (p.1.re - x.re) = 0 ∧ t * (p.2.re - x.re) = 0 := by
    constructor <;> nlinarith [mul_nonneg hs (by linarith : (0:ℝ) ≤ p.1.re - x.re),
      mul_nonneg ht (by linarith : (0:ℝ) ≤ p.2.re - x.re)]
  have hzim' : z.im = s * (p.1.im - x.im) + t * (p.2.im - x.im) := by
    rw [← hz']; simp [Complex.add_im, Complex.sub_im]
  rcases eq_or_lt_of_le hs with hs' | hs'
  · -- `s = 0`, so `z = p.2 - x`, forcing `p.2 = x`
    have ht1 : t = 1 := by linarith
    apply hmemV' _ h2
    have hre : p.2.re = x.re := by
      have := hs0.2; rw [ht1] at this; linarith
    have him : p.2.im = x.im := by
      rw [← hs', ht1] at hzim'; simp at hzim'; linarith
    exact Complex.ext hre him
  · rcases eq_or_lt_of_le ht with ht' | ht'
    · -- `t = 0`, so `z = p.1 - x`, forcing `p.1 = x`
      have hs1 : s = 1 := by linarith
      apply hmemV' _ h1
      have hre : p.1.re = x.re := by
        have := hs0.1; rw [hs1] at this; linarith
      have him : p.1.im = x.im := by
        rw [← ht', hs1] at hzim'; simp at hzim'; linarith
      exact Complex.ext hre him
    · -- both `s, t > 0`: both endpoints lie on the line `re = x.re`
      have hre1 : p.1.re = x.re := by
        have := hs0.1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (ne_of_gt hs')
        · linarith
      have hre2 : p.2.re = x.re := by
        have := hs0.2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (ne_of_gt ht')
        · linarith
      exact absurd hre2 (ne_of_gt (hnoedge p hp hre1))

/-! ### Specialisation to a closed hexagonal cycle in the strip -/

/-- A hex vertex embedding onto the line `re = 1` is on the TRUE sublattice. -/
lemma correctHexEmbed_re_eq_one_true (u : HexVertex)
    (h : (correctHexEmbed u).re = 1) : u.2.2 = true := by
  obtain ⟨x, y, b⟩ := u
  cases b
  · exfalso
    have hre : (-3 * ((x : ℝ) + y)) / 2 = 1 := by
      simpa [correctHexEmbed] using h
    have h1 : ((3 * (x + y) : ℤ) : ℝ) = -2 := by push_cast; linarith
    have h2 : (3 * (x + y) : ℤ) = -2 := by exact_mod_cast h1
    omega
  · rfl

/-- The honeycomb lattice is bipartite: adjacent vertices lie on different
sublattices. -/
lemma hexGraph_adj_bool_ne {u w : HexVertex} (h : hexGraph.Adj u w) :
    u.2.2 ≠ w.2.2 := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp [h1, h2]

lemma isChain_zip_drop {α : Type*} (R : α → α → Prop) :
    ∀ (l : List α), List.IsChain R l → ∀ p ∈ l.zip (l.drop 1), R p.1 p.2 := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      intro h p hp
      simp only [List.drop_succ_cons, List.drop_zero, List.zip_cons_cons,
        List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (List.isChain_cons.1 h).1 b rfl
      · exact ih (List.isChain_cons.1 h).2 p (by simpa using hp)

/-- **Separation for a closed hexagonal cycle inside the strip.**  A cyclically
adjacent list of strip vertices not containing `paperStart` has winding number
`0` around `paperStart`. -/
lemma ptWind_paperStart_of_hexCycle (T L : ℕ) (Vs : List HexVertex)
    (hstrip : ∀ u ∈ Vs, PaperFinStrip T L u)
    (hns : paperStart ∉ Vs)
    (hchain : List.IsChain hexGraph.Adj (Vs ++ Vs.take 1)) :
    ptWind (correctHexEmbed paperStart) (Vs.map correctHexEmbed) = 0 := by
  rw [correctHexEmbed_paperStart]
  set W := Vs ++ Vs.take 1 with hW
  have hWmem : ∀ u ∈ W, u ∈ Vs := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact h
    · exact List.mem_of_mem_take h
  have hmap : (Vs.map correctHexEmbed) ++ (Vs.map correctHexEmbed).take 1
      = W.map correctHexEmbed := by
    rw [hW, List.map_append, List.map_take]
  refine ptWind_eq_zero_of_left_ray 1 (Vs.map correctHexEmbed) ?_ ?_ ?_
  · rintro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    simpa using strip_embed_re_ge_one T L u (hstrip u hu)
  · rintro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    intro hcon
    exact hns ((correctHexEmbed_eq_one_iff u).1 hcon ▸ hu)
  · intro p hp hp1
    rw [hmap] at hp
    have hzip : (W.map correctHexEmbed).zip ((W.map correctHexEmbed).drop 1)
        = (W.zip (W.drop 1)).map (fun q => (correctHexEmbed q.1, correctHexEmbed q.2)) := by
      rw [← List.map_drop, List.zip_map]
      rfl
    rw [hzip] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hadj : hexGraph.Adj q.1 q.2 := isChain_zip_drop _ W hchain q hq
    have hq1 : q.1 ∈ Vs := hWmem _ (List.of_mem_zip hq).1
    have hq2 : q.2 ∈ Vs := hWmem _ (List.mem_of_mem_drop (List.of_mem_zip hq).2)
    have hb1 : q.1.2.2 = true := by
      apply correctHexEmbed_re_eq_one_true
      simpa using hp1
    have hb2 : q.2.2.2 = false := by
      have := hexGraph_adj_bool_ne hadj
      rw [hb1] at this
      cases hqb : q.2.2.2
      · rfl
      · exact absurd hqb (by simpa using this)
    have hge : (1 : ℝ) ≤ (correctHexEmbed q.2).re :=
      strip_embed_re_ge_one T L q.2 (hstrip _ hq2)
    have hne : (correctHexEmbed q.2).re ≠ 1 := by
      intro hcon
      rw [correctHexEmbed_re_eq_one_true q.2 hcon] at hb2
      exact absurd hb2 (by simp)
    simpa using lt_of_le_of_ne hge (Ne.symm hne)

/-! ## Step 3: the corner is convex for the loop's orientation -/

/-- The loop, as a closed polygon in `ℂ`. -/
def pairLoopPoly (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) : List ℂ :=
  (v :: (pairInner hv_ne γ).support).map correctHexEmbed

/-! **`paperStart` is outside the loop.**  Every strip vertex embeds with real
part `≥ 1` (`strip_embed_re_ge_one`), `paperStart` embeds to `1`
(`correctHexEmbed_paperStart`) and is the only hex vertex that does
(`correctHexEmbed_eq_one_iff`); no hex edge lies inside the line `re = 1`.  So
`ptWind_eq_zero_of_left_ray` applies, via `ptWind_paperStart_of_hexCycle`. -/

/-- The vertices of the loop are strip vertices. -/
lemma pairLoop_verts_strip (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    ∀ u ∈ (v :: (pairInner hv_ne γ).support), PaperFinStrip T L u := by
  have hsupp : γ.1.walk.support
      = (pairPrefix hv_ne γ).support ++ (pairInner hv_ne γ).support := by
    conv_lhs => rw [pairDecomp hv_ne γ]
    rw [SimpleGraph.Walk.support_append]
    rfl
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact hv
  · exact γ.1.in_strip u (by rw [hsupp]; exact List.mem_append_right _ hu)

/-- `paperStart` is not a vertex of the loop: it would need two of its three
edges for the loop, leaving none for the (non-empty) prefix. -/
lemma paperStart_not_mem_pairLoop (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    paperStart ∉ (v :: (pairInner hv_ne γ).support) := by
  intro hmem
  have hOrig : s(hexNeighbors3 paperStart 0, paperStart) ∉ γ.1.walk.edges := by
    intro hme
    have hmemsup : hexOrigin ∈ γ.1.walk.support :=
      γ.1.walk.fst_mem_support_of_mem_edges hme
    exact hexOrigin_not_in_strip T (γ.1.in_strip _ hmemsup).1
  have hle2 : vEdgeCount paperStart γ.1.walk ≤ 2 :=
    vEdgeCount_le_two_excluding paperStart 0 γ.1.walk γ.1.is_trail hOrig
  have h1 : 0 < vEdgeCount paperStart (pairPrefix hv_ne γ) := by
    have hpar := vEdgeCount_parity paperStart v (pairPrefix hv_ne γ) paperStart
    rw [if_pos rfl, if_neg (Ne.symm hv_ne)] at hpar
    omega
  have h2 : 0 < vEdgeCount paperStart
      (SimpleGraph.Walk.cons (hexNeighbors3_adj v (pairExitIdx hv_ne γ)) (pairInner hv_ne γ)) :=
    vEdgeCount_pos_of_mem_support_ne_start _ paperStart hmem (Ne.symm hv_ne)
  have hsum : vEdgeCount paperStart γ.1.walk
      = vEdgeCount paperStart (pairPrefix hv_ne γ)
        + vEdgeCount paperStart
            (SimpleGraph.Walk.cons (hexNeighbors3_adj v (pairExitIdx hv_ne γ))
              (pairInner hv_ne γ)) := by
    conv_lhs => rw [pairDecomp hv_ne γ]
    exact vEdgeCount_append paperStart _ _
  have hpar := vEdgeCount_parity paperStart (hexNeighbors3 v k) γ.1.walk paperStart
  rw [if_pos rfl] at hpar
  have hnk : hexNeighbors3 v k = paperStart := by
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hpar
    omega
  have hadjv : hexGraph.Adj paperStart v := by
    have hh := γ.1.adj; rwa [hnk] at hh
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, v = hexNeighbors3 paperStart j := by
    rcases hexNeighbors3_complete paperStart v hadjv with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hj] at hv
    exact hexOrigin_not_in_strip T hv.1
  have hfresh : s(hexNeighbors3 paperStart j, paperStart) ∉ γ.1.walk.edges := by
    have heq : s(hexNeighbors3 paperStart j, paperStart) = s(hexNeighbors3 v k, v) := by
      rw [hnk, ← hj, Sym2.eq_swap]
    rw [heq]
    exact γ.1.fresh
  have hle1 :=
    vEdgeCount_le_one_of_two_excluded (Ne.symm hj0) γ.1.walk γ.1.is_trail hOrig hfresh
  omega

/-- A `HexTrailList` of length at least two, whose first step is adjacent, is a
chain of adjacencies. -/
lemma hexTrailList_isChain :
    ∀ (l : List HexVertex) (a b : HexVertex), HexTrailList (a :: b :: l) →
      hexGraph.Adj a b → List.IsChain hexGraph.Adj (a :: b :: l) := by
  intro l
  induction l with
  | nil => intro a b _ hab; exact List.isChain_pair.2 hab
  | cons c t ih =>
    intro a b h hab
    obtain ⟨-, hbc, -, hrest⟩ := h
    exact List.isChain_cons_cons.2 ⟨hab, ih b c hrest hbc⟩

/-- The loop's vertex list is cyclically adjacent. -/
lemma pairLoop_isChain (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    List.IsChain hexGraph.Adj
      ((v :: (pairInner hv_ne γ).support) ++ (v :: (pairInner hv_ne γ).support).take 1) := by
  have hcat : (v :: (pairInner hv_ne γ).support) ++
      (v :: (pairInner hv_ne γ).support).take 1 = pairLoopList hv_ne γ := by
    simp [pairLoopList]
  rw [hcat, pairLoopList, pairInner_support_head hv_ne γ]
  refine hexTrailList_isChain _ _ _ ?_ (hexNeighbors3_adj v (pairExitIdx hv_ne γ))
  have h := pair_suffix_hex_trail hv_ne γ
  simpa using h

lemma pairLoop_ptWind_paperStart (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    ptWind (correctHexEmbed paperStart) (pairLoopPoly hv_ne γ) = 0 :=
  ptWind_paperStart_of_hexCycle T L _ (pairLoop_verts_strip hv hv_ne γ)
    (paperStart_not_mem_pairLoop hv hv_ne γ) (pairLoop_isChain hv_ne γ)

/-! ### The shape of the loop and the escape along the third edge -/

/-- The data of the loop `v :: nex :: tl ++ [v]`, collected from
`RequestProject.SAWPairLoopWinding`. -/
lemma pairLoop_shape (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    (pairInner hv_ne γ).support
        = hexNeighbors3 v (pairExitIdx hv_ne γ) :: (pairInner hv_ne γ).support.tail ∧
      1 ≤ (pairInner hv_ne γ).support.tail.length ∧
      (hexNeighbors3 v (pairExitIdx hv_ne γ) ::
          (pairInner hv_ne γ).support.tail).getLast (List.cons_ne_nil _ _)
        = hexNeighbors3 v k ∧
      HexTrailList (v :: ((hexNeighbors3 v (pairExitIdx hv_ne γ) ::
        (pairInner hv_ne γ).support.tail) ++ [v])) ∧
      (hexNeighbors3 v (pairExitIdx hv_ne γ) :: (pairInner hv_ne γ).support.tail).Nodup ∧
      pairLoopList hv_ne γ = v :: ((hexNeighbors3 v (pairExitIdx hv_ne γ) ::
        (pairInner hv_ne γ).support.tail) ++ [v]) := by
  set nex := hexNeighbors3 v (pairExitIdx hv_ne γ) with hnex
  set tl := (pairInner hv_ne γ).support.tail with htl
  have hsupp : (pairInner hv_ne γ).support = nex :: tl := pairInner_support_head hv_ne γ
  have hsuppLen : (pairInner hv_ne γ).support.length = (pairInner hv_ne γ).length + 1 :=
    SimpleGraph.Walk.length_support _
  have hM1 : 1 ≤ tl.length := by
    have h := pairInner_length_pos hv_ne γ
    have : (nex :: tl).length = (pairInner hv_ne γ).length + 1 := by rw [← hsupp]; exact hsuppLen
    simp only [List.length_cons] at this
    omega
  have hlast : (nex :: tl).getLast (List.cons_ne_nil _ _) = hexNeighbors3 v k := by
    have h0 := SimpleGraph.Walk.getLast_support (pairInner hv_ne γ)
    simp only [← hsupp]
    exact h0
  have htrail : HexTrailList (v :: ((nex :: tl) ++ [v])) := by
    have h1 := pair_suffix_hex_trail hv_ne γ
    rw [← pairLoopList_eq] at h1
    rw [pairLoopList, hsupp] at h1
    exact h1
  have hnodup : (nex :: tl).Nodup := by
    have h1 := pairInner_support_nodup hv_ne γ
    rwa [hsupp] at h1
  exact ⟨hsupp, hM1, hlast, htrail, hnodup, by rw [pairLoopList, hsupp]⟩

/-- The loop polygon is the embedded polygon of the loop list. -/
lemma pairLoopPoly_eq (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    hexEmbeddedPolygon (pairLoopList hv_ne γ) = pairLoopPoly hv_ne γ := by
  rw [hexEmbeddedPolygon, pairLoopList, pairLoopPoly]
  congr 1
  have hcat : v :: ((pairInner hv_ne γ).support ++ [v])
      = (v :: (pairInner hv_ne γ).support) ++ [v] := rfl
  rw [hcat, List.dropLast_concat]

lemma pairLoopList_len4 (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    4 ≤ (pairLoopList hv_ne γ).length := by
  obtain ⟨-, hM1, -, -, -, hloop⟩ := pairLoop_shape hv_ne γ
  rw [hloop]
  simp only [List.length_cons, List.length_append]
  omega

lemma pairLoopList_closed (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    (pairLoopList hv_ne γ).head? = (pairLoopList hv_ne γ).getLast? := by
  obtain ⟨-, -, -, -, -, hloop⟩ := pairLoop_shape hv_ne γ
  rw [hloop]
  have hcat : v :: ((hexNeighbors3 v (pairExitIdx hv_ne γ) ::
      (pairInner hv_ne γ).support.tail) ++ [v])
      = (v :: hexNeighbors3 v (pairExitIdx hv_ne γ) ::
          (pairInner hv_ne γ).support.tail) ++ [v] := rfl
  rw [show (v :: ((hexNeighbors3 v (pairExitIdx hv_ne γ) ::
      (pairInner hv_ne γ).support.tail) ++ [v])).getLast? = some v by
    rw [hcat, List.getLast?_concat]]
  rfl

/-- **The third neighbour of `v` is not on the loop.**  A loop vertex uses two
of its three edges for the loop; the prefix reaches `n_m` and leaves it towards
`v`, which would need two more. -/
lemma arriveNbr_not_mem_pairLoop (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    hexNeighbors3 v (pairArriveIdx hv_ne γ) ∉ (v :: (pairInner hv_ne γ).support) := by
  refine pair_prefix_vertex_not_mem_loop hv_ne γ (paperStart_not_mem_pairLoop hv hv_ne γ) _ ?_
    (hexNeighbors3_adj v (pairArriveIdx hv_ne γ)).ne'
  rw [pairPrefix_support_split hv_ne γ]
  exact List.mem_append_right _ (by simp)

/-! ### The winding around the third neighbour, transported along the prefix -/

/-- Every closed edge of the loop polygon is an embedded lattice edge between
two vertices of the loop. -/
lemma pairLoop_cycleEdge_data (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    ∀ e ∈ HexArea.cycleEdges (pairLoopPoly hv_ne γ), ∃ c d : HexVertex, hexGraph.Adj c d ∧
      c ∈ (v :: (pairInner hv_ne γ).support) ∧ d ∈ (v :: (pairInner hv_ne γ).support) ∧
      e = (correctHexEmbed c, correctHexEmbed d) := by
  intro e he
  have he' : e ∈ closedEdges (pairLoopPoly hv_ne γ) := by
    rwa [HexArea.cycleEdges_eq_closedEdges] at he
  obtain ⟨-, -, -, htrail, -, hloopeq⟩ := pairLoop_shape hv_ne γ
  obtain ⟨c, d, hcd, hecd⟩ := hexEmbeddedPolygon_closedEdge_adj (pairLoopList hv_ne γ)
    (pairLoopList_len4 hv_ne γ) (by rw [hloopeq]; exact htrail)
    (pairLoopList_closed hv_ne γ) e (by rw [pairLoopPoly_eq]; exact he')
  have hmemP : ∀ z : HexVertex, correctHexEmbed z ∈ pairLoopPoly hv_ne γ →
      z ∈ (v :: (pairInner hv_ne γ).support) := by
    intro z hz
    rw [pairLoopPoly, List.mem_map] at hz
    obtain ⟨z', hz', hzz⟩ := hz
    rwa [correctHexEmbed_injective hzz] at hz'
  refine ⟨c, d, hcd, ?_, ?_, hecd⟩
  · exact hmemP c (by have h := closedEdges_fst_mem _ _ he'; rwa [hecd] at h)
  · exact hmemP d (by have h := closedEdges_snd_mem _ _ he'; rwa [hecd] at h)

/-- The prefix, with its final vertex `v` removed: a lattice path from
`paperStart` to the third neighbour `n_m` of `v`. -/
lemma pairPrefix_dropLast_data (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    ∃ hne : (pairPrefix hv_ne γ).support.dropLast ≠ [],
      (pairPrefix hv_ne γ).support.dropLast.head hne = paperStart ∧
      (pairPrefix hv_ne γ).support.dropLast.getLast hne
        = hexNeighbors3 v (pairArriveIdx hv_ne γ) ∧
      List.IsChain hexGraph.Adj (pairPrefix hv_ne γ).support.dropLast ∧
      v ∉ (pairPrefix hv_ne γ).support.dropLast := by
  classical
  set nm := hexNeighbors3 v (pairArriveIdx hv_ne γ) with hnm
  set S := (pairPrefix hv_ne γ).support with hS
  have hsplit : S = S.dropLast.dropLast ++ [nm, v] := pairPrefix_support_split hv_ne γ
  have hcat : S = (S.dropLast.dropLast ++ [nm]) ++ [v] := by
    rw [hsplit]; simp
  have hdl : S.dropLast = S.dropLast.dropLast ++ [nm] := by
    conv_lhs => rw [hcat]
    exact List.dropLast_concat
  have hne : S.dropLast ≠ [] := by
    rw [hdl]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
  have hScat : S = S.dropLast ++ [v] := by rw [hdl]; exact hcat
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · -- the head of the prefix support is `paperStart`
    have hheadq : S.head? = some paperStart := by
      have h1 : S = paperStart :: S.tail := by
        rw [hS]; exact SimpleGraph.Walk.support_eq_cons _
      rw [h1]; rfl
    have h2 := List.head?_append_of_ne_nil (l₂ := [v]) S.dropLast hne
    rw [← hScat] at h2
    exact (List.head_eq_iff_head?_eq_some hne).2 (by rw [← h2]; exact hheadq)
  · exact (List.getLast_eq_iff_getLast?_eq_some hne).2 (by rw [hdl]; exact List.getLast?_concat)
  · exact ((pairPrefix hv_ne γ).isChain_adj_support).dropLast
  · -- `v` occurs exactly once in the prefix support, namely at its end
    letI : BEq HexVertex := instBEqOfDecidableEq
    have hcount : List.count v S = 1 := by
      rw [hS, pairPrefix]
      exact SimpleGraph.Walk.count_support_takeUntil_eq_one _ _
    have hsplit2 : List.count v S = List.count v S.dropLast + 1 := by
      conv_lhs => rw [hScat]
      rw [List.count_append]
      simp
    have hzero : List.count v S.dropLast = 0 := by omega
    rw [List.count_eq_zero] at hzero
    exact hzero

/-- **The third neighbour of `v` is outside the loop.**  The prefix runs from
`paperStart` to `v` and, by 3-regularity, cannot meet the loop before `v` (a
prefix visit to a loop vertex would need two more free edges there); so `n_m`
and `paperStart` are joined by a lattice path avoiding the loop, along which the
winding number is constant. -/
lemma pairLoop_ptWind_arrive_of_start (hv : PaperFinStrip T L v)
    (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k)
    (hstart : ptWind (correctHexEmbed paperStart) (pairLoopPoly hv_ne γ) = 0) :
    ptWind (correctHexEmbed (hexNeighbors3 v (pairArriveIdx hv_ne γ)))
      (pairLoopPoly hv_ne γ) = 0 := by
  obtain ⟨hne, hhead, hlast, hchain, hvnot⟩ := pairPrefix_dropLast_data hv_ne γ
  have hoff : ∀ w ∈ (pairPrefix hv_ne γ).support.dropLast,
      w ∉ (v :: (pairInner hv_ne γ).support) := by
    intro w hw
    refine pair_prefix_vertex_not_mem_loop hv_ne γ (paperStart_not_mem_pairLoop hv hv_ne γ)
      w (List.dropLast_subset _ hw) ?_
    rintro rfl
    exact hvnot hw
  have hkey := hex_ptWind_eq_of_chain (pairLoopPoly hv_ne γ) (v :: (pairInner hv_ne γ).support)
    (pairLoop_cycleEdge_data hv_ne γ) _ hne hchain hoff
  rw [hhead, hlast] at hkey
  rw [← hkey]
  exact hstart

lemma pairLoop_ptWind_arrive (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    ptWind (correctHexEmbed (hexNeighbors3 v (pairArriveIdx hv_ne γ)))
      (pairLoopPoly hv_ne γ) = 0 :=
  pairLoop_ptWind_arrive_of_start hv hv_ne γ (pairLoop_ptWind_paperStart hv hv_ne γ)

/-- **Escape along the third edge.**  The points of the third edge at `v` other
than `v` itself are not wound around by the loop. -/
lemma pairLoop_ptWind_third_edge (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k)
    (hout : ptWind (correctHexEmbed (hexNeighbors3 v (pairArriveIdx hv_ne γ)))
      (pairLoopPoly hv_ne γ) = 0)
    (rho : ℝ) (hr0 : 0 < rho) (hr1 : rho ≤ 1) :
    ptWind (correctHexEmbed v + rho • midEdgeDir v (pairArriveIdx hv_ne γ))
      (pairLoopPoly hv_ne γ) = 0 := by
  set m := pairArriveIdx hv_ne γ with hm
  set nm := hexNeighbors3 v m with hnm
  have hadj : hexGraph.Adj v nm := hexNeighbors3_adj v m
  have hdir : correctHexEmbed nm = correctHexEmbed v + midEdgeDir v m := by
    rw [midEdgeDir, hnm]; ring
  have hnotmem := arriveNbr_not_mem_pairLoop hv hv_ne γ
  rw [← hout]
  refine HexArea.ptWind_eq_of_segment_avoids _ _ _ ?_
  intro e he
  rw [Set.disjoint_left]
  intro w hw hwe
  obtain ⟨a, b, ha, hb, hab, hweq⟩ := hw
  -- the travelled point is `e v + s • dm` with `rho ≤ s ≤ 1`
  set s : ℝ := a * rho + b with hs
  have hws : w = correctHexEmbed v + s • midEdgeDir v m := by
    rw [← hweq, hdir, hs]
    have h1 : a • (correctHexEmbed v + rho • midEdgeDir v m)
        + b • (correctHexEmbed v + midEdgeDir v m)
        = (a + b) • correctHexEmbed v + (a * rho + b) • midEdgeDir v m := by
      module
    rw [h1, hab, one_smul]
  have hsge : rho ≤ s := by nlinarith
  have hsle : s ≤ 1 := by nlinarith
  have hseg : w ∈ segment ℝ (correctHexEmbed v) (correctHexEmbed nm) := by
    refine ⟨1 - s, s, by linarith, by linarith, by ring, ?_⟩
    rw [hws, hdir]
    module
  have hwne : w ≠ correctHexEmbed v := by
    intro hcon
    rw [hcon] at hws
    have : s • midEdgeDir v m = 0 := by
      have := hws
      simpa using this.symm
    have hd0 : midEdgeDir v m ≠ 0 := by
      intro h0
      have hone := hex_edge_norm_one' v nm hadj
      rw [midEdgeDir] at h0
      rw [h0] at hone
      simp at hone
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact hd0 h
  -- the edge `e` of the polygon is an embedded lattice edge with `nm` off it
  rw [HexArea.cycleEdges_eq_closedEdges, ← pairLoopPoly_eq hv_ne γ] at he
  obtain ⟨-, -, -, htrail, -, -⟩ := pairLoop_shape hv_ne γ
  obtain ⟨c, d, hcd, hecd⟩ := hexEmbeddedPolygon_closedEdge_adj (pairLoopList hv_ne γ)
    (pairLoopList_len4 hv_ne γ) (by rw [(pairLoop_shape hv_ne γ).2.2.2.2.2] at *; exact htrail)
    (pairLoopList_closed hv_ne γ) _ he
  have hmemP : ∀ z : HexVertex, correctHexEmbed z ∈ pairLoopPoly hv_ne γ →
      z ∈ (v :: (pairInner hv_ne γ).support) := by
    intro z hz
    rw [pairLoopPoly, List.mem_map] at hz
    obtain ⟨z', hz', hzz⟩ := hz
    rwa [correctHexEmbed_injective hzz] at hz'
  have hc : c ∈ (v :: (pairInner hv_ne γ).support) := by
    refine hmemP c ?_
    have := closedEdges_fst_mem (pairLoopPoly hv_ne γ) _
      (by rw [pairLoopPoly_eq] at he; exact he)
    rw [hecd] at this
    exact this
  have hd : d ∈ (v :: (pairInner hv_ne γ).support) := by
    refine hmemP d ?_
    have := closedEdges_snd_mem (pairLoopPoly hv_ne γ) _
      (by rw [pairLoopPoly_eq] at he; exact he)
    rw [hecd] at this
    exact this
  have hnc : nm ≠ c := by
    intro h
    rw [← h] at hc
    exact hnotmem hc
  have hnd : nm ≠ d := by
    intro h
    rw [← h] at hd
    exact hnotmem hd
  rw [hecd] at hwe
  exact hex_third_edge_avoids v nm c d hadj hcd hnc hnd w hseg hwne hwe

/-- **Convexity of the corner from the third neighbour being outside.**  At a
honeycomb vertex the third direction lies in the reflex sector spanned by the
other two, so the corner of the loop at `v` is convex exactly when the third
neighbour is outside the loop. -/
lemma pair_corner_turn_sign_of_outside (hv : PaperFinStrip T L v)
    (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k)
    (hout : ptWind (correctHexEmbed (hexNeighbors3 v (pairArriveIdx hv_ne γ)))
      (pairLoopPoly hv_ne γ) = 0) :
    0 < (hexWalkWinding (pairLoopList hv_ne γ) + pairCornerTurn hv_ne γ)
          * pairCornerTurn hv_ne γ := by
  obtain ⟨hsupp, hM1, hlast, htrail, hnodup, hloop⟩ := pairLoop_shape hv_ne γ
  set ex := pairExitIdx hv_ne γ with hex
  set m := pairArriveIdx hv_ne γ with hm
  set nex := hexNeighbors3 v ex with hnex
  set nk := hexNeighbors3 v k with hnk
  set tl := (pairInner hv_ne γ).support.tail with htl
  set u := correctHexEmbed v with hu
  set nu := correctHexEmbed nex with hnu
  set pu := correctHexEmbed nk with hpu
  have hexk : ex ≠ k := pairExitIdx_ne hv_ne γ
  -- the polygon of the loop
  have hpoly : pairLoopPoly hv_ne γ = u :: nu :: tl.map correctHexEmbed := by
    rw [pairLoopPoly, hsupp]; rfl
  have h3 : 3 ≤ (u :: nu :: tl.map correctHexEmbed).length := by
    simp only [List.length_cons, List.length_map]; omega
  have hsimple : PolygonSimple (u :: nu :: tl.map correctHexEmbed) := by
    have hcl : (pairLoopList hv_ne γ).tail.dropLast.Nodup := by
      rw [hloop]
      show ((nex :: tl) ++ [v]).dropLast.Nodup
      rw [List.dropLast_concat]
      exact hnodup
    have := hexEmbeddedPolygon_polygonSimple (pairLoopList hv_ne γ) (pairLoopList_len4 hv_ne γ)
      (by rw [hloop]; exact htrail) (pairLoopList_closed hv_ne γ) hcl
    rwa [pairLoopPoly_eq, hpoly] at this
  have hgetLast : (u :: nu :: tl.map correctHexEmbed).getLast? = some pu := by
    have h1 : (u :: nu :: tl.map correctHexEmbed) = (v :: nex :: tl).map correctHexEmbed := by
      simp [hu, hnu]
    rw [h1, List.getLast?_map]
    have h2 : (v :: nex :: tl).getLast? = some nk := by
      have h3 := List.getLast?_eq_some_getLast (l := nex :: tl) (List.cons_ne_nil _ _)
      rw [hlast] at h3
      simpa using h3
    rw [h2]; rfl
  have hn1 : ‖nu - u‖ = 1 := hex_edge_norm_one' v nex (hexNeighbors3_adj v ex)
  have hp1 : ‖pu - u‖ = 1 := hex_edge_norm_one' v nk (hexNeighbors3_adj v k)
  have hdk : pu - u = midEdgeDir v k := rfl
  have hde : nu - u = midEdgeDir v ex := rfl
  have hX : HexArea.cross (pu - u) (nu - u) ≠ 0 := by
    rw [hdk, hde]
    exact hex_corner_cross_ne_zero v k ex (Ne.symm hexk)
  have hoff : ∀ e ∈ closedEdges (u :: nu :: tl.map correctHexEmbed), e.1 ≠ u → e.2 ≠ u →
      u ∉ segment ℝ e.1 e.2 := by
    have hbase := hexEmbeddedPolygon_vertex_not_mem_edge (pairLoopList hv_ne γ)
      (pairLoopList_len4 hv_ne γ) (by rw [hloop]; exact htrail) (pairLoopList_closed hv_ne γ) v
    rwa [pairLoopPoly_eq, hpoly] at hbase
  have hzero : ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ρ < η →
      ptWind (u - ρ • (pu - u) - ρ • (nu - u)) (u :: nu :: tl.map correctHexEmbed) = 0 := by
    refine ⟨1, one_pos, fun rho hr0 hr1 => ?_⟩
    have hthird : midEdgeDir v m = -(midEdgeDir v k + midEdgeDir v ex) :=
      midEdgeDir_third v m k ex (pairArriveIdx_ne_k hv_ne γ)
        (pairArriveIdx_ne_exit hv_ne γ) (Ne.symm hexk)
    have hpt : u - rho • (pu - u) - rho • (nu - u) = u + rho • midEdgeDir v m := by
      rw [hthird, hdk, hde]; module
    rw [hpt, ← hpoly]
    exact pairLoop_ptWind_third_edge hv hv_ne γ hout rho hr0 (le_of_lt hr1)
  have hor := HexArea.corner_orient_of_third_edge u nu pu (tl.map correctHexEmbed)
    h3 hsimple hgetLast hn1 hp1 hX hoff hzero
  -- the signed Umlaufsatz for the loop
  have hturn := hex_closed_loop_turning_signed v nex nk tl hM1 hlast htrail hnodup
  have hcorner : Complex.arg ((nu - u) / (u - pu)) = pairCornerTurn hv_ne γ := by
    have h1 : (nu - u) / (u - pu) = -midEdgeDir v ex / midEdgeDir v k := by
      rw [hde, show u - pu = -(pu - u) by ring, hdk, div_neg, neg_div]
    rw [h1, pairCornerTurn]
  have hmapeq : (v :: nex :: tl).map correctHexEmbed = u :: nu :: tl.map correctHexEmbed := by
    simp [hu, hnu]
  rw [hmapeq] at hturn
  rw [← hloop] at hturn
  rw [hcorner] at hturn
  -- the sign of the corner turn is the sign of the cross product
  have hwne : u - pu ≠ 0 := by
    intro h0
    have hz : pu - u = 0 := by rw [show pu - u = -(u - pu) by ring, h0, neg_zero]
    rw [hz] at hp1
    simp at hp1
  have hflip : HexArea.cross (u - pu) (nu - u) = -HexArea.cross (pu - u) (nu - u) := by
    simp only [HexArea.cross, Complex.sub_re, Complex.sub_im]; ring
  set X : ℝ := HexArea.cross (u - pu) (nu - u) with hXdef
  have hXne : X ≠ 0 := by
    rw [hflip]
    simpa using hX
  rcases lt_trichotomy X 0 with hneg | hzz | hpos
  · have hcr : HexArea.cross (u - pu) (nu - u) < 0 := by rw [← hXdef]; exact hneg
    have hturnneg : pairCornerTurn hv_ne γ < 0 := by
      rw [← hcorner]
      exact arg_neg_of_cross_neg _ _ hwne hcr
    have hsh : ¬ (0 < HexArea.shoelace2 (u :: nu :: tl.map correctHexEmbed)) := by
      intro hc
      have := hor.mp hc
      linarith
    rw [if_neg hsh] at hturn
    rw [hturn]
    have := Real.pi_pos
    nlinarith
  · exact absurd hzz hXne
  · have hcr : 0 < HexArea.cross (u - pu) (nu - u) := by rw [← hXdef]; exact hpos
    have hturnpos : 0 < pairCornerTurn hv_ne γ := by
      rw [← hcorner]
      exact arg_pos_of_cross_pos _ _ hwne hcr
    have hsh : 0 < HexArea.shoelace2 (u :: nu :: tl.map correctHexEmbed) := hor.mpr hpos
    rw [if_pos hsh] at hturn
    rw [hturn]
    have := Real.pi_pos
    nlinarith

/-- **The remaining geometric input.**  The total turning of the loop and the
turn of the loop at `v` have the same sign: the corner of the loop at `v` is
convex for the loop's own orientation. -/
lemma pair_corner_turn_sign (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    0 < (hexWalkWinding (pairLoopList hv_ne γ) + pairCornerTurn hv_ne γ)
          * pairCornerTurn hv_ne γ :=
  pair_corner_turn_sign_of_outside hv hv_ne γ (pairLoop_ptWind_arrive hv hv_ne γ)

/-! ## The local angle bookkeeping at `v` -/

/-- The three indices `m`, `e`, `k` at `v` are pairwise distinct, hence
    `{e, k} = fin3_other m` in one of the two orders. -/
lemma pair_index_cases (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    (pairExitIdx hv_ne γ = (fin3_other (pairArriveIdx hv_ne γ)).1 ∧
      k = (fin3_other (pairArriveIdx hv_ne γ)).2) ∨
    (pairExitIdx hv_ne γ = (fin3_other (pairArriveIdx hv_ne γ)).2 ∧
      k = (fin3_other (pairArriveIdx hv_ne γ)).1) := by
  have h1 : pairArriveIdx hv_ne γ ≠ k := pairArriveIdx_ne_k hv_ne γ
  have h2 : pairArriveIdx hv_ne γ ≠ pairExitIdx hv_ne γ := pairArriveIdx_ne_exit hv_ne γ
  have h3 : pairExitIdx hv_ne γ ≠ k := pairExitIdx_ne hv_ne γ
  revert h1 h2 h3
  generalize pairArriveIdx hv_ne γ = m
  generalize pairExitIdx hv_ne γ = e
  fin_cases m <;> fin_cases e <;> fin_cases k <;> simp_all [fin3_other]

/-- Pure index bookkeeping for case A: if `e` and `k` are the first and second
    complements of `m`, then `e` is the *second* complement of `k`. -/
lemma fin3_other_shift_A {m e kk : Fin 3} (h1 : e = (fin3_other m).1)
    (h2 : kk = (fin3_other m).2) : e = (fin3_other kk).2 := by
  subst h1; subst h2; fin_cases m <;> simp [fin3_other]

/-- Pure index bookkeeping for case B. -/
lemma fin3_other_shift_B {m e kk : Fin 3} (h1 : e = (fin3_other m).2)
    (h2 : kk = (fin3_other m).1) : e = (fin3_other kk).1 := by
  subst h1; subst h2; fin_cases m <;> simp [fin3_other]

/-- Case A of `pair_index_cases`: `e = m+1`, `k = m+2`.  Then the entry turn is
    `-π/3`, the reversed entry turn is `+π/3` and the corner turn is `+π/3`. -/
lemma pair_turns_case_A (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k)
    (h1 : pairExitIdx hv_ne γ = (fin3_other (pairArriveIdx hv_ne γ)).1)
    (h2 : k = (fin3_other (pairArriveIdx hv_ne γ)).2) :
    pairEntryTurn hv_ne γ = -(Real.pi / 3) ∧
    pairEntryTurnRev hv_ne γ = Real.pi / 3 ∧
    pairCornerTurn hv_ne γ = Real.pi / 3 := by
  have hA := fin3_other_shift_A h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [pairEntryTurn, h1, turning_angle_k]; ring
  · have h := turning_angle_l v (pairArriveIdx hv_ne γ)
    rw [← h2] at h
    exact h
  · have h := turning_angle_l v k
    rw [← hA] at h
    exact h

/-- Case B of `pair_index_cases`: `e = m+2`, `k = m+1`. -/
lemma pair_turns_case_B (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k)
    (h1 : pairExitIdx hv_ne γ = (fin3_other (pairArriveIdx hv_ne γ)).2)
    (h2 : k = (fin3_other (pairArriveIdx hv_ne γ)).1) :
    pairEntryTurn hv_ne γ = Real.pi / 3 ∧
    pairEntryTurnRev hv_ne γ = -(Real.pi / 3) ∧
    pairCornerTurn hv_ne γ = -(Real.pi / 3) := by
  have hB := fin3_other_shift_B h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [pairEntryTurn, h1, turning_angle_l]
  · have h := turning_angle_k v (pairArriveIdx hv_ne γ)
    rw [← h2] at h
    rw [pairEntryTurnRev, h]; ring
  · have h := turning_angle_k v k
    rw [← hB] at h
    rw [pairCornerTurn, h]; ring


/-! ## `pair_loop_turning_eq` from the Umlaufsatz and the sign -/

/-- The corner turn at `v` is `±π/3`. -/
lemma pairCornerTurn_cases (hv_ne : v ≠ paperStart) (γ : FreshIncomingPair T L v k) :
    pairCornerTurn hv_ne γ = Real.pi / 3 ∨ pairCornerTurn hv_ne γ = -(Real.pi / 3) := by
  rcases pair_index_cases hv_ne γ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (pair_turns_case_A hv_ne γ h1 h2).2.2
  · exact Or.inr (pair_turns_case_B hv_ne γ h1 h2).2.2

/-- `W(loop) = 5 · τ_corner`: the Umlaufsatz value `±2π` is selected by the sign
of the corner turn. -/
lemma pair_loop_turning_eq (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    hexWalkWinding (pairLoopList hv_ne γ) = 5 * pairCornerTurn hv_ne γ := by
  have hpi := Real.pi_pos
  have hsign := pair_corner_turn_sign hv hv_ne γ
  rcases pair_loop_umlauf hv_ne γ with h | h <;>
    rcases pairCornerTurn_cases hv_ne γ with hc | hc <;>
    rw [hc] at h hsign ⊢ <;> nlinarith [h, hsign]

/-! ## Assembly -/

/-- The two members of a pair share their prefix, hence their first edge. -/
lemma pair_fullSupport_take_two (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    γ.1.fullSupport.take 2 = (pairInvol hv_ne γ).1.fullSupport.take 2 := by
  have h2 : 2 ≤ (pairPrefix hv_ne γ).support.length := by
    rw [pairPrefix_support_split hv_ne γ]; simp
  rw [original_fullSupport_eq hv_ne γ, paired_fullSupport_eq hv_ne γ]
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length h2, List.take_append_of_le_length h2]

/-- The winding relation for loop-reversed pairs, for the raw (first-edge)
    normalisation of the winding. -/
theorem pair_winding_relation_geom_raw (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    ∃ (W_common : ℝ) (jj : Fin 3),
      ((k = (fin3_other jj).1 ∧ pairExitIdx hv_ne γ = (fin3_other jj).2 ∧
        γ.1.rawWinding = W_common - 4 * Real.pi / 3 ∧
        (pairInvol hv_ne γ).1.rawWinding = W_common + 4 * Real.pi / 3) ∨
       (k = (fin3_other jj).2 ∧ pairExitIdx hv_ne γ = (fin3_other jj).1 ∧
        γ.1.rawWinding = W_common + 4 * Real.pi / 3 ∧
        (pairInvol hv_ne γ).1.rawWinding = W_common - 4 * Real.pi / 3)) ∧
      (pairInvol hv_ne γ).1.len = γ.1.len := by
  refine ⟨hexWalkWinding (pairPrefix hv_ne γ).support, pairArriveIdx hv_ne γ, ?_, ?_⟩
  · have hsplit := pair_winding_split hv_ne γ
    have hsplitr := pair_winding_split_rev hv hv_ne γ
    have hrev := pairLoopListRev_winding hv_ne γ
    have hturn := pair_loop_turning_eq hv hv_ne γ
    rcases pair_index_cases hv_ne γ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨he, her, hc⟩ := pair_turns_case_A hv_ne γ h1 h2
      right
      refine ⟨h2, h1, ?_, ?_⟩
      · rw [hsplit, he, hturn, hc]; ring
      · rw [hsplitr, her, hrev, hturn, hc]; ring
    · obtain ⟨he, her, hc⟩ := pair_turns_case_B hv_ne γ h1 h2
      left
      refine ⟨h2, h1, ?_, ?_⟩
      · rw [hsplit, he, hturn, hc]; ring
      · rw [hsplitr, her, hrev, hturn, hc]; ring
  · exact pairInvol_length hv_ne γ

/-- The winding relation for loop-reversed pairs, in the exact form consumed by
    `pair_exp_cancellation`.  Both members of the pair share their first edge,
    so the relation is insensitive to the normalisation of the winding. -/
theorem pair_winding_relation_geom (hv : PaperFinStrip T L v) (hv_ne : v ≠ paperStart)
    (γ : FreshIncomingPair T L v k) :
    ∃ (W_common : ℝ) (jj : Fin 3),
      ((k = (fin3_other jj).1 ∧ pairExitIdx hv_ne γ = (fin3_other jj).2 ∧
        γ.1.winding = W_common - 4 * Real.pi / 3 ∧
        (pairInvol hv_ne γ).1.winding = W_common + 4 * Real.pi / 3) ∨
       (k = (fin3_other jj).2 ∧ pairExitIdx hv_ne γ = (fin3_other jj).1 ∧
        γ.1.winding = W_common + 4 * Real.pi / 3 ∧
        (pairInvol hv_ne γ).1.winding = W_common - 4 * Real.pi / 3)) ∧
      (pairInvol hv_ne γ).1.len = γ.1.len := by
  obtain ⟨W, jj, hcases, hlen⟩ := pair_winding_relation_geom_raw hv hv_ne γ
  set c := hexHeadTurn hexOrigin γ.1.fullSupport with hc
  have h1 : γ.1.winding = c + γ.1.rawWinding := γ.1.winding_eq
  have h2 : (pairInvol hv_ne γ).1.winding
      = c + (pairInvol hv_ne γ).1.rawWinding := by
    rw [FreshTrail.winding_eq, hc,
      hexHeadTurn_congr hexOrigin (pair_fullSupport_take_two hv hv_ne γ)]
  refine ⟨W + c, jj, ?_, hlen⟩
  rcases hcases with ⟨ha, hb, hx, hy⟩ | ⟨ha, hb, hx, hy⟩
  · exact Or.inl ⟨ha, hb, by rw [h1, hx]; ring, by rw [h2, hy]; ring⟩
  · exact Or.inr ⟨ha, hb, by rw [h1, hx]; ring, by rw [h2, hy]; ring⟩

end
