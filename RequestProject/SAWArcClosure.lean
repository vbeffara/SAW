/-
# Closing a simple arc by a polyline around the strip

`RequestProject.SAWArcPolygon` settles the `α` family of exits of a
configuration: there the exit point embeds onto the line `re = 0`, the closing
*chord* back to `correctHexEmbed hexOrigin = 0` stays in that line, and the
embedded arc is already a simple closed polygon.

For the other three exit families (`β` on the right, `ε₁`/`ε₂` on the two
slanted sides) the chord from the exit point back to `0` would cut through the
strip.  This file provides the replacement: the arc is closed by a *polyline*
of two extra vertices,

  `q → A → B → 0`,   `A = q.re + i·s`,  `B = i·s`,   `s = ±M`,

where `M` is larger than the modulus of the imaginary part of every vertex of
the arc.  So one escapes vertically from the exit point `q` (upwards for
`s = M`, downwards for `s = -M`), travels horizontally at height `s` — above
(or below) everything — to the imaginary axis, and comes back down (up) to `0`
along the line `re = 0`, which is free of arc vertices because every vertex of
the arc except `0` lies in `re ≥ 1`.

The escape segment `[q, A]` is the delicate one.  It is kept off the arc by a
*separating linear functional* `g z = c·z.re + d·z.im`, assumed to be strictly
maximised on the arc at the exit point `q`, and to increase in the escape
direction (`0 < s·d`).  Every point of `[q, A]` then has `g ≥ g q`, while every
point of an arc edge avoiding `q` has `g < g q`.

Applied to the honeycomb strip:

* `β` (right exit): `g = re + ε·im` for small `ε > 0`, escape upwards;
* `ε₂` (upper exit): `g = im - re/√3` (constant on the slanted sides of the
  strip), escape upwards;
* `ε₁` (lower exit): `g = re/√3 - im`, escape downwards.

The output is the exact turning of the arc,

  `polyWind V = s/M·(π/2) - arg (i·s / (q - pen))`,

`pen` being the vertex of the arc before `q`; combined with the (at most two)
possible values of the incoming direction `q - pen` in each family, this gives
the boundary winding bound `|W| ≤ π`.
-/

import RequestProject.Imports
import RequestProject.SAWArcPolygon

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

namespace ArcClosure

/-- The first extra vertex: escape vertically from `q` to height `h`. -/
def escA (q : ℂ) (h : ℝ) : ℂ := (q.re : ℂ) + (h : ℝ) * Complex.I

/-- The second extra vertex: travel horizontally to the imaginary axis. -/
def escB (h : ℝ) : ℂ := (h : ℝ) * Complex.I

@[simp] lemma escA_re (q : ℂ) (h : ℝ) : (escA q h).re = q.re := by simp [escA]
@[simp] lemma escA_im (q : ℂ) (h : ℝ) : (escA q h).im = h := by simp [escA]
@[simp] lemma escB_re (h : ℝ) : (escB h).re = 0 := by simp [escB]
@[simp] lemma escB_im (h : ℝ) : (escB h).im = h := by simp [escB]

/-- The closed polygon: the arc `V` followed by the two escape vertices. -/
def closedPoly (V : List ℂ) (q : ℂ) (h : ℝ) : List ℂ := V ++ [escA q h, escB h]

/-- The hypotheses under which the closure works.  `V` is the embedded arc,
running from `0` (via `1`) to the exit point `q`, with `pen` the vertex before
`q`; `g z = c·z.re + d·z.im` is the separating functional and `s` the escape
height. -/
structure ClosureHyp (V : List ℂ) (q pen : ℂ) (c d s : ℝ) : Prop where
  three : 3 ≤ V.length
  nodup : V.Nodup
  head : V.head? = some 0
  second : V[1]? = some 1
  last : V.getLast? = some q
  penult : V[V.length - 2]? = some pen
  /-- every vertex of the arc other than its initial one is in the half plane `re ≥ 1` -/
  re_ge : ∀ y ∈ V, y ≠ 0 → 1 ≤ y.re
  /-- the escape height dominates the arc -/
  im_lt : ∀ y ∈ V, |y.im| < |s|
  /-- the arc is simple -/
  arc_disj : ∀ i j, ∀ (hi : i + 1 < V.length) (hj : j + 1 < V.length),
      V[i]'(by omega) ≠ V[j]'(by omega) → V[i]'(by omega) ≠ V[j+1] →
      V[i+1] ≠ V[j]'(by omega) → V[i+1] ≠ V[j+1] →
      Disjoint (segment ℝ (V[i]'(by omega)) (V[i+1]))
        (segment ℝ (V[j]'(by omega)) (V[j+1]))
  /-- the arc turns at every one of its interior vertices -/
  nondeg : polyNondeg V
  /-- the escape direction is a direction in which `g` increases -/
  esc : 0 < s * d
  /-- `g` is strictly maximised on the arc at the exit point -/
  sep : ∀ y ∈ V, y ≠ q → c * y.re + d * y.im < c * q.re + d * q.im

variable {V : List ℂ} {q pen : ℂ} {c d s : ℝ}

/-! ## Elementary consequences of the hypotheses -/

lemma ClosureHyp.s_ne (h : ClosureHyp V q pen c d s) : s ≠ 0 := by
  intro hs
  have h0 : (0 : ℂ) ∈ V := List.mem_of_mem_head? h.head
  have := h.im_lt 0 h0
  rw [hs] at this
  simp at this

lemma ClosureHyp.getElem_zero (h : ClosureHyp V q pen c d s) :
    V[0]'(by have := h.three; omega) = 0 := by
  have := h.head
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := h.three; omega)] at this
  exact Option.some_injective _ this

lemma ClosureHyp.getElem_one (h : ClosureHyp V q pen c d s) :
    V[1]'(by have := h.three; omega) = 1 := by
  have := h.second
  rw [List.getElem?_eq_getElem (by have := h.three; omega)] at this
  exact Option.some_injective _ this

lemma ClosureHyp.getElem_last (h : ClosureHyp V q pen c d s) :
    V[V.length - 1]'(by have := h.three; omega) = q := by
  have h1 := h.last
  rw [List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by have := h.three; omega)] at h1
  exact Option.some_injective _ h1

lemma ClosureHyp.getElem_penult (h : ClosureHyp V q pen c d s) :
    V[V.length - 2]'(by have := h.three; omega) = pen := by
  have h1 := h.penult
  rw [List.getElem?_eq_getElem (by have := h.three; omega)] at h1
  exact Option.some_injective _ h1

lemma ClosureHyp.q_mem (h : ClosureHyp V q pen c d s) : q ∈ V := by
  rw [← h.getElem_last]; exact List.getElem_mem _

lemma ClosureHyp.q_ne_zero (h : ClosureHyp V q pen c d s) : q ≠ 0 := by
  intro hq
  have h3 := h.three
  have h0 : V[0]'(by omega) = V[V.length - 1]'(by omega) := by
    rw [h.getElem_zero, h.getElem_last, hq]
  have := (h.nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).1 h0
  omega

lemma ClosureHyp.q_re_ge (h : ClosureHyp V q pen c d s) : 1 ≤ q.re :=
  h.re_ge q h.q_mem h.q_ne_zero

/-- The escape step `s - q.im` has the sign of the escape height. -/
lemma ClosureHyp.t_mul_s_pos (h : ClosureHyp V q pen c d s) : 0 < (s - q.im) * s := by
  have hsne := h.s_ne
  have hlt : |q.im| < |s| := h.im_lt q h.q_mem
  obtain ⟨hl1, hl2⟩ := abs_lt.1 hlt
  rcases lt_or_gt_of_ne hsne with hs | hs
  · rw [abs_of_neg hs] at hl1
    nlinarith
  · rw [abs_of_pos hs] at hl2
    nlinarith

/-- Every vertex of the arc is bounded in modulus of imaginary part, strictly. -/
lemma ClosureHyp.im_lt_abs (h : ClosureHyp V q pen c d s) {y : ℂ} (hy : y ∈ V) :
    |y.im| < |s| := h.im_lt y hy

/-! ## Separating linear functionals

Everything about the closure is proved with one tool: a real-linear functional
`z ↦ cc·z.re + dd·z.im` which is `< κ` on one segment and `≥ κ` on the other. -/

lemma lin_lt_of_mem_segment {a b z : ℂ} {cc dd κ : ℝ}
    (ha : cc * a.re + dd * a.im < κ) (hb : cc * b.re + dd * b.im < κ)
    (hz : z ∈ segment ℝ a b) : cc * z.re + dd * z.im < κ := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have hre : (u • a + v • b).re = u * a.re + v * b.re := by simp
  have him : (u • a + v • b).im = u * a.im + v * b.im := by simp
  rw [hre, him]
  have hexp : cc * (u * a.re + v * b.re) + dd * (u * a.im + v * b.im)
      = u * (cc * a.re + dd * a.im) + v * (cc * b.re + dd * b.im) := by ring
  rw [hexp]
  have hk : u * κ + v * κ = κ := by rw [← add_mul, huv, one_mul]
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · have hv1 : v = 1 := by rw [← hu0] at huv; linarith
    rw [← hu0, hv1]
    simpa using hb
  · have h1 : u * (cc * a.re + dd * a.im) < u * κ := by nlinarith
    have h2 : v * (cc * b.re + dd * b.im) ≤ v * κ := mul_le_mul_of_nonneg_left hb.le hv
    linarith

lemma lin_le_of_mem_segment {a b z : ℂ} {cc dd κ : ℝ}
    (ha : κ ≤ cc * a.re + dd * a.im) (hb : κ ≤ cc * b.re + dd * b.im)
    (hz : z ∈ segment ℝ a b) : κ ≤ cc * z.re + dd * z.im := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have hre : (u • a + v • b).re = u * a.re + v * b.re := by simp
  have him : (u • a + v • b).im = u * a.im + v * b.im := by simp
  rw [hre, him]
  have hexp : cc * (u * a.re + v * b.re) + dd * (u * a.im + v * b.im)
      = u * (cc * a.re + dd * a.im) + v * (cc * b.re + dd * b.im) := by ring
  rw [hexp]
  have hk : u * κ + v * κ = κ := by rw [← add_mul, huv, one_mul]
  have h1 : u * κ ≤ u * (cc * a.re + dd * a.im) := mul_le_mul_of_nonneg_left ha hu
  have h2 : v * κ ≤ v * (cc * b.re + dd * b.im) := mul_le_mul_of_nonneg_left hb hv
  linarith

/-- Two segments separated by a level line of a linear functional are
disjoint. -/
lemma disjoint_segments_of_lin {a b u v : ℂ} {cc dd κ : ℝ}
    (ha : cc * a.re + dd * a.im < κ) (hb : cc * b.re + dd * b.im < κ)
    (hu : κ ≤ cc * u.re + dd * u.im) (hv : κ ≤ cc * v.re + dd * v.im) :
    Disjoint (segment ℝ a b) (segment ℝ u v) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 := lin_lt_of_mem_segment ha hb hz1
  have h2 := lin_le_of_mem_segment hu hv hz2
  linarith

/-! ## Indexing the closed polygon -/

@[simp] lemma closedPoly_length (V : List ℂ) (q : ℂ) (s : ℝ) :
    (closedPoly V q s).length = V.length + 2 := by simp [closedPoly]

lemma closedPoly_getElem_arc (V : List ℂ) (q : ℂ) (s : ℝ) (k : ℕ) (hk : k < V.length) :
    (closedPoly V q s)[k]'(by simp; omega) = V[k] :=
  List.getElem_append_left hk

lemma closedPoly_getElem_A (V : List ℂ) (q : ℂ) (s : ℝ) :
    (closedPoly V q s)[V.length]'(by simp) = escA q s := by
  have h : (closedPoly V q s)[V.length]? = some (escA q s) := by
    simp [closedPoly]
  rw [List.getElem?_eq_getElem (by simp)] at h
  exact Option.some_injective _ h

lemma closedPoly_getElem_B (V : List ℂ) (q : ℂ) (s : ℝ) :
    (closedPoly V q s)[V.length + 1]'(by simp) = escB s := by
  have h : (closedPoly V q s)[V.length + 1]? = some (escB s) := by
    simp [closedPoly]
  rw [List.getElem?_eq_getElem (by simp)] at h
  exact Option.some_injective _ h

/-! ## Arguments of purely imaginary numbers -/

lemma neg_real_div_I_mul (a t : ℝ) (ht : t ≠ 0) :
    ((-a : ℝ) : ℂ) / (Complex.I * (t : ℂ)) = Complex.I * ((a / t : ℝ) : ℂ) := by
  have ht' : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma I_mul_div_real (x y : ℝ) :
    (Complex.I * (x : ℂ)) / ((y : ℝ) : ℂ) = Complex.I * ((x / y : ℝ) : ℂ) := by
  push_cast
  ring

lemma arg_I_mul_real (x : ℝ) (hx : x ≠ 0) :
    Complex.arg (Complex.I * (x : ℂ)) = if 0 < x then Real.pi / 2 else -(Real.pi / 2) := by
  have hre : (Complex.I * (x : ℂ)).re = 0 := by simp
  have him : (Complex.I * (x : ℂ)).im = x := by simp
  by_cases h : 0 < x
  · rw [if_pos h]
    exact Complex.arg_eq_pi_div_two_iff.2 ⟨hre, by rw [him]; exact h⟩
  · rw [if_neg h]
    exact Complex.arg_eq_neg_pi_div_two_iff.2
      ⟨hre, by rw [him]; exact lt_of_le_of_ne (not_lt.1 h) hx⟩

/-! ## The polygon is simple -/

/-- The two escape vertices are new. -/
lemma closure_escA_not_mem (h : ClosureHyp V q pen c d s) : escA q s ∉ V := by
  intro hmem
  have := h.im_lt _ hmem
  simp only [escA_im] at this
  exact lt_irrefl _ this

lemma closure_escB_not_mem (h : ClosureHyp V q pen c d s) : escB s ∉ V := by
  intro hmem
  have := h.im_lt _ hmem
  simp only [escB_im] at this
  exact lt_irrefl _ this

lemma closure_escA_ne_escB (h : ClosureHyp V q pen c d s) : escA q s ≠ escB s := by
  intro hc
  have hre : q.re = 0 := by
    have := congrArg Complex.re hc
    simpa using this
  have := h.q_re_ge
  linarith

/-- The closed polygon has no repeated vertex. -/
lemma closure_nodup (h : ClosureHyp V q pen c d s) : (closedPoly V q s).Nodup := by
  have hA := closure_escA_not_mem h
  have hB := closure_escB_not_mem h
  have hAB := closure_escA_ne_escB h
  have : (V ++ [escA q s, escB s]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h.nodup, by simp [hAB], ?_⟩
    intro x hx y hy
    have hcase : y = escA q s ∨ y = escB s := by simpa using hy
    rcases hcase with rfl | rfl
    · exact fun hc => hA (hc ▸ hx)
    · exact fun hc => hB (hc ▸ hx)
  exact this

/-- **Classification of the edges of the closed polygon**: an edge of the arc,
the escape segment, the horizontal return, or the descent along `re = 0`. -/
lemma closure_edge_classify (h : ClosureHyp V q pen c d s) (k : ℕ)
    (hk : k < (closedPoly V q s).length) :
    (∃ i, ∃ hi : i + 1 < V.length,
        (closedPoly V q s)[k] = V[i]'(by omega) ∧
        (closedPoly V q s)[(k+1) % (closedPoly V q s).length]'(Nat.mod_lt _ (by simp))
          = V[i+1]'hi)
    ∨ ((closedPoly V q s)[k] = q ∧
        (closedPoly V q s)[(k+1) % (closedPoly V q s).length]'(Nat.mod_lt _ (by simp))
          = escA q s)
    ∨ ((closedPoly V q s)[k] = escA q s ∧
        (closedPoly V q s)[(k+1) % (closedPoly V q s).length]'(Nat.mod_lt _ (by simp))
          = escB s)
    ∨ ((closedPoly V q s)[k] = escB s ∧
        (closedPoly V q s)[(k+1) % (closedPoly V q s).length]'(Nat.mod_lt _ (by simp))
          = 0) := by
  have hn := h.three
  have hlen : (closedPoly V q s).length = V.length + 2 := by simp
  rw [hlen] at hk
  by_cases hk1 : k + 1 < V.length
  · left
    refine ⟨k, hk1, ?_, ?_⟩
    · exact closedPoly_getElem_arc V q s k (by omega)
    · have hmod : (k + 1) % (closedPoly V q s).length = k + 1 := by
        rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      exact closedPoly_getElem_arc V q s (k + 1) hk1
  · by_cases hk2 : k = V.length - 1
    · right; left
      subst hk2
      constructor
      · rw [closedPoly_getElem_arc V q s _ (by omega)]
        exact h.getElem_last
      · have hmod : (V.length - 1 + 1) % (closedPoly V q s).length = V.length := by
          rw [hlen, show V.length - 1 + 1 = V.length from by omega]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        exact closedPoly_getElem_A V q s
    · by_cases hk3 : k = V.length
      · right; right; left
        subst hk3
        refine ⟨closedPoly_getElem_A V q s, ?_⟩
        have hmod : (V.length + 1) % (closedPoly V q s).length = V.length + 1 := by
          rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        exact closedPoly_getElem_B V q s
      · have hk4 : k = V.length + 1 := by omega
        right; right; right
        subst hk4
        refine ⟨closedPoly_getElem_B V q s, ?_⟩
        have hmod : (V.length + 1 + 1) % (closedPoly V q s).length = 0 := by
          rw [hlen]; exact Nat.mod_self _
        simp only [hmod]
        rw [closedPoly_getElem_arc V q s 0 (by omega)]
        exact h.getElem_zero

/-- The functional `g` increases strictly from `q` to the escape vertex `A`. -/
lemma closure_sep_escA (h : ClosureHyp V q pen c d s) :
    c * q.re + d * q.im ≤ c * (escA q s).re + d * (escA q s).im := by
  simp only [escA_re, escA_im]
  have h1 := h.esc
  have h2 := h.t_mul_s_pos
  have hd : 0 < d * (s - q.im) := by nlinarith [mul_pos h1 h2, sq_nonneg s]
  linarith

/-- Edges of the arc avoid the escape segment `[q, A]`. -/
lemma closure_disj_arc_escape (h : ClosureHyp V q pen c d s) {y z : ℂ}
    (hy : y ∈ V) (hz : z ∈ V) (hyq : y ≠ q) (hzq : z ≠ q) :
    Disjoint (segment ℝ y z) (segment ℝ q (escA q s)) :=
  disjoint_segments_of_lin (κ := c * q.re + d * q.im) (h.sep y hy hyq) (h.sep z hz hzq)
    (le_refl _) (closure_sep_escA h)

/-- Edges of the arc avoid the horizontal return `[A, B]`, which runs above (or
below) everything. -/
lemma closure_disj_arc_horiz (h : ClosureHyp V q pen c d s) {y z : ℂ}
    (hy : y ∈ V) (hz : z ∈ V) :
    Disjoint (segment ℝ y z) (segment ℝ (escA q s) (escB s)) := by
  set sgn : ℝ := if 0 < s then 1 else -1 with hsgndef
  have hsne := h.s_ne
  have habs : ∀ x : ℝ, sgn * x ≤ |x| := by
    intro x
    rw [hsgndef]
    by_cases hp : 0 < s
    · simp only [if_pos hp, one_mul]; exact le_abs_self x
    · simp only [if_neg hp]
      have := neg_abs_le x
      linarith
  have hss : sgn * s = |s| := by
    rw [hsgndef]
    by_cases hp : 0 < s
    · simp only [if_pos hp, one_mul]; exact (abs_of_pos hp).symm
    · have hs' : s < 0 := lt_of_le_of_ne (not_lt.1 hp) hsne
      simp only [if_neg hp]
      rw [abs_of_neg hs']
      ring
  refine disjoint_segments_of_lin (cc := 0) (dd := sgn) (κ := |s|) ?_ ?_ ?_ ?_
  · simpa using lt_of_le_of_lt (habs y.im) (h.im_lt y hy)
  · simpa using lt_of_le_of_lt (habs z.im) (h.im_lt z hz)
  · simp only [escA_im, zero_mul, zero_add]
    exact le_of_eq hss.symm
  · simp only [escB_im, zero_mul, zero_add]
    exact le_of_eq hss.symm

/-- The descent `[B, 0]` along the imaginary axis avoids the arc. -/
lemma closure_disj_arc_descent (h : ClosureHyp V q pen c d s) {y z : ℂ}
    (hy : y ∈ V) (hz : z ∈ V) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    Disjoint (segment ℝ (escB s) 0) (segment ℝ y z) := by
  refine disjoint_segments_of_lin (cc := 1) (dd := 0) (κ := 1) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simpa using h.re_ge y hy hy0
  · simpa using h.re_ge z hz hz0

/-- The descent `[B, 0]` avoids the escape segment `[q, A]`. -/
lemma closure_disj_escape_descent (h : ClosureHyp V q pen c d s) :
    Disjoint (segment ℝ (escB s) 0) (segment ℝ q (escA q s)) := by
  refine disjoint_segments_of_lin (cc := 1) (dd := 0) (κ := 1) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simpa using h.q_re_ge
  · simpa using h.q_re_ge

/-- **The closed polygon is simple.** -/
theorem closure_polygonSimple (h : ClosureHyp V q pen c d s) :
    PolygonSimple (closedPoly V q s) := by
  refine ⟨closure_nodup h, ?_⟩
  intro e₁ he₁ e₂ he₂ h11 h12 h21 h22
  obtain ⟨i, hi, rfl⟩ := (HexArea.mem_closedEdges_iff_getElem _ e₁).mp he₁
  obtain ⟨j, hj, rfl⟩ := (HexArea.mem_closedEdges_iff_getElem _ e₂).mp he₂
  simp only at h11 h12 h21 h22 ⊢
  rcases closure_edge_classify h i hi with
      ⟨i', hi', e1a, e1b⟩ | ⟨e1a, e1b⟩ | ⟨e1a, e1b⟩ | ⟨e1a, e1b⟩
  · rcases closure_edge_classify h j hj with
        ⟨j', hj', e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact h.arc_disj i' j' hi' hj' h11 h12 h21 h22
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact closure_disj_arc_escape h (List.getElem_mem _) (List.getElem_mem _) h11 h21
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact closure_disj_arc_horiz h (List.getElem_mem _) (List.getElem_mem _)
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact (closure_disj_arc_descent h (List.getElem_mem _) (List.getElem_mem _)
        h12 h22).symm
  · rcases closure_edge_classify h j hj with
        ⟨j', hj', e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact (closure_disj_arc_escape h (List.getElem_mem _) (List.getElem_mem _)
        (Ne.symm h11) (Ne.symm h12)).symm
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h11
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h21
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact (closure_disj_escape_descent h).symm
  · rcases closure_edge_classify h j hj with
        ⟨j', hj', e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact (closure_disj_arc_horiz h (List.getElem_mem _) (List.getElem_mem _)).symm
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h12
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h11
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h21
  · rcases closure_edge_classify h j hj with
        ⟨j', hj', e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact closure_disj_arc_descent h (List.getElem_mem _) (List.getElem_mem _)
        (Ne.symm h21) (Ne.symm h22)
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact closure_disj_escape_descent h
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h12
    · simp only [e1a, e1b, e2a, e2b] at h11 h12 h21 h22 ⊢
      exact absurd rfl h11

/-! ## Non-degeneracy -/

/-- **The closed polygon has no straight or reversing corner.** -/
theorem closure_nondeg (h : ClosureHyp V q pen c d s)
    (hq : HexArea.cross (q - pen) (Complex.I * (s : ℂ)) ≠ 0) :
    polyNondeg (closedPoly V q s ++
      [(closedPoly V q s)[0]'(by
        have := h.three; simp [closedPoly]),
       (closedPoly V q s)[1]'(by
        have := h.three; simp [closedPoly])]) := by
  have hn := h.three
  have hsne := h.s_ne
  have hqre : (0:ℝ) < q.re := lt_of_lt_of_le zero_lt_one h.q_re_ge
  have hts : 0 < (s - q.im) * s := h.t_mul_s_pos
  set t : ℝ := s - q.im with htdef
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at hts
    simp at hts
  have hAq : escA q s - q = Complex.I * ((t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escA, htdef]
  have hBA : escB s - escA q s = ((-q.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escA, escB]
  have hB0 : (0 : ℂ) - escB s = Complex.I * ((-s : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escB]
  have hpre : (q - pen).re ≠ 0 := by
    intro h0
    exact hq (by simp [HexArea.cross, h0])
  -- non-degeneracy of the arc followed by the two escape vertices
  have hc1 : HexArea.cross (V[V.length-1]'(by omega) - V[V.length-2]'(by omega))
      (escA q s - V[V.length-1]'(by omega)) ≠ 0 := by
    rw [h.getElem_last, h.getElem_penult, hAq]
    have he : HexArea.cross (q - pen) (Complex.I * ((t : ℝ) : ℂ)) = (q - pen).re * t := by
      simp [HexArea.cross]
    rw [he]
    exact mul_ne_zero hpre htne
  have hc2 : HexArea.cross (escA q s - V[V.length-1]'(by omega))
      (escB s - escA q s) ≠ 0 := by
    rw [h.getElem_last, hAq, hBA]
    have he : HexArea.cross (Complex.I * ((t : ℝ) : ℂ)) (((-q.re : ℝ) : ℂ)) = t * q.re := by
      simp [HexArea.cross]
    rw [he]
    exact mul_ne_zero htne (ne_of_gt hqre)
  have hP : polyNondeg (closedPoly V q s) :=
    polyNondeg_append_two V (escA q s) (escB s) (by omega) h.nondeg hc1 hc2
  -- the two remaining corners
  have hPlen : (closedPoly V q s).length = V.length + 2 := by simp
  have hP0 : (closedPoly V q s)[0]'(by simp) = 0 := by
    rw [closedPoly_getElem_arc V q s 0 (by omega), h.getElem_zero]
  have hP1 : (closedPoly V q s)[1]'(by simp) = 1 := by
    rw [closedPoly_getElem_arc V q s 1 (by omega), h.getElem_one]
  have hPn1 : (closedPoly V q s)[(closedPoly V q s).length - 1]'(by simp) = escB s := by
    simp only [hPlen, show V.length + 2 - 1 = V.length + 1 from rfl]
    exact closedPoly_getElem_B V q s
  have hPn2 : (closedPoly V q s)[(closedPoly V q s).length - 2]'(by simp) = escA q s := by
    simp only [hPlen, show V.length + 2 - 2 = V.length from rfl]
    exact closedPoly_getElem_A V q s
  have hc3 : HexArea.cross
      ((closedPoly V q s)[(closedPoly V q s).length-1]'(by simp)
        - (closedPoly V q s)[(closedPoly V q s).length-2]'(by simp))
      ((closedPoly V q s)[0]'(by simp)
        - (closedPoly V q s)[(closedPoly V q s).length-1]'(by simp)) ≠ 0 := by
    rw [hPn1, hPn2, hP0, hBA, hB0]
    have he : HexArea.cross (((-q.re : ℝ) : ℂ)) (Complex.I * ((-s : ℝ) : ℂ)) = q.re * s := by
      simp [HexArea.cross]
    rw [he]
    exact mul_ne_zero (ne_of_gt hqre) hsne
  have hc4 : HexArea.cross
      ((closedPoly V q s)[0]'(by simp)
        - (closedPoly V q s)[(closedPoly V q s).length-1]'(by simp))
      ((closedPoly V q s)[1]'(by simp) - (closedPoly V q s)[0]'(by simp)) ≠ 0 := by
    rw [hPn1, hP0, hP1, hB0]
    have he : HexArea.cross (Complex.I * ((-s : ℝ) : ℂ)) ((1 : ℂ) - 0) = s := by
      simp [HexArea.cross]
    rw [he]
    exact hsne
  exact polyNondeg_append_two (closedPoly V q s) _ _
    (by simp only [closedPoly_length]; omega) hP hc3 hc4

/-! ## Orientation -/

/-- **The orientation of the closed polygon is the sign of the escape
direction**: closing over the top gives a counterclockwise polygon, closing
underneath a clockwise one. -/
theorem closure_orientation (h : ClosureHyp V q pen c d s) :
    (0 < HexArea.shoelace2 (closedPoly V q s)) ↔ 0 < s := by
  classical
  have hn := h.three
  have hsne := h.s_ne
  have hqre : (0:ℝ) < q.re := lt_of_lt_of_le zero_lt_one h.q_re_ge
  -- write the arc as `0 :: 1 :: R`
  obtain ⟨a, b, R, hVeq⟩ : ∃ a b R, V = a :: b :: R := by
    match V, hn with
    | a :: b :: R, _ => exact ⟨a, b, R, rfl⟩
  have ha : a = 0 := by
    have := h.head; rw [hVeq] at this; simpa using this
  have hb : b = 1 := by
    have := h.second; rw [hVeq] at this; simpa using this
  subst ha; subst hb
  have hcons : closedPoly V q s = 0 :: 1 :: (R ++ [escA q s, escB s]) := by
    rw [closedPoly, hVeq]; simp
  -- the direction in which `0` is extreme
  set sgn : ℝ := if 0 < s then 1 else -1 with hsgndef
  set K : ℝ := 1 + ((closedPoly V q s).map (fun y => |y.im|)).sum with hKdef
  have hnn : ∀ x ∈ (closedPoly V q s).map (fun y : ℂ => |y.im|), (0:ℝ) ≤ x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact abs_nonneg _
  have hK1 : 1 ≤ K := by
    have := List.sum_nonneg hnn
    rw [hKdef]; linarith
  set dd : ℂ := ⟨K, sgn⟩ with hdddef
  have hcdot : ∀ w : ℂ, HexArea.cdot dd w = w.re * K + w.im * sgn := by
    intro w
    simp [HexArea.cdot, Complex.mul_re, hdddef]
  have hsgnabs : ∀ x : ℝ, -|x| ≤ x * sgn := by
    intro x
    rw [hsgndef]
    by_cases hp : 0 < s
    · simp only [if_pos hp, mul_one]; exact neg_abs_le x
    · simp only [if_neg hp]; have := le_abs_self x; linarith
  have hssgn : 0 < s * sgn := by
    rw [hsgndef]
    by_cases hp : 0 < s
    · simp only [if_pos hp, mul_one]; exact hp
    · have hs' : s < 0 := lt_of_le_of_ne (not_lt.1 hp) hsne
      simp only [if_neg hp]; nlinarith
  have hposd : ∀ y ∈ closedPoly V q s, y ≠ 0 → 0 < HexArea.cdot dd (y - 0) := by
    intro y hy hy0
    have hyim : |y.im| ≤ K - 1 := by
      have hmem : |y.im| ∈ (closedPoly V q s).map (fun y : ℂ => |y.im|) := List.mem_map_of_mem hy
      have := List.single_le_sum hnn _ hmem
      rw [hKdef]; linarith
    simp only [sub_zero, hcdot]
    have hmemsplit : y ∈ V ∨ y = escA q s ∨ y = escB s := by
      have : y ∈ V ++ [escA q s, escB s] := hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    rcases hmemsplit with hyV | hyA | hyB
    · have hre1 : 1 ≤ y.re := h.re_ge y hyV hy0
      have h1 : K ≤ y.re * K := le_mul_of_one_le_left (by linarith) hre1
      have h2 : -(K - 1) ≤ y.im * sgn := le_trans (by linarith) (hsgnabs y.im)
      linarith
    · rw [hyA]
      simp only [escA_re, escA_im]
      have h1 : K ≤ q.re * K := le_mul_of_one_le_left (by linarith) h.q_re_ge
      linarith
    · rw [hyB]
      simp only [escB_re, escB_im, zero_mul, zero_add]
      exact hssgn
  have hlast : (closedPoly V q s).getLast? = some (escB s) := by
    simp [closedPoly]
  have hX : HexArea.cross (escB s - 0) ((1:ℂ) - 0) ≠ 0 := by
    have : HexArea.cross (escB s - 0) ((1:ℂ) - 0) = -s := by
      simp [HexArea.cross]
    rw [this]
    simpa using hsne
  have hmain := HexArea.extreme_corner_orient_final 0 1 (escB s) dd (R ++ [escA q s, escB s])
    (by rw [← hcons]; simp only [closedPoly_length]; omega)
    (by rw [← hcons]; exact closure_polygonSimple h)
    (by rw [← hcons]; exact hlast)
    (by rw [← hcons]; exact hposd) hX
  rw [← hcons] at hmain
  rw [hmain]
  have hc : HexArea.cross ((0:ℂ) - escB s) ((1:ℂ) - 0) = s := by
    simp [HexArea.cross]
  rw [hc]

/-! ## The turning of the arc -/

/-- **The turning of the arc**, read off from the Umlaufsatz for the closed
polygon: three of the four closing turns are right angles of the sign of the
escape direction, and the fourth is the turn at the exit point. -/
theorem closure_winding (h : ClosureHyp V q pen c d s)
    (hq : HexArea.cross (q - pen) (Complex.I * (s : ℂ)) ≠ 0) :
    polyWind V = (if 0 < s then Real.pi / 2 else -(Real.pi / 2))
      - Complex.arg (Complex.I * (s : ℂ) / (q - pen)) := by
  have hn := h.three
  have hsne := h.s_ne
  have hqre : (0:ℝ) < q.re := lt_of_lt_of_le zero_lt_one h.q_re_ge
  set t : ℝ := s - q.im with htdef
  have hts : 0 < t * s := h.t_mul_s_pos
  have htne : t ≠ 0 := by intro h0; rw [h0] at hts; simp at hts
  -- the sign of a purely imaginary turn
  have key : ∀ x : ℝ, 0 < x * s →
      Complex.arg (Complex.I * (x : ℂ)) = if 0 < s then Real.pi / 2 else -(Real.pi / 2) := by
    intro x hx
    have hxne : x ≠ 0 := by rintro rfl; simp at hx
    rw [arg_I_mul_real x hxne]
    by_cases hs : 0 < s
    · rw [if_pos hs, if_pos (by nlinarith : 0 < x)]
    · have hs' : s < 0 := lt_of_le_of_ne (not_lt.1 hs) hsne
      rw [if_neg hs, if_neg (by intro hxp; nlinarith)]
  -- the geometry of the two escape vertices
  have hAq : escA q s - q = Complex.I * ((t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escA, htdef]
  have hBA : escB s - escA q s = ((-q.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escA, escB]
  have hB0 : (0 : ℂ) - escB s = Complex.I * ((-s : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [escB]
  -- the closed polygon and its last two vertices
  have hPlen : (closedPoly V q s).length = V.length + 2 := by simp
  have hP0 : (closedPoly V q s)[0]'(by simp) = 0 := by
    rw [closedPoly_getElem_arc V q s 0 (by omega), h.getElem_zero]
  have hP1 : (closedPoly V q s)[1]'(by simp) = 1 := by
    rw [closedPoly_getElem_arc V q s 1 (by omega), h.getElem_one]
  have hPn1 : (closedPoly V q s)[(closedPoly V q s).length - 1]'(by simp) = escB s := by
    simp only [hPlen, show V.length + 2 - 1 = V.length + 1 from rfl]
    exact closedPoly_getElem_B V q s
  have hPn2 : (closedPoly V q s)[(closedPoly V q s).length - 2]'(by simp) = escA q s := by
    simp only [hPlen, show V.length + 2 - 2 = V.length from rfl]
    exact closedPoly_getElem_A V q s
  -- the Umlaufsatz for the closed polygon
  have hum := polygon_umlaufsatz_final (closedPoly V q s) (by simp only [closedPoly_length]; omega)
    (closure_polygonSimple h) (closure_nondeg h hq)
  simp only [closure_orientation h] at hum
  -- split the two closings
  have hsplit1 := polyWind_append_two V (by omega) (escA q s) (escB s)
  rw [h.getElem_last, h.getElem_penult] at hsplit1
  have hsplit2 := polyWind_append_two (closedPoly V q s) (by simp only [closedPoly_length]; omega)
    ((closedPoly V q s)[0]'(by simp)) ((closedPoly V q s)[1]'(by simp))
  rw [hPn1, hPn2, hP0, hP1] at hsplit2
  have hPV : polyWind (closedPoly V q s) = polyWind V
      + Complex.arg ((escA q s - q) / (q - pen))
      + Complex.arg ((escB s - escA q s) / (escA q s - q)) := hsplit1
  -- the three right-angled closing turns
  have ht2 : Complex.arg ((escB s - escA q s) / (escA q s - q))
      = if 0 < s then Real.pi / 2 else -(Real.pi / 2) := by
    rw [hBA, hAq, neg_real_div_I_mul q.re t htne]
    refine key _ ?_
    rcases lt_or_gt_of_ne hsne with hs | hs
    · have ht0 : t < 0 := by nlinarith
      have : q.re / t < 0 := div_neg_of_pos_of_neg hqre ht0
      nlinarith
    · have ht0 : 0 < t := by nlinarith
      have : 0 < q.re / t := div_pos hqre ht0
      nlinarith
  have ht3 : Complex.arg ((0 - escB s) / (escB s - escA q s))
      = if 0 < s then Real.pi / 2 else -(Real.pi / 2) := by
    rw [hB0, hBA, I_mul_div_real]
    refine key _ ?_
    rw [neg_div_neg_eq]
    have hss : 0 < s * s := mul_self_pos.2 hsne
    have : 0 < s * s / q.re := div_pos hss hqre
    calc (0:ℝ) < s * s / q.re := this
      _ = s / q.re * s := by ring
  have ht4 : Complex.arg ((1 - 0) / (0 - escB s))
      = if 0 < s then Real.pi / 2 else -(Real.pi / 2) := by
    have hz : ((1 : ℂ) - 0) / (0 - escB s) = Complex.I * ((1 / s : ℝ) : ℂ) := by
      rw [hB0]
      have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsne
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
    rw [hz]
    refine key _ ?_
    rw [one_div, inv_mul_cancel₀ hsne]
    exact zero_lt_one
  -- the turn at the exit point
  have ht1 : Complex.arg ((escA q s - q) / (q - pen))
      = Complex.arg (Complex.I * (s : ℂ) / (q - pen)) := by
    rw [hAq]
    have hfac : Complex.I * ((t : ℝ) : ℂ) / (q - pen)
        = ((t / s : ℝ) : ℂ) * (Complex.I * (s : ℂ) / (q - pen)) := by
      have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsne
      rw [mul_div_assoc']
      congr 1
      push_cast
      field_simp
    rw [hfac, Complex.arg_real_mul _ (by
      rcases lt_or_gt_of_ne hsne with hs | hs
      · have ht0 : t < 0 := by nlinarith
        exact div_pos_of_neg_of_neg ht0 hs
      · have ht0 : 0 < t := by nlinarith
        exact div_pos ht0 hs)]
  rw [ht1, ht2] at hPV
  rw [ht3, ht4, hPV] at hsplit2
  simp only [hP0, hP1] at hum
  rw [hsplit2] at hum
  by_cases hs : 0 < s
  · simp only [if_pos hs] at hum ⊢
    linarith
  · simp only [if_neg hs] at hum ⊢
    linarith

end ArcClosure

end
