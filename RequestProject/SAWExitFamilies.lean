/-
# The winding bound for the three remaining exit families

`RequestProject.SAWExitWinding` provides the two abstract bounds
`freshTrail_exit_bound_up` / `freshTrail_exit_bound_down`: a configuration
whose exit point `q` is strictly separated from the rest of its arc by a linear
functional `c·re + d·im`, and whose last mid-edge points in a compatible
direction, has `|γ.winding| ≤ π`.

This file supplies the separating functionals for the three exit families that
the direct chord of `RequestProject.SAWArcPolygon` cannot handle:

* `β`  — `next` a TRUE vertex with `x + y = -T` (right boundary).  The
  functional is `re + d·im` with `d > 0` tiny: the exit point embeds one full
  unit to the right of the whole strip (`re = 3T/2 + 1` against `re ≤ 3T/2`),
  and the small multiple of `im` only tilts the separating line slightly.
* `ε₂` — `next` a FALSE vertex with `x = L` (upper slanted side).  The
  functional is the slant `im - re/√3`, which on a vertex `(x, y, b)` takes the
  value `√3·x - b/√3`; the exit point has `x = L` and `b = 0`, every strip
  vertex has `√3·x - b/√3 < √3·L`.
* `ε₁` — `next` a TRUE vertex with `x = -L` (lower slanted side).  The
  functional is the opposite slant `re/√3 - im`, and the escape is downwards.

In each case the last mid-edge direction is one of the six lattice directions,
and the strip membership of `prev` rules out the one direction that would be
incompatible with the escape.

The `ε₂` family overlaps the `α` family (a FALSE vertex may have both `x = L`
and `x + y = 0`); in that degenerate case the exact left-exit value
`freshTrail_left_exit_winding` is used instead.
-/

import RequestProject.Imports
import RequestProject.SAWExitWinding

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

namespace ExitWinding

variable {T L : ℕ} {prev next : HexVertex}

/-! ## Membership of the exit point in the arc -/

lemma freshTrail_next_mem_arc (γ : FreshTrail T L prev next) : next ∈ γ.arc := by
  simp [FreshTrail.arc, FreshTrail.fullSupport]

lemma freshTrail_embed_mem_poly (γ : FreshTrail T L prev next) {v : HexVertex}
    (hv : v ∈ γ.arc) : correctHexEmbed v ∈ γ.poly :=
  List.mem_map_of_mem hv

/-! ## Elementary embedding computations -/

lemma embed_diff_re_one (u v : HexVertex) (hu : u.2.2 = false) (hv : v.2.2 = true)
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) :
    (correctHexEmbed v - correctHexEmbed u).re = 1 := by
  obtain ⟨x, y, b⟩ := u
  obtain ⟨x', y', b'⟩ := v
  simp only at hu hv h1 h2
  subst hu; subst hv; subst h1; subst h2
  rw [Complex.sub_re, embed_re, embed_re]
  norm_num

/-- The slant functional `im - re/√3` on a vertex. -/
lemma slant_val (v : HexVertex) :
    (-1 / Real.sqrt 3) * (correctHexEmbed v).re + 1 * (correctHexEmbed v).im
      = Real.sqrt 3 * (v.1 : ℝ) - (if v.2.2 then 1 else 0) / Real.sqrt 3 := by
  obtain ⟨x, y, b⟩ := v
  have h := embed_slant x y b
  simp only at h ⊢
  rw [show (-1 / Real.sqrt 3) * (correctHexEmbed (x, y, b)).re
      = -((correctHexEmbed (x, y, b)).re / Real.sqrt 3) by ring, one_mul]
  linarith [h]

/-- The opposite slant functional `re/√3 - im` on a vertex. -/
lemma slant_val' (v : HexVertex) :
    (1 / Real.sqrt 3) * (correctHexEmbed v).re + (-1) * (correctHexEmbed v).im
      = -(Real.sqrt 3 * (v.1 : ℝ)) + (if v.2.2 then 1 else 0) / Real.sqrt 3 := by
  have h := slant_val v
  have hrw : (1 / Real.sqrt 3) * (correctHexEmbed v).re + (-1) * (correctHexEmbed v).im
      = -((-1 / Real.sqrt 3) * (correctHexEmbed v).re + 1 * (correctHexEmbed v).im) := by
    ring
  rw [hrw, h]
  ring

/-! ## Bounds on the two slant functionals over the strip -/

lemma strip_slant_lt (T L : ℕ) (v : HexVertex) (hv : PaperFinStrip T L v) :
    Real.sqrt 3 * (v.1 : ℝ) - (if v.2.2 then 1 else 0) / Real.sqrt 3
      < Real.sqrt 3 * (L : ℝ) := by
  have h3 : (0:ℝ) < Real.sqrt 3 := sqrt3_pos
  have hinv : (0:ℝ) < 1 / Real.sqrt 3 := by positivity
  obtain ⟨x, y, b⟩ := v
  obtain ⟨-, hfin⟩ := hv
  cases b
  · simp only [Bool.false_eq_true, if_false] at hfin ⊢
    rw [zero_div, sub_zero]
    have hx : x ≤ (L:ℤ) - 1 := hfin.2
    have hx' : (x:ℝ) ≤ (L:ℝ) - 1 := by exact_mod_cast hx
    have : Real.sqrt 3 * (x:ℝ) ≤ Real.sqrt 3 * ((L:ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hx' h3.le
    linarith
  · simp only [if_true] at hfin ⊢
    have hx : x ≤ (L:ℤ) := hfin.2
    have hx' : (x:ℝ) ≤ (L:ℝ) := by exact_mod_cast hx
    have : Real.sqrt 3 * (x:ℝ) ≤ Real.sqrt 3 * (L:ℝ) :=
      mul_le_mul_of_nonneg_left hx' h3.le
    linarith

lemma strip_slant'_lt (T L : ℕ) (v : HexVertex) (hv : PaperFinStrip T L v) :
    -(Real.sqrt 3 * (v.1 : ℝ)) + (if v.2.2 then 1 else 0) / Real.sqrt 3
      < Real.sqrt 3 * (L : ℝ) + 1 / Real.sqrt 3 := by
  have h3 : (0:ℝ) < Real.sqrt 3 := sqrt3_pos
  have hinv : (0:ℝ) < 1 / Real.sqrt 3 := by positivity
  obtain ⟨x, y, b⟩ := v
  obtain ⟨-, hfin⟩ := hv
  cases b
  · simp only [Bool.false_eq_true, if_false] at hfin ⊢
    rw [zero_div, add_zero]
    have hx : -(L:ℤ) ≤ x := hfin.1
    have hx' : -(L:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
    have : Real.sqrt 3 * (-(L:ℝ)) ≤ Real.sqrt 3 * (x:ℝ) :=
      mul_le_mul_of_nonneg_left hx' h3.le
    linarith
  · simp only [if_true] at hfin ⊢
    have hx : -(L:ℤ) + 1 ≤ x := hfin.1
    have hx' : -(L:ℝ) + 1 ≤ (x:ℝ) := by exact_mod_cast hx
    have : Real.sqrt 3 * (-(L:ℝ) + 1) ≤ Real.sqrt 3 * (x:ℝ) :=
      mul_le_mul_of_nonneg_left hx' h3.le
    nlinarith

/-! ## The β family: exit through the right boundary -/

/-- At a right exit the previous vertex is the FALSE vertex of the same cell. -/
lemma right_exit_prev (hadj : hexGraph.Adj prev next) (hin : PaperFinStrip T L prev)
    (hnt : next.2.2 = true) (hs : next.1 + next.2.1 = -(T:ℤ)) :
    prev.2.2 = false ∧ prev.1 = next.1 ∧ prev.2.1 = next.2.1 := by
  obtain ⟨xp, yp, bp⟩ := prev
  obtain ⟨xn, yn, bn⟩ := next
  simp only at hnt hs ⊢
  subst hnt
  simp only [PaperFinStrip, PaperInfStrip] at hin
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3
  · subst h1
    simp only [Bool.false_eq_true, if_false] at hin
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · simp at h2

/-- The exit point of a right exit embeds to `re = 3T/2 + 1`. -/
lemma right_exit_re (hnt : next.2.2 = true) (hs : next.1 + next.2.1 = -(T:ℤ)) :
    (correctHexEmbed next).re = 3 * (T:ℝ) / 2 + 1 := by
  obtain ⟨x, y, b⟩ := next
  simp only at hnt hs
  subst hnt
  have hxy : (x:ℝ) + y = -(T:ℝ) := by exact_mod_cast congrArg (fun n : ℤ => (n:ℝ)) hs
  rw [embed_re]
  simp only [if_true]
  rw [hxy]
  ring

/-- **The winding bound for the `β` family.** -/
theorem right_exit_bound (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (hnt : next.2.2 = true) (hs : next.1 + next.2.1 = -(T:ℤ)) :
    |γ.winding| ≤ Real.pi := by
  have hin : PaperFinStrip T L prev := γ.in_strip prev γ.walk.end_mem_support
  have hB1 : 1 ≤ escBound γ := escBound_ge_one γ
  have hBpos : 0 < escBound γ := by linarith
  have hqre : (correctHexEmbed next).re = 3 * (T:ℝ) / 2 + 1 := right_exit_re hnt hs
  have hTnn : (0:ℝ) ≤ (T:ℝ) := Nat.cast_nonneg T
  set d : ℝ := 1 / (4 * escBound γ) with hddef
  have hd : 0 < d := by rw [hddef]; positivity
  have hdB : d * escBound γ = 1 / 4 := by
    rw [hddef]; field_simp
  have hqim : |(correctHexEmbed next).im| < escBound γ :=
    escBound_lt γ (freshTrail_embed_mem_poly γ (freshTrail_next_mem_arc γ))
  refine freshTrail_exit_bound_up γ hout hprev 1 d hd (by rw [hqre]; linarith) ?_ ?_
  · intro v hv hvn
    have hvim : |(correctHexEmbed v).im| < escBound γ :=
      escBound_lt γ (freshTrail_embed_mem_poly γ hv)
    have hvre : (correctHexEmbed v).re ≤ 3 * (T:ℝ) / 2 := by
      by_cases hv0 : v = hexOrigin
      · subst hv0
        rw [correctHexEmbed_hexOrigin]
        simp only [Complex.zero_re]
        linarith
      · exact strip_embed_re_le T L v (freshTrail_arc_mem_strip γ hv hv0 hvn)
    have hv1 := abs_le.mp hvim.le
    have hq1 := abs_le.mp hqim.le
    have hA : d * (correctHexEmbed v).im ≤ 1 / 4 := by
      nlinarith [hv1.2, hd.le]
    have hB : -(1 / 4 : ℝ) ≤ d * (correctHexEmbed next).im := by
      nlinarith [hq1.1, hd.le]
    rw [hqre]
    linarith
  · right
    obtain ⟨hb, h1, h2⟩ := right_exit_prev γ.adj hin hnt hs
    rw [embed_diff_re_one prev next hb hnt h1 h2]
    norm_num

/-! ## The ε₂ family: exit through the upper slanted side -/

lemma upper_exit_facts (hadj : hexGraph.Adj prev next) (hin : PaperFinStrip T L prev)
    (hnf : next.2.2 = false) :
    prev.2.2 = true ∧ next.1 + next.2.1 ≤ 0 ∧ (1:ℤ) ≤ (L:ℤ) ∧
      (prev.1 = next.1 ∧ prev.2.1 = next.2.1 ∨
       prev.1 = next.1 + 1 ∧ prev.2.1 = next.2.1 ∨
       prev.1 = next.1 ∧ prev.2.1 = next.2.1 + 1) := by
  obtain ⟨xp, yp, bp⟩ := prev
  obtain ⟨xn, yn, bn⟩ := next
  simp only at hnf ⊢
  subst hnf
  simp only [PaperFinStrip, PaperInfStrip] at hin
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3
  · simp at h2
  · subst h1
    simp only [if_true] at hin
    refine ⟨rfl, by omega, by omega, by omega⟩

/-- **The winding bound for the `ε₂` family.** -/
theorem upper_exit_bound (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (hnf : next.2.2 = false) (hx : next.1 = (L:ℤ)) :
    |γ.winding| ≤ Real.pi := by
  have hin : PaperFinStrip T L prev := γ.in_strip prev γ.walk.end_mem_support
  by_cases hs0 : next.1 + next.2.1 = 0
  · -- the exit is also a left exit: use the exact value
    rw [freshTrail_left_exit_winding γ hout hprev hnf hs0]
    by_cases h : 0 < (correctHexEmbed next).im
    · rw [if_pos h, abs_of_nonneg Real.pi_pos.le]
    · rw [if_neg h, abs_neg, abs_of_nonneg Real.pi_pos.le]
  obtain ⟨hpb, hsle, hL1, hcoord⟩ := upper_exit_facts γ.adj hin hnf
  have h3 : (0:ℝ) < Real.sqrt 3 := sqrt3_pos
  have hL1' : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL1
  -- the exit point lies in `re ≥ 1`
  have hqre : 1 ≤ (correctHexEmbed next).re := by
    have hs1 : next.1 + next.2.1 ≤ -1 := by omega
    obtain ⟨x, y, b⟩ := next
    simp only at hnf hs1
    subst hnf
    have : (x:ℝ) + y ≤ -1 := by exact_mod_cast (by exact_mod_cast hs1 : ((x + y : ℤ) : ℝ) ≤ -1)
    rw [embed_re]
    simp only [Bool.false_eq_true, if_false, add_zero]
    linarith
  -- the value of the slant at the exit point
  have hqval : (-1 / Real.sqrt 3) * (correctHexEmbed next).re + 1 * (correctHexEmbed next).im
      = Real.sqrt 3 * (L:ℝ) := by
    rw [slant_val next, hnf, hx]
    simp
  refine freshTrail_exit_bound_up γ hout hprev (-1 / Real.sqrt 3) 1 zero_lt_one hqre ?_ ?_
  · intro v hv hvn
    rw [hqval, slant_val v]
    by_cases hv0 : v = hexOrigin
    · subst hv0
      simp only [hexOrigin]
      norm_num
      nlinarith
    · exact strip_slant_lt T L v (freshTrail_arc_mem_strip γ hv hv0 hvn)
  · -- the direction of the last mid-edge
    rcases hcoord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      obtain ⟨xp, yp, bp⟩ := prev
      obtain ⟨xn, yn, bn⟩ := next
      simp only at hpb hnf h1 h2
      subst hpb; subst hnf; subst h1; subst h2
      rw [Complex.sub_im, embed_im, embed_im]
      norm_num
    · right
      obtain ⟨xp, yp, bp⟩ := prev
      obtain ⟨xn, yn, bn⟩ := next
      simp only at hpb hnf h1 h2
      subst hpb; subst hnf; subst h1; subst h2
      rw [Complex.sub_re, embed_re, embed_re]
      push_cast
      simp only [if_true, add_zero, sub_nonneg]
      linarith
    · right
      obtain ⟨xp, yp, bp⟩ := prev
      obtain ⟨xn, yn, bn⟩ := next
      simp only at hpb hnf h1 h2
      subst hpb; subst hnf; subst h1; subst h2
      rw [Complex.sub_re, embed_re, embed_re]
      push_cast
      simp only [if_true, add_zero, sub_nonneg]
      linarith

/-! ## The ε₁ family: exit through the lower slanted side -/

lemma lower_exit_facts (hadj : hexGraph.Adj prev next) (hin : PaperFinStrip T L prev)
    (hnt : next.2.2 = true) (hx : next.1 = -(L:ℤ)) :
    prev.2.2 = false ∧ next.1 + next.2.1 ≤ 0 ∧
      (prev.1 = next.1 ∧ prev.2.1 = next.2.1 ∨
       prev.1 = next.1 ∧ prev.2.1 = next.2.1 - 1) := by
  obtain ⟨xp, yp, bp⟩ := prev
  obtain ⟨xn, yn, bn⟩ := next
  simp only at hnt hx ⊢
  subst hnt
  simp only [PaperFinStrip, PaperInfStrip] at hin
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3
  · subst h1
    simp only [Bool.false_eq_true, if_false] at hin
    refine ⟨rfl, by omega, by omega⟩
  · simp at h2

/-- **The winding bound for the `ε₁` family.** -/
theorem lower_exit_bound (γ : FreshTrail T L prev next)
    (hout : ¬ PaperFinStrip T L next) (hprev : prev ≠ paperStart)
    (hnt : next.2.2 = true) (hx : next.1 = -(L:ℤ)) :
    |γ.winding| ≤ Real.pi := by
  have hin : PaperFinStrip T L prev := γ.in_strip prev γ.walk.end_mem_support
  obtain ⟨hpb, hsle, hcoord⟩ := lower_exit_facts γ.adj hin hnt hx
  have h3 : (0:ℝ) < Real.sqrt 3 := sqrt3_pos
  have hinv : (0:ℝ) < 1 / Real.sqrt 3 := by positivity
  have hLnn : (0:ℝ) ≤ (L:ℝ) := Nat.cast_nonneg L
  -- the exit point lies in `re ≥ 1`
  have hqre : 1 ≤ (correctHexEmbed next).re := by
    obtain ⟨x, y, b⟩ := next
    simp only at hnt hsle
    subst hnt
    have : (x:ℝ) + y ≤ 0 := by exact_mod_cast (by exact_mod_cast hsle : ((x + y : ℤ) : ℝ) ≤ 0)
    rw [embed_re]
    simp only [if_true]
    linarith
  -- the value of the opposite slant at the exit point
  have hqval : (1 / Real.sqrt 3) * (correctHexEmbed next).re + (-1) * (correctHexEmbed next).im
      = Real.sqrt 3 * (L:ℝ) + 1 / Real.sqrt 3 := by
    rw [slant_val' next]
    simp only [hnt, if_true, hx]
    push_cast
    ring
  refine freshTrail_exit_bound_down γ hout hprev (1 / Real.sqrt 3) (-1) (by norm_num) hqre ?_ ?_
  · intro v hv hvn
    rw [hqval, slant_val' v]
    by_cases hv0 : v = hexOrigin
    · subst hv0
      simp only [hexOrigin, Int.cast_zero, mul_zero, neg_zero, Bool.false_eq_true, if_false,
        zero_div, add_zero]
      have hLs : 0 ≤ Real.sqrt 3 * (L:ℝ) := mul_nonneg h3.le hLnn
      linarith
    · exact strip_slant'_lt T L v (freshTrail_arc_mem_strip γ hv hv0 hvn)
  · rcases hcoord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      rw [embed_diff_re_one prev next hpb hnt h1 h2]
      norm_num
    · left
      obtain ⟨xp, yp, bp⟩ := prev
      obtain ⟨xn, yn, bn⟩ := next
      simp only at hpb hnt h1 h2
      subst hpb; subst hnt; subst h1; subst h2
      rw [Complex.sub_im, embed_im, embed_im]
      push_cast
      nlinarith

end ExitWinding

end
