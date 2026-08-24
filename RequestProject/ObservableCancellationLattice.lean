/-
# The lattice behind `flatHex_cancels`

`RequestProject.ObservableCancellation` shows that the parafermionic observable
cancels at a trivalent vertex whose three counterclockwise gaps are
`(2π/19, 18π/19, 18π/19)`, with spin `σ = -11/8` and the honeycomb fugacity
`1/(2 cos (π/8)) = 1/√(2+√2)`.

This file exhibits that geometry as an honest **periodic lattice** in the sense of
`RequestProject.PeriodicLattice`: the honeycomb graph `hexGraph`, realized in the plane
so that the three edges at a site point in the directions `0`, `2π/19` and `20π/19`, with
lengths `1`, `1` and `2 cos (π/19)`.  Because the three edge vectors sum to zero
(`flatHex_vertex_closes`), this realization is the image of the standard honeycomb
realization under an invertible `ℝ`-linear map of the plane; its faces are the convex,
centrally symmetric hexagons with angles `(2π/19, 18π/19, 18π/19)` repeated twice, and
they tile the plane by translations.

## Main definitions and results

* `flatHexEmbed`, `flatHexLattice` — the realization and the resulting periodic lattice.
* `flatHexEmbed_edge_directions` — the three edge vectors at a site are
  `e^{i·0}`, `e^{i·2π/19}` and `2 cos (π/19)·e^{i·20π/19}`, i.e. the counterclockwise
  gaps are `(2π/19, 18π/19, 18π/19)` — the geometry of `Parafermion.flatHex_cancels`.
* `flatHexLattice_connectiveConstant` — the new lattice has the same connective constant
  `√(2+√2)` as the honeycomb lattice (it is the same graph, differently drawn), which is
  consistent with the fugacity of `flatHex_cancels` being the honeycomb one.
-/

import RequestProject.ObservableCancellation
import RequestProject.PeriodicLatticeHexMain

open Real Complex

noncomputable section

namespace Parafermion

lemma expI_re (θ : ℝ) : (expI θ).re = Real.cos θ := by
  rw [expI_eq]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

lemma expI_im (θ : ℝ) : (expI θ).im = Real.sin θ := by
  rw [expI_eq]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-! ## The three edge vectors -/

/-- The first edge vector at a site of the new lattice: the unit vector at angle `0`. -/
def flatW0 : ℂ := 1

/-- The second edge vector: the unit vector at angle `2π/19`. -/
def flatW1 : ℂ := expI (2 * π / 19)

/-- The third edge vector, forced by the closing relation `w₀ + w₁ + w₂ = 0`; by
`flatW2_eq` it is `2 cos (π/19)` times the unit vector at angle `20π/19`. -/
def flatW2 : ℂ := -1 - expI (2 * π / 19)

lemma flatW_sum : flatW0 + flatW1 + flatW2 = 0 := by
  simp [flatW0, flatW1, flatW2]

/-- The third edge vector has length `2 cos (π/19)` and direction `20π/19`. -/
lemma flatW2_eq :
    ((2 * Real.cos (π / 19) : ℝ) : ℂ) * expI (2 * π / 19 + 18 * π / 19) = flatW2 := by
  have h := flatHex_vertex_closes
  rw [expI_zero] at h
  simp only [flatW2]
  linear_combination h

/-! ## The realization of the honeycomb graph -/

/-- The geometric realization of the honeycomb graph in which the three edges at a site
point in the directions of `flatHex_cancels`. -/
def flatHexEmbed : HexVertex → ℂ
  | (x, y, false) => (x : ℂ) * (flatW1 - flatW0) + (y : ℂ) * (flatW2 - flatW0)
  | (x, y, true) => (x : ℂ) * (flatW1 - flatW0) + (y : ℂ) * (flatW2 - flatW0) + flatW0

/-- The first period vector of the new lattice. -/
def flatPeriod₁ : ℂ := flatW1 - flatW0

/-- The second period vector of the new lattice. -/
def flatPeriod₂ : ℂ := flatW2 - flatW0

/-- **The three edge directions at a site.**  The edges out of the site `(x, y, false)`
of the honeycomb graph are drawn as the vectors `e^{i·0}`, `e^{i·2π/19}` and
`2 cos (π/19)·e^{i·20π/19}`, whose counterclockwise gaps are
`(2π/19, 18π/19, 18π/19)`: exactly the vertex geometry of `flatHex_cancels`.  (At a site
of the other sublattice the three edge vectors are the negatives of these, so the gaps
are the same.) -/
theorem flatHexEmbed_edge_directions (x y : ℤ) :
    flatHexEmbed (x, y, true) - flatHexEmbed (x, y, false) = expI 0 ∧
    flatHexEmbed (x + 1, y, true) - flatHexEmbed (x, y, false) = expI (2 * π / 19) ∧
    flatHexEmbed (x, y + 1, true) - flatHexEmbed (x, y, false)
      = ((2 * Real.cos (π / 19) : ℝ) : ℂ) * expI (2 * π / 19 + 18 * π / 19) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [flatHexEmbed, expI_zero, flatW0]
    ring
  · simp only [flatHexEmbed, flatW1, flatW0]
    push_cast
    ring
  · rw [flatW2_eq]
    simp only [flatHexEmbed, flatW0]
    push_cast
    ring

lemma flatHexEmbed_translate (dx dy : ℤ) (v : HexVertex) :
    flatHexEmbed (hexTranslate dx dy v)
      = flatHexEmbed v + (dx : ℂ) * flatPeriod₁ + (dy : ℂ) * flatPeriod₂ := by
  obtain ⟨x, y, b⟩ := v
  cases b <;>
    · simp only [flatHexEmbed, hexTranslate, flatPeriod₁, flatPeriod₂]
      push_cast
      ring

lemma flatPeriod_indep (s t : ℝ)
    (h : (s : ℂ) * flatPeriod₁ + (t : ℂ) * flatPeriod₂ = 0) : s = 0 ∧ t = 0 := by
  have hsin : 0 < Real.sin (2 * π / 19) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hP1 : flatPeriod₁ = ((Real.cos (2 * π / 19) - 1 : ℝ) : ℂ)
      + ((Real.sin (2 * π / 19) : ℝ) : ℂ) * Complex.I := by
    simp only [flatPeriod₁, flatW1, flatW0, expI_eq]
    push_cast
    ring
  have hP2 : flatPeriod₂ = ((-2 - Real.cos (2 * π / 19) : ℝ) : ℂ)
      + ((-Real.sin (2 * π / 19) : ℝ) : ℂ) * Complex.I := by
    simp only [flatPeriod₂, flatW2, flatW0, expI_eq]
    push_cast
    ring
  rw [hP1, hP2, Complex.ext_iff] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at h
  obtain ⟨h1, h2⟩ := h
  have hst : s = t := by
    have : (s - t) * Real.sin (2 * π / 19) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  subst hst
  constructor <;> nlinarith

/-- **The lattice of `flatHex_cancels`**, packaged as a `PeriodicLattice`: the honeycomb
graph, drawn so that the three edges at each site have counterclockwise gaps
`(2π/19, 18π/19, 18π/19)`. -/
def flatHexLattice : PeriodicLattice where
  V := HexVertex
  graph := hexGraph
  decEqV := inferInstance
  adjDec := hexGraph_decidableAdj'
  locFin := hexGraph_locallyFinite'
  origin := hexOrigin
  pos := flatHexEmbed
  period₁ := flatPeriod₁
  period₂ := flatPeriod₂
  period_indep := flatPeriod_indep
  shift a v := hexTranslate a.1 a.2 v
  shift_zero v := by simp [hexTranslate]
  shift_add a b v := by
    simp only [hexTranslate, Prod.fst_add, Prod.snd_add]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  shift_adj a v w := (hexTranslate_adj a.1 a.2 v w).symm
  shift_pos a v := flatHexEmbed_translate a.1 a.2 v
  reps := {(0, 0, false), (0, 0, true)}
  reps_cover v := by
    obtain ⟨x, y, b⟩ := v
    refine ⟨(x, y), (0, 0, b), ?_, ?_⟩
    · cases b <;> simp
    · simp [hexTranslate]

lemma flatHexLattice_graph : flatHexLattice.graph = hexGraph := rfl

lemma flatHexLattice_pos : flatHexLattice.pos = flatHexEmbed := rfl

/-- The new lattice is the honeycomb graph in a different drawing, so it has the same
self-avoiding walk counts. -/
theorem flatHexLattice_sawCount (n : ℕ) : flatHexLattice.sawCount n = hexLattice.sawCount n :=
  rfl

/-- Consequently the new lattice has connective constant `√(2+√2)`, in agreement with the
fugacity `1/√(2+√2)` appearing in `flatHex_cancels`. -/
theorem flatHexLattice_connectiveConstant :
    flatHexLattice.connectiveConstant = Real.sqrt (2 + Real.sqrt 2) :=
  hexLattice_connectiveConstant_eq

end Parafermion
