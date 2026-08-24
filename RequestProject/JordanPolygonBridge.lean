/-
# From a continuous loop to its inscribed polygons

This file identifies the sweep-angle sum `windSum x γ n` of
`RequestProject.JordanWindSum` with the **polygon winding number**
`HexArea.ptWind x` of the inscribed polygon

  `sampleChain γ n = [γ 0, γ (1/n), …, γ ((n-1)/n)]`,

and draws the first consequences for a continuous loop from the polygon theory
developed in the `SAWUmlauf*` files:

* `loopWind_int` — the winding number of a continuous loop is an integer
  multiple of `2π` (from `HexArea.ptWind_int`);
* `loopWind_dichotomy` — **the point-in-polygon dichotomy transported to a
  continuous loop**: if some fine inscribed polygon is a *simple* polygon
  missing `x`, then `loopWind x γ` is `0` or `± 2π` (from the polygonal Jordan
  curve theorem `polygon_ptWind_dichotomy_final`).

These are the two places where the continuous Jordan curve development
(`RequestProject.JordanCurveTheorem`) consumes the polygonal one.
-/

import Mathlib
import RequestProject.JordanWindSum
import RequestProject.SAWUmlaufPtWindJordan
import RequestProject.SAWUmlaufJordanInduction

open Real Complex

noncomputable section

namespace JordanCurve

/-- The inscribed polygon of order `n`: the vertices `γ (i / n)` for `i < n`. -/
def sampleChain (γ : ℝ → ℂ) (n : ℕ) : List ℂ :=
  (List.range n).map (fun i : ℕ => γ ((i : ℝ) / n))

@[simp] lemma sampleChain_length (γ : ℝ → ℂ) (n : ℕ) : (sampleChain γ n).length = n := by
  simp [sampleChain]

/-- The open-chain turning of a chain of sample points is the corresponding sum
of sweep angles. -/
lemma ptTurn_map_range (x : ℂ) :
    ∀ (n : ℕ) (f : ℕ → ℂ),
      HexArea.ptTurn x ((List.range (n + 1)).map f)
        = ∑ i ∈ Finset.range n, Complex.arg ((f (i + 1) - x) / (f i - x)) := by
  intro n
  induction n with
  | zero => intro f; simp [HexArea.ptTurn]
  | succ n ih =>
      intro f
      have hrange : (List.range (n + 2)).map f
          = f 0 :: (List.range (n + 1)).map (fun i => f (i + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      have hcons : (List.range (n + 1)).map (fun i => f (i + 1))
          = f 1 :: (List.range n).map (fun i => f (i + 2)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hrange, hcons, HexArea.ptTurn_cons_cons, ← hcons, ih (fun i => f (i + 1))]
      rw [Finset.sum_range_succ']
      simp [add_comm]

/-- **The bridge: the sweep-angle sum of a loop is the polygon winding number of
its inscribed polygon.** -/
theorem windSum_eq_ptWind (x : ℂ) (γ : ℝ → ℂ) (hloop : γ 1 = γ 0) (n : ℕ) (hn : 0 < n) :
    windSum x γ n = HexArea.ptWind x (sampleChain γ n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hFn : γ (((n : ℕ) : ℝ) / n) = γ ((((0 : ℕ)) : ℝ) / n) := by
    rw [div_self hn0]; simpa using hloop
  have hclosed : sampleChain γ n ++ (sampleChain γ n).take 1
      = (List.range (n + 1)).map (fun i : ℕ => γ ((i : ℝ) / n)) := by
    have h1 : (sampleChain γ n).take 1 = [γ (((0 : ℕ) : ℝ) / n)] := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [sampleChain, List.range_succ_eq_map, List.map_cons]
      rfl
    rw [h1, sampleChain, List.range_succ, List.map_append, List.map_singleton, hFn]
  rw [HexArea.ptWind, hclosed, ptTurn_map_range x n (fun i : ℕ => γ ((i : ℝ) / n)),
    windSum]
  refine Finset.sum_congr rfl ?_
  intro i _
  congr 2
  congr 1
  push_cast
  ring

/-- **The winding number of a continuous loop is an integer multiple of `2π`.** -/
theorem loopWind_int (x : ℂ) (γ : ℝ → ℂ) (hloop : γ 1 = γ 0) (d : ℝ) (hd : 0 < d)
    (hfar : LoopFar x γ d) {n : ℕ} (hfine : LoopFine γ d n) :
    ∃ m : ℤ, loopWind x γ = 2 * Real.pi * m := by
  have hvert : ∀ v ∈ sampleChain γ n, v ≠ x := by
    intro v hv
    rw [sampleChain, List.mem_map] at hv
    obtain ⟨i, hi, hiv⟩ := hv
    subst hiv
    have hin : (i : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
      have hilt : (i : ℝ) < n := by exact_mod_cast List.mem_range.1 hi
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hfine.pos
      exact ⟨by positivity, by rw [div_le_one hnpos]; linarith⟩
    have := hfar _ hin
    intro hveq
    rw [hveq] at this
    simp at this
    linarith
  obtain ⟨m, hm⟩ := HexArea.ptWind_int x (sampleChain γ n) hvert
  refine ⟨m, ?_⟩
  rw [loopWind_eq_windSum x γ d hd hfar hfine,
    windSum_eq_ptWind x γ hloop n hfine.pos, hm]

/-- **The point-in-polygon dichotomy for a continuous loop.**  If some fine
inscribed polygon of the loop is a simple polygon whose closed edges all miss
`x`, then the winding number of the loop around `x` is `0` or `± 2π`: this is the
polygonal Jordan curve theorem (`polygon_ptWind_dichotomy_final`) transported to
the continuous curve through the inscribed polygon. -/
theorem loopWind_dichotomy (x : ℂ) (γ : ℝ → ℂ) (hloop : γ 1 = γ 0) (d : ℝ) (hd : 0 < d)
    (hfar : LoopFar x γ d) {n : ℕ} (hfine : LoopFine γ d n) (h3 : 3 ≤ n)
    (hsimple : PolygonSimple (sampleChain γ n))
    (hx : ∀ e ∈ HexArea.cycleEdges (sampleChain γ n), x ∉ segment ℝ e.1 e.2) :
    loopWind x γ = 0 ∨
      loopWind x γ
        = 2 * Real.pi * (if 0 < HexArea.shoelace2 (sampleChain γ n) then 1 else -1) := by
  have hlen : 3 ≤ (sampleChain γ n).length := by simpa using h3
  have hdich := polygon_ptWind_dichotomy_final (sampleChain γ n) hlen hsimple x hx
  rw [loopWind_eq_windSum x γ d hd hfar hfine, windSum_eq_ptWind x γ hloop n hfine.pos]
  exact hdich

end JordanCurve
