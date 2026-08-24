/-
# The main theorem in the language of periodic lattices

The Duminil-Copin–Smirnov theorem, restated for the honeycomb lattice viewed as
a `PeriodicLattice` (see `RequestProject.PeriodicLattice` for the abstract
framework and `RequestProject.PeriodicLatticeHex` for the instance):

  `hexLattice.connectiveConstant = √(2 + √2)`.

Everything here is a translation of the results proved for the concrete
definitions in `RequestProject.SAWFinal` through the identifications
`hexLattice_sawCount` and `hexLattice_connectiveConstant`.
-/

import RequestProject.PeriodicLatticeHex
import RequestProject.PeriodicLatticeTheory
import RequestProject.SAWFinal

open Filter Topology

noncomputable section

/-- **The connective constant of the honeycomb lattice**, in the language of
periodic lattices: `μ(hexLattice) = √(2 + √2)`. -/
theorem hexLattice_connectiveConstant_eq :
    hexLattice.connectiveConstant = Real.sqrt (2 + Real.sqrt 2) := by
  rw [hexLattice_connectiveConstant]
  exact connective_constant_eq

/-- Limit form: the `n`-th root of the number of `n`-step self-avoiding walks of
the honeycomb lattice converges to `√(2 + √2)`. -/
theorem hexLattice_sawCount_root_tendsto :
    Filter.Tendsto (fun n => (hexLattice.sawCount n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt (2 + Real.sqrt 2))) := by
  have h := PeriodicLattice.connectiveConstant_isLimit
    hexLattice_isHomogeneous hexLattice_hasLongPaths
  rw [hexLattice_connectiveConstant_eq] at h
  exact h

/-- The connective constant of the honeycomb lattice lies between `1` and `3`,
by the general bounds for a homogeneous periodic lattice of degree `3`. -/
theorem hexLattice_connectiveConstant_mem_Icc :
    hexLattice.connectiveConstant ∈ Set.Icc (1 : ℝ) 3 :=
  ⟨PeriodicLattice.one_le_connectiveConstant hexLattice_isHomogeneous hexLattice_hasLongPaths,
    hexLattice_connectiveConstant_le_three⟩

/-! ## The honeycomb lattice is bipartite and faithfully embedded -/

/-- The honeycomb lattice is bipartite: the sublattice bit is a proper
2-colouring. -/
theorem hexLattice_isBipartite : hexLattice.IsBipartite := by
  refine ⟨fun v => v.2.2, ?_⟩
  rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp_all

/-- Consequently every closed walk of the honeycomb lattice has even length. -/
theorem hexGraph_even_length_of_closed_walk {v : HexVertex} (p : hexGraph.Walk v v) :
    Even p.length :=
  PeriodicLattice.even_length_of_closed_walk hexLattice_isBipartite (L := hexLattice) p

/-- The geometric realization of the honeycomb lattice is injective. -/
theorem hexEmbed_injective : Function.Injective hexEmbed := by
  rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
  rw [Complex.ext_iff] at h
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  cases b <;> cases b' <;> simp only [hexEmbed] at h <;> obtain ⟨hre, him⟩ := h
  · have hx : (x : ℝ) = x' := by linarith
    have hx' : x = x' := by exact_mod_cast hx
    have hy : ((x : ℝ) + 2 * y) = ((x' : ℝ) + 2 * y') := by
      have := mul_right_cancel₀ (ne_of_gt hs3) (by linarith : ((x : ℝ) + 2 * y) * Real.sqrt 3
        = ((x' : ℝ) + 2 * y') * Real.sqrt 3)
      linarith [this]
    have hy' : x + 2 * y = x' + 2 * y' := by exact_mod_cast hy
    simp [hx']
    omega
  · exfalso
    have : (3 : ℝ) * x = 3 * x' + 2 := by linarith
    have hz : (3 : ℤ) * x = 3 * x' + 2 := by exact_mod_cast this
    omega
  · exfalso
    have : (3 : ℝ) * x + 2 = 3 * x' := by linarith
    have hz : (3 : ℤ) * x + 2 = 3 * x' := by exact_mod_cast this
    omega
  · have hx : (x : ℝ) = x' := by linarith
    have hx' : x = x' := by exact_mod_cast hx
    have hy : ((x : ℝ) + 2 * y) = ((x' : ℝ) + 2 * y') := by
      have := mul_right_cancel₀ (ne_of_gt hs3) (by linarith : ((x : ℝ) + 2 * y) * Real.sqrt 3
        = ((x' : ℝ) + 2 * y') * Real.sqrt 3)
      linarith [this]
    have hy' : x + 2 * y = x' + 2 * y' := by exact_mod_cast hy
    simp [hx']
    omega

/-- The honeycomb lattice is faithfully realized in the plane. -/
theorem hexLattice_isFaithful : hexLattice.IsFaithful := hexEmbed_injective

/-- The lower bound `μⁿ ≤ c_n` for the honeycomb lattice, from the general
periodic-lattice bound. -/
theorem hexLattice_pow_le_sawCount (n : ℕ) :
    connective_constant ^ n ≤ (saw_count n : ℝ) := by
  have h := PeriodicLattice.pow_connectiveConstant_le_sawCount
    hexLattice_isHomogeneous hexLattice_hasLongPaths n
  rwa [hexLattice_connectiveConstant, hexLattice_sawCount] at h

/-- Consistency check of the abstract count against the concrete one: from the
general formula `c_1 = deg(origin)` and 3-regularity, the honeycomb lattice has
three one-step self-avoiding walks. -/
theorem hexLattice_sawCount_one : hexLattice.sawCount 1 = 3 := by
  rw [PeriodicLattice.sawCount_one]
  exact hexGraph_degree_eq_three _

end
