/-
# Connective constant via Fekete's lemma

Establishes that the connective constant is a limit and is positive,
using submultiplicativity (SAWSubmult.lean) and Fekete's lemma.
-/

import RequestProject.SAWSubmult
import RequestProject.SAWStrip

open Real Complex ComplexConjugate Filter Topology

noncomputable section

/-! ## Connective constant as limit of c_n^{1/n}

Both statements below are the general periodic-lattice results
`PeriodicLattice.connectiveConstant_isLimit` and
`PeriodicLattice.connectiveConstant_pos`, specialized to `hexLattice`, whose
hypotheses (homogeneity and existence of arbitrarily long self-avoiding walks)
are verified in `RequestProject.PeriodicLatticeHex`. -/

/-- The connective constant equals the limit of c_n^{1/n} as n → ∞.
    Uses Fekete's lemma with the proved submultiplicativity. -/
theorem connective_constant_is_limit' :
    Filter.Tendsto (fun n => (saw_count n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds connective_constant) := by
  have h := PeriodicLattice.connectiveConstant_isLimit
    hexLattice_isHomogeneous hexLattice_hasLongPaths
  rw [hexLattice_connectiveConstant] at h
  simpa only [hexLattice_sawCount] using h

/-- The connective constant is positive. -/
theorem connective_constant_pos' : 0 < connective_constant := by
  have h := PeriodicLattice.connectiveConstant_pos
    hexLattice_isHomogeneous hexLattice_hasLongPaths
  rwa [hexLattice_connectiveConstant] at h

end
