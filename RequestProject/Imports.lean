/-
# Shared Mathlib imports

Every file of this project used to open with `import Mathlib`, which loads the
whole of Mathlib (about 7900 modules) into each of the ~220 compilation units
and dominated the build time.  This file collects exactly the Mathlib modules
the project actually uses — 17 top-level entries whose transitive closure is
about 3100 modules — and every project file imports it instead.  That cuts the
import cost of a file roughly in half without changing anything that is
available to the proofs.

If a proof needs something new from Mathlib, add the module here (or import it
directly in the file that needs it).
-/

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.Star
import Mathlib.Data.Real.StarOrdered
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Subpath
