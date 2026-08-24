/-
# Further general theory of periodic lattices

Additional general results about an arbitrary `PeriodicLattice` (see
`RequestProject.PeriodicLattice`), each stated with the extra hypotheses it
needs; all of them are verified for the honeycomb lattice in
`RequestProject.PeriodicLatticeHexMain`.

* `PeriodicLattice.pow_connectiveConstant_le_sawCount` — the connective constant
  is a lower bound for the growth of the SAW counts: `μⁿ ≤ c_n`.
* `PeriodicLattice.IsBipartite` and `PeriodicLattice.even_length_of_closed_walk`
  — bipartite lattices have only even closed walks.
* `PeriodicLattice.IsFaithful` — the geometric realization is injective.
-/

import RequestProject.PeriodicLattice

open Filter Topology

noncomputable section

/-! ## Two-colourings of a graph -/

/-- Along any walk of a 2-coloured graph the colour alternates: the endpoints
have the same colour exactly when the walk has even length. -/
theorem walk_color_eq_iff_even {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ v w : V, G.Adj v w → c v ≠ c w) {u w : V} (p : G.Walk u w) :
    (c u = c w) ↔ Even p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rename_i u' v' w'
    have hne : c u' ≠ c v' := hc _ _ h
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    revert hne
    cases hcu : c u' <;> cases hcv : c v' <;> cases hcw : c w' <;> simp

namespace PeriodicLattice

variable {L : PeriodicLattice}

/-! ## The connective constant bounds the growth of the SAW counts -/

/-- The connective constant of a homogeneous periodic lattice is a lower bound
for the growth rate: `μⁿ ≤ c_n` for every `n`. -/
theorem pow_connectiveConstant_le_sawCount (h : L.IsHomogeneous) (hlong : L.HasLongPaths)
    (n : ℕ) : L.connectiveConstant ^ n ≤ (L.sawCount n : ℝ) := by
  have h0 : 0 ≤ L.connectiveConstant :=
    le_trans zero_le_one (one_le_connectiveConstant h hlong)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (Nat.one_le_cast (α := ℝ)).2 (one_le_sawCount h hlong 0)
  · have hbdd : BddBelow ((fun n => (L.sawCount n : ℝ) ^ (1 / (n : ℝ))) '' Set.Ici 1) :=
      ⟨0, Set.forall_mem_image.mpr fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    have hmu_le : L.connectiveConstant ≤ (L.sawCount n : ℝ) ^ (1 / (n : ℝ)) :=
      csInf_le hbdd ⟨n, hn, rfl⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    calc L.connectiveConstant ^ n
        ≤ ((L.sawCount n : ℝ) ^ (1 / (n : ℝ))) ^ n := by
          exact pow_le_pow_left₀ h0 hmu_le n
      _ = (L.sawCount n : ℝ) := by
          rw [← Real.rpow_natCast ((L.sawCount n : ℝ) ^ (1 / (n : ℝ))) n,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          rw [one_div, inv_mul_cancel₀ hn', Real.rpow_one]

/-! ## Bipartite periodic lattices -/

/-- A periodic lattice is bipartite if its sites can be 2-coloured so that
adjacent sites have different colours. -/
def IsBipartite (L : PeriodicLattice) : Prop :=
  ∃ c : L.V → Bool, ∀ v w : L.V, L.graph.Adj v w → c v ≠ c w

/-- On a bipartite lattice every closed walk has even length; in particular
there are no cycles of odd length. -/
theorem even_length_of_closed_walk (hb : L.IsBipartite) {v : L.V}
    (p : L.graph.Walk v v) : Even p.length := by
  obtain ⟨c, hc⟩ := hb
  exact (walk_color_eq_iff_even hc p).1 rfl

/-- On a bipartite lattice, sites joined by a walk of odd length are
distinct. -/
theorem ne_of_odd_walk (hb : L.IsBipartite) {v w : L.V}
    (p : L.graph.Walk v w) (hp : ¬ Even p.length) : v ≠ w := by
  rintro rfl
  exact hp (even_length_of_closed_walk hb p)

/-! ## Faithful geometric realizations -/

/-- A periodic lattice is *faithful* if distinct sites sit at distinct points of
the plane. -/
def IsFaithful (L : PeriodicLattice) : Prop := Function.Injective L.pos

/-- On a faithful lattice, two sites are equal iff their positions are. -/
theorem pos_inj (hf : L.IsFaithful) {v w : L.V} : L.pos v = L.pos w ↔ v = w :=
  ⟨fun h => hf h, fun h => by rw [h]⟩

end PeriodicLattice

/-! ## One-step walks -/

/-- The one-step self-avoiding walks from a site are its neighbours, so there
are exactly `deg v` of them. -/
theorem card_latticeSAW_one {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (v : V) :
    Fintype.card (LatticeSAW G v 1) = G.degree v := by
  classical
  let hone : G.neighborSet v → LatticeSAW G v 1 := fun u =>
    ⟨u.1, ⟨SimpleGraph.Walk.cons u.2 SimpleGraph.Walk.nil, by
      simp [SimpleGraph.Walk.isPath_def, (u.2 : G.Adj v u.1).ne]⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · have h := Fintype.card_le_of_injective _
      (LatticeSAW.tailSAW_injective (G := G) (v := v) (n := 0))
    have hcard : Fintype.card (Σ u : G.neighborSet v, LatticeSAW G u.1 0)
        = Fintype.card (G.neighborSet v) := by
      rw [Fintype.card_sigma]
      have h1 : ∀ u : G.neighborSet v, Fintype.card (LatticeSAW G u.1 0) = 1 := by
        intro u
        refine Fintype.card_eq_one_iff.2 ⟨⟨u.1, ⟨SimpleGraph.Walk.nil, by simp⟩, rfl⟩, ?_⟩
        intro s
        exact LatticeSAW.ext_sigma ((LatticeSAW.sigma_eq_nil s.p.1 s.l).trans rfl)
      simp [h1]
    rw [← G.card_neighborSet_eq_degree v, ← hcard]
    exact h
  · rw [← G.card_neighborSet_eq_degree v]
    refine Fintype.card_le_of_injective hone ?_
    intro a b hab
    have h2 : (a : V) = (b : V) := congrArg LatticeSAW.w hab
    exact Subtype.ext h2

namespace PeriodicLattice

/-- `c_1` is the degree of the origin. -/
theorem sawCount_one (L : PeriodicLattice) : L.sawCount 1 = L.graph.degree L.origin :=
  card_latticeSAW_one L.origin

end PeriodicLattice

/-! ## Long paths come for free on a connected periodic lattice -/

/-- In a locally finite graph only finitely many vertices are joined to a fixed
vertex by a path of length at most `n`. -/
theorem finite_reachable_by_short_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (v : V) (n : ℕ) :
    {w : V | ∃ p : G.Walk v w, p.IsPath ∧ p.length ≤ n}.Finite := by
  classical
  refine Set.Finite.subset (Set.finite_range
    (fun s : Σ m : Fin (n + 1), LatticeSAW G v m.1 => s.2.w)) ?_
  rintro w ⟨p, hp, hlen⟩
  exact ⟨⟨⟨p.length, by omega⟩, ⟨w, ⟨p, hp⟩, rfl⟩⟩, rfl⟩

namespace PeriodicLattice

/-- A connected periodic lattice automatically has arbitrarily long
self-avoiding walks: it has infinitely many sites (the translates of the origin
are pairwise distinct), while only finitely many sites are within distance `n`
of the origin, so some shortest path is longer than `n`; its initial segment of
length `n` is the required path. -/
theorem hasLongPaths_of_connected (L : PeriodicLattice) (hconn : L.graph.Connected) :
    L.HasLongPaths := by
  classical
  have : Infinite L.V := L.infinite_sites
  intro n
  obtain ⟨w, hw⟩ :=
    (finite_reachable_by_short_path (G := L.graph) L.origin n).infinite_compl.nonempty
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist L.origin w
  have hn : n ≤ p.length := by
    by_contra hlt
    exact hw ⟨p, hp, le_of_lt (not_le.1 hlt)⟩
  exact ⟨L.origin, p.getVert n, p.take n, walk_take_isPath p hp n, by
    rw [SimpleGraph.Walk.take_length]; omega⟩

end PeriodicLattice

end
