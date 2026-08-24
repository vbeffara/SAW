import RequestProject.SAWCountSmall

/-!
# The honeycomb lattice has girth 6

A structural check on the graph the main theorem is about.  `hexGraph` is
3-regular (`hex_vertex_degree`, `SAWWalkPartition.lean`) and bipartite
(`hexGraph_bip`, `SAWWalkHelpers.lean`); here we add the third defining feature
of the honeycomb lattice, that its shortest cycles are the hexagonal faces:

* `hexGraph_cycle_length_ge_six` — every cycle of `hexGraph` has length at
  least 6 (there are no odd cycles by bipartiteness, and no 4-cycles by
  `hex_no_four_cycle`);
* `hexGraph_hexagon_isCycle` / `hexGraph_hexagon_length` — the explicit
  hexagonal face through the origin is a cycle of length 6;
* `hexGraph_girth_six` — the two statements combined.

In particular the lattice is not a tree, so the exponential growth rate the
main theorem computes is not the growth rate of the 3-regular tree (which would
be 2, cf. `connective_constant_le_two'`).
-/

open SimpleGraph

namespace HexGirth

/-- The honeycomb lattice has no 4-cycles. -/
lemma hex_no_four_cycle (a b c d : HexVertex)
    (h1 : hexGraph.Adj a b) (h2 : hexGraph.Adj b c) (h3 : hexGraph.Adj c d)
    (h4 : hexGraph.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨ax, ay, ab⟩ := a
  obtain ⟨bx, by_, bb⟩ := b
  obtain ⟨cx, cy, cb⟩ := c
  obtain ⟨dx, dy, db⟩ := d
  cases ab <;> cases bb <;> cases cb <;> cases db <;>
    simp_all [hexGraph, Prod.ext_iff] <;> omega

/-- Bipartiteness in the form of a parity law: a walk joins two vertices of the
    same sublattice exactly when its length is even. -/
lemma hex_walk_parity {v w : HexVertex} (p : hexGraph.Walk v w) :
    (v.2.2 = w.2.2) ↔ Even p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
      rename_i u x y
      have hb := hexGraph_bip h
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
      revert hb
      cases hu : u.2.2 <;> cases hx : x.2.2 <;> cases hy : y.2.2 <;> simp_all

/-- The hexagonal face of the honeycomb lattice through the origin, as a closed
    walk of length 6. -/
def hexagonWalk : hexGraph.Walk ((0 : ℤ), (0 : ℤ), false) ((0 : ℤ), (0 : ℤ), false) :=
  Walk.cons
      (show hexGraph.Adj ((0:ℤ), (0:ℤ), false) ((0:ℤ), (0:ℤ), true) by
        rw [SAWCountSmall.hex_adj_false_iff]; simp)
    (Walk.cons
      (show hexGraph.Adj ((0:ℤ), (0:ℤ), true) ((0:ℤ), (-1:ℤ), false) by
        rw [adj_true_iff]; norm_num)
    (Walk.cons
      (show hexGraph.Adj ((0:ℤ), (-1:ℤ), false) ((1:ℤ), (-1:ℤ), true) by
        rw [SAWCountSmall.hex_adj_false_iff]; norm_num)
    (Walk.cons
      (show hexGraph.Adj ((1:ℤ), (-1:ℤ), true) ((1:ℤ), (-1:ℤ), false) by
        rw [adj_true_iff]; norm_num)
    (Walk.cons
      (show hexGraph.Adj ((1:ℤ), (-1:ℤ), false) ((1:ℤ), (0:ℤ), true) by
        rw [SAWCountSmall.hex_adj_false_iff]; norm_num)
    (Walk.cons
      (show hexGraph.Adj ((1:ℤ), (0:ℤ), true) ((0:ℤ), (0:ℤ), false) by
        rw [adj_true_iff]; norm_num)
      Walk.nil)))))

end HexGirth

open HexGirth in
/-- Every cycle of the honeycomb lattice has length at least 6. -/
theorem hexGraph_cycle_length_ge_six {v : HexVertex} (p : hexGraph.Walk v v)
    (hp : p.IsCycle) : 6 ≤ p.length := by
  have h3 := hp.three_le_length
  have hev : Even p.length := (hex_walk_parity p).1 rfl
  by_contra hlt
  have hlen : p.length = 4 := by
    obtain ⟨k, hk⟩ := hev; omega
  have hnd := hp.support_nodup
  clear hp hev h3 hlt
  cases p with
  | nil => simp at hlen
  | cons h1 q1 =>
    cases q1 with
    | nil => simp [SimpleGraph.Walk.length_cons] at hlen
    | cons h2 q2 =>
      cases q2 with
      | nil => simp [SimpleGraph.Walk.length_cons] at hlen
      | cons h3' q3 =>
        cases q3 with
        | nil => simp [SimpleGraph.Walk.length_cons] at hlen
        | cons h4 q4 =>
          cases q4 with
          | cons h5 q5 => simp [SimpleGraph.Walk.length_cons] at hlen
          | nil =>
            simp [SimpleGraph.Walk.support_cons] at hnd
            exact hex_no_four_cycle _ _ _ _ h1 h2 h3' h4 (by tauto) (by tauto)

/-- The hexagonal face through the origin is a cycle. -/
theorem hexGraph_hexagon_isCycle : HexGirth.hexagonWalk.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    simp [HexGirth.hexagonWalk, Sym2.eq_swap]
  · simp [HexGirth.hexagonWalk]
  · simp [HexGirth.hexagonWalk]

/-- The hexagonal face through the origin has length 6. -/
theorem hexGraph_hexagon_length : HexGirth.hexagonWalk.length = 6 := by
  simp [HexGirth.hexagonWalk]

/-- **The honeycomb lattice has girth 6**: every cycle has length at least 6,
    and this is attained by the hexagonal faces. -/
theorem hexGraph_girth_six :
    (∀ (v : HexVertex) (p : hexGraph.Walk v v), p.IsCycle → 6 ≤ p.length) ∧
      ∃ (v : HexVertex) (p : hexGraph.Walk v v), p.IsCycle ∧ p.length = 6 :=
  ⟨fun _ p hp => hexGraph_cycle_length_ge_six p hp,
    ⟨_, HexGirth.hexagonWalk, hexGraph_hexagon_isCycle, hexGraph_hexagon_length⟩⟩
