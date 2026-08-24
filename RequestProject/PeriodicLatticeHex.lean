/-
# The honeycomb lattice as a periodic lattice

This file instantiates the abstract `PeriodicLattice` structure of
`RequestProject.PeriodicLattice` with the honeycomb lattice `hexGraph`
of `RequestProject.SAW`: the sites are `HexVertex`, the geometric realization is
`hexEmbed`, and the `ℤ × ℤ` action is by the translations `hexTranslate`.

It also verifies the two extra hypotheses used by the general counting theory:

* `hexLattice_isHomogeneous` — the automorphism group is transitive on sites
  (translations act transitively on each sublattice, and the flip `hexFlip`
  exchanges the two sublattices);
* `hexLattice_hasLongPaths` — there are self-avoiding walks of every length.

Finally it identifies the abstract counting notions with the concrete ones used
throughout the formalization:

* `hexLattice_sawCount` : `hexLattice.sawCount n = saw_count n`;
* `hexLattice_connectiveConstant` :
  `hexLattice.connectiveConstant = connective_constant`.

The translation and flip automorphisms of the honeycomb lattice are defined
here (they used to live in `RequestProject.SAWSubmult`, which now imports this
file and derives its counting results from the general theory).
-/

import RequestProject.PeriodicLattice
import RequestProject.SAW

open Real Complex Filter Topology

noncomputable section

/-! ## Geometric embedding of the honeycomb lattice into ℂ

The paper positions the hexagonal lattice in ℂ so that there exists a
horizontal edge with mid-edge at the origin.  The embedding below realizes the
honeycomb geometry with mesh size 1: false-sublattice vertices `(x, y, false)`
sit at `3x/2 + (x + 2y)·i·√3/2`, and true-sublattice vertices are offset by 1 in
the real direction, so that the three edge directions from a false vertex are at
angles 0, 2π/3, -2π/3. -/

/-- Embedding of hex lattice vertices into the complex plane. -/
def hexEmbed : HexVertex → ℂ
  | (x, y, false) => ⟨(3 * x : ℝ) / 2, (x + 2 * y : ℝ) * Real.sqrt 3 / 2⟩
  | (x, y, true)  => ⟨(3 * x : ℝ) / 2 + 1, (x + 2 * y : ℝ) * Real.sqrt 3 / 2⟩

/-! ## Translations and the sublattice flip -/

/-- Translation of a hex vertex by `(dx, dy)`. This is a graph automorphism. -/
def hexTranslate (dx dy : ℤ) (v : HexVertex) : HexVertex :=
  (v.1 + dx, v.2.1 + dy, v.2.2)

lemma hexTranslate_adj (dx dy : ℤ) (v w : HexVertex) :
    hexGraph.Adj v w ↔ hexGraph.Adj (hexTranslate dx dy v) (hexTranslate dx dy w) := by
  unfold hexGraph hexTranslate; simp
  grind +ring

lemma hexTranslate_injective (dx dy : ℤ) : Function.Injective (hexTranslate dx dy) := by
  intro v w h
  unfold hexTranslate at *; aesop

lemma hexTranslate_inv (dx dy : ℤ) (v : HexVertex) :
    hexTranslate (-dx) (-dy) (hexTranslate dx dy v) = v := by
  unfold hexTranslate; aesop

/-- The sublattice flip: `(x, y, b) ↦ (-x, -y, !b)`.
    This is a graph automorphism that exchanges the two sublattices. -/
def hexFlip (v : HexVertex) : HexVertex := (-v.1, -v.2.1, !v.2.2)

lemma hexFlip_adj (v w : HexVertex) :
    hexGraph.Adj v w ↔ hexGraph.Adj (hexFlip v) (hexFlip w) := by
  unfold hexGraph hexFlip
  grind +ring

lemma hexFlip_involutive : Function.Involutive hexFlip :=
  fun v => by cases v; simp +decide [hexFlip]

/-- The flip is injective. -/
lemma hexFlip_injective : Function.Injective hexFlip :=
  hexFlip_involutive.injective

lemma hexFlip_origin : hexFlip hexOrigin = (0, 0, true) := rfl

/-! ## The automorphisms as graph isomorphisms -/

/-- Translation by `(dx, dy)` as a permutation of the sites. -/
def hexTranslateEquiv (dx dy : ℤ) : HexVertex ≃ HexVertex where
  toFun := hexTranslate dx dy
  invFun := hexTranslate (-dx) (-dy)
  left_inv := hexTranslate_inv dx dy
  right_inv v := by
    have := hexTranslate_inv (-dx) (-dy) v
    simpa using this

/-- Translation by `(dx, dy)` as an automorphism of the honeycomb lattice. -/
def hexTranslateIso (dx dy : ℤ) : hexGraph ≃g hexGraph where
  toEquiv := hexTranslateEquiv dx dy
  map_rel_iff' := by
    intro v w
    exact (hexTranslate_adj dx dy v w).symm

/-- The sublattice flip as an automorphism of the honeycomb lattice. -/
def hexFlipIso : hexGraph ≃g hexGraph where
  toEquiv :=
    { toFun := hexFlip
      invFun := hexFlip
      left_inv := hexFlip_involutive
      right_inv := hexFlip_involutive }
  map_rel_iff' := by
    intro v w
    exact (hexFlip_adj v w).symm

lemma hexTranslateIso_apply (dx dy : ℤ) (v : HexVertex) :
    hexTranslateIso dx dy v = hexTranslate dx dy v := rfl

lemma hexFlipIso_apply (v : HexVertex) : hexFlipIso v = hexFlip v := rfl

/-! ## The honeycomb lattice as a periodic lattice -/

/-- The first period vector of the honeycomb lattice: the image of `(1, 0)`,
i.e. `hexEmbed (1, 0, false) - hexEmbed (0, 0, false)`. -/
def hexPeriod₁ : ℂ := ⟨3 / 2, Real.sqrt 3 / 2⟩

/-- The second period vector of the honeycomb lattice: the image of `(0, 1)`,
i.e. `hexEmbed (0, 1, false) - hexEmbed (0, 0, false)`. -/
def hexPeriod₂ : ℂ := ⟨0, Real.sqrt 3⟩

lemma hexEmbed_hexTranslate (dx dy : ℤ) (v : HexVertex) :
    hexEmbed (hexTranslate dx dy v)
      = hexEmbed v + (dx : ℂ) * hexPeriod₁ + (dy : ℂ) * hexPeriod₂ := by
  obtain ⟨x, y, b⟩ := v
  cases b <;>
    · apply Complex.ext <;>
        simp [hexEmbed, hexTranslate, hexPeriod₁, hexPeriod₂] <;> ring

lemma hexPeriod_indep (s t : ℝ) (h : (s : ℂ) * hexPeriod₁ + (t : ℂ) * hexPeriod₂ = 0) :
    s = 0 ∧ t = 0 := by
  rw [Complex.ext_iff] at h
  simp [hexPeriod₁, hexPeriod₂] at h
  obtain ⟨h1, h2⟩ := h
  have hs : s = 0 := by linarith
  refine ⟨hs, ?_⟩
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [hs] at h2
  simpa [h3] using h2

/-- The honeycomb (hexagonal) lattice, packaged as a `PeriodicLattice`. -/
def hexLattice : PeriodicLattice where
  V := HexVertex
  graph := hexGraph
  decEqV := inferInstance
  adjDec := hexGraph_decidableAdj'
  locFin := hexGraph_locallyFinite'
  origin := hexOrigin
  pos := hexEmbed
  period₁ := hexPeriod₁
  period₂ := hexPeriod₂
  period_indep := hexPeriod_indep
  shift a v := hexTranslate a.1 a.2 v
  shift_zero v := by simp [hexTranslate]
  shift_add a b v := by
    simp only [hexTranslate, Prod.fst_add, Prod.snd_add]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  shift_adj a v w := (hexTranslate_adj a.1 a.2 v w).symm
  shift_pos a v := hexEmbed_hexTranslate a.1 a.2 v
  reps := {(0, 0, false), (0, 0, true)}
  reps_cover v := by
    obtain ⟨x, y, b⟩ := v
    refine ⟨(x, y), (0, 0, b), ?_, ?_⟩
    · cases b <;> simp
    · simp [hexTranslate]

lemma hexLattice_V : hexLattice.V = HexVertex := rfl
lemma hexLattice_graph : hexLattice.graph = hexGraph := rfl
lemma hexLattice_origin : hexLattice.origin = hexOrigin := rfl
lemma hexLattice_pos : hexLattice.pos = hexEmbed := rfl
lemma hexLattice_shift (a : ℤ × ℤ) (v : HexVertex) :
    hexLattice.shift a v = hexTranslate a.1 a.2 v := rfl

/-! ## The extra hypotheses hold for the honeycomb lattice -/

/-- The honeycomb lattice is homogeneous: translations act transitively on each
sublattice, and the flip exchanges the two sublattices. -/
theorem hexLattice_isHomogeneous : hexLattice.IsHomogeneous := by
  intro v
  obtain ⟨x, y, b⟩ := v
  cases b
  · refine ⟨hexTranslateIso x y, ?_⟩
    show hexTranslate x y hexOrigin = (x, y, false)
    simp [hexTranslate, hexOrigin]
  · refine ⟨hexFlipIso.trans (hexTranslateIso x y), ?_⟩
    show hexTranslate x y (hexFlip hexOrigin) = (x, y, true)
    simp [hexTranslate, hexFlip, hexOrigin]

/-- The honeycomb lattice has self-avoiding walks of every length. -/
theorem hexLattice_hasLongPaths : hexLattice.HasLongPaths := by
  intro n
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (saw_count_pos n)
  exact ⟨hexOrigin, s.w, s.p.1, s.p.2, s.l⟩

/-! ## Comparison with the concrete definitions -/

/-- The concrete `SAW` type of `RequestProject.SAW` is the general
`LatticeSAW` of the honeycomb graph. -/
def sawEquivLatticeSAW (v : HexVertex) (n : ℕ) : SAW v n ≃ LatticeSAW hexGraph v n where
  toFun s := ⟨s.w, s.p, s.l⟩
  invFun s := ⟨s.w, s.p, s.l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The abstract SAW count of the honeycomb lattice is the concrete
`saw_count`. -/
theorem hexLattice_sawCount (n : ℕ) : hexLattice.sawCount n = saw_count n :=
  (Fintype.card_congr (sawEquivLatticeSAW hexOrigin n)).symm

/-- The abstract connective constant of the honeycomb lattice is the concrete
`connective_constant`. -/
theorem hexLattice_connectiveConstant :
    hexLattice.connectiveConstant = connective_constant := by
  unfold PeriodicLattice.connectiveConstant connective_constant
  simp only [hexLattice_sawCount]

/-! ## Three-regularity and the a priori bound on the connective constant -/

lemma hexGraph_neighborFinset_false (x y : ℤ) :
    hexGraph.neighborFinset (x, y, false) = {(x, y, true), (x + 1, y, true), (x, y + 1, true)} := by
  ext w
  rcases w with ⟨a, b, c⟩
  cases c
  · simp [SimpleGraph.mem_neighborFinset, hexGraph]
  · simp [SimpleGraph.mem_neighborFinset, hexGraph]
    omega

lemma hexGraph_neighborFinset_true (x y : ℤ) :
    hexGraph.neighborFinset (x, y, true) = {(x, y, false), (x - 1, y, false), (x, y - 1, false)} := by
  ext w
  rcases w with ⟨a, b, c⟩
  cases c
  · simp [SimpleGraph.mem_neighborFinset, hexGraph]
    omega
  · simp [SimpleGraph.mem_neighborFinset, hexGraph]

/-- The honeycomb lattice is 3-regular. -/
theorem hexGraph_degree_eq_three (v : HexVertex) : hexGraph.degree v = 3 := by
  obtain ⟨x, y, b⟩ := v
  cases b
  · rw [SimpleGraph.degree, hexGraph_neighborFinset_false]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
    simp
  · rw [SimpleGraph.degree, hexGraph_neighborFinset_true]
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp)]
    simp

/-- The a priori bound `c_n ≤ 3ⁿ`, from the general degree bound. -/
theorem hexLattice_sawCount_le_pow (n : ℕ) : saw_count n ≤ 3 ^ n := by
  have h := PeriodicLattice.sawCount_le_pow (L := hexLattice)
    (fun v => le_of_eq (hexGraph_degree_eq_three v)) n
  rwa [hexLattice_sawCount] at h

/-- The a priori bound `μ ≤ 3` for the honeycomb lattice, from the general
degree bound (the sharp value `√(2+√2) < 2` is the main theorem). -/
theorem hexLattice_connectiveConstant_le_three : hexLattice.connectiveConstant ≤ 3 := by
  have h := PeriodicLattice.connectiveConstant_le (L := hexLattice)
    (fun v => le_of_eq (hexGraph_degree_eq_three v))
  simpa using h

end
