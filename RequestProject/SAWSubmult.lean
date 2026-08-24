/-
# Self-avoiding walk counts on the honeycomb lattice

The honeycomb lattice is a periodic lattice (`hexLattice`, see
`RequestProject.PeriodicLatticeHex`), and it is homogeneous with arbitrarily
long self-avoiding walks.  Consequently the general counting theory of
`RequestProject.PeriodicLattice` applies, and gives here:

* `saw_count_vertex_independent` — the number of `n`-step SAWs is the same from
  every vertex;
* `saw_count_submult'` — submultiplicativity `c_{n+m} ≤ c_n · c_m`.

Both are read off from the general theorems
`PeriodicLattice.card_saw_eq_sawCount` and `PeriodicLattice.sawCount_submult`
applied to `hexLattice`.

This file also keeps the walk-level translation and flip maps
(`hexTranslate_walk`, `hexFlip_walk`, `saw_flip`), which are used by the
Hammersley--Welsh files downstream.
-/

import RequestProject.PeriodicLatticeHex

open Real Complex ComplexConjugate Filter Topology

noncomputable section

/-! ## Walk and path mapping under automorphisms -/

/-- Map a walk under translation. -/
def hexTranslate_walk (dx dy : ℤ) {v w : HexVertex} (p : hexGraph.Walk v w) :
    hexGraph.Walk (hexTranslate dx dy v) (hexTranslate dx dy w) := by
  induction p with
  | nil => exact .nil
  | cons hadj _ ih => exact .cons ((hexTranslate_adj dx dy _ _).mp hadj) ih


lemma hexTranslate_walk_length (dx dy : ℤ) {v w : HexVertex} (p : hexGraph.Walk v w) :
    (hexTranslate_walk dx dy p).length = p.length := by
      -- We can prove this by induction on the walk p.
      induction' p with v w p ih;
      · rfl;
      · unfold hexTranslate_walk; aesop;


lemma hexTranslate_walk_isPath (dx dy : ℤ) {v w : HexVertex} (p : hexGraph.Walk v w)
    (hp : p.IsPath) : (hexTranslate_walk dx dy p).IsPath := by
      -- The support of the translated walk is the image of the support of the original walk under the function (fun x => hexTranslate dx dy x).
      have h_support_image : (hexTranslate_walk dx dy p).support = List.map (fun x => hexTranslate dx dy x) p.support := by
        induction' p with v w p ih <;> simp_all +decide [ List.map, hexTranslate_walk ];
      simp_all +decide [ SimpleGraph.Walk.isPath_def ];
      exact List.Nodup.map ( fun x y hxy => by unfold hexTranslate at hxy; aesop ) hp

/-- Map a walk under the flip. -/
def hexFlip_walk {v w : HexVertex} (p : hexGraph.Walk v w) :
    hexGraph.Walk (hexFlip v) (hexFlip w) := by
  induction p with
  | nil => exact .nil
  | cons hadj _ ih => exact .cons ((hexFlip_adj _ _).mp hadj) ih


lemma hexFlip_walk_length {v w : HexVertex} (p : hexGraph.Walk v w) :
    (hexFlip_walk p).length = p.length := by
      -- We can prove this by induction on the length of the walk.
      induction' p with v w p ih;
      · rfl;
      · simp_all +decide [ hexFlip_walk ]


lemma hexFlip_walk_isPath {v w : HexVertex} (p : hexGraph.Walk v w)
    (hp : p.IsPath) : (hexFlip_walk p).IsPath := by
      have h_support : (hexFlip_walk p).support = List.map hexFlip p.support := by
        induction' p with v w p ih <;> simp_all +decide [ List.map, hexFlip_walk ];
      simp_all +decide [ SimpleGraph.Walk.isPath_def ];
      exact List.Nodup.map ( by exact hexFlip_injective ) hp

lemma hexTranslate_walk_support (dx dy : ℤ) {v w : HexVertex} (p : hexGraph.Walk v w) :
    (hexTranslate_walk dx dy p).support = p.support.map (hexTranslate dx dy) := by
      induction p <;> simp_all +decide [ hexTranslate_walk ]


lemma hexTranslate_walk_injective (dx dy : ℤ) {v w : HexVertex}
    (p q : hexGraph.Walk v w)
    (h : hexTranslate_walk dx dy p = hexTranslate_walk dx dy q) : p = q := by
      -- Since hexTranslate is injective, if the translated walks are equal, then their supports must be equal.
      have h_support : p.support = q.support := by
        have h_support : p.support.map (hexTranslate dx dy) = q.support.map (hexTranslate dx dy) := by
          rw [ ← hexTranslate_walk_support, ← hexTranslate_walk_support, h ];
        exact List.map_injective_iff.mpr ( hexTranslate_injective dx dy ) h_support;
      exact SimpleGraph.Walk.ext_support h_support


lemma hexFlip_walk_support {v w : HexVertex} (p : hexGraph.Walk v w) :
    (hexFlip_walk p).support = p.support.map hexFlip := by
      induction p <;> simp_all +decide [ hexFlip_walk ]


lemma hexFlip_walk_injective {v w : HexVertex}
    (p q : hexGraph.Walk v w)
    (h : hexFlip_walk p = hexFlip_walk q) : p = q := by
      apply_fun (fun x => x.support) at h;
      rw [ hexFlip_walk_support, hexFlip_walk_support ] at h;
      have h_support : p.support = q.support := by
        exact List.map_injective_iff.mpr ( hexFlip_injective ) h;
      exact SimpleGraph.Walk.ext_support h_support

/-- Flip a SAW: maps SAW from v to SAW from hexFlip v. -/
def saw_flip {v : HexVertex} {n : ℕ} (s : SAW v n) :
    SAW (hexFlip v) n :=
  ⟨hexFlip s.w,
   ⟨hexFlip_walk s.p.1, hexFlip_walk_isPath s.p.1 s.p.2⟩,
   by rw [hexFlip_walk_length]; exact s.l⟩


lemma saw_flip_injective {v : HexVertex} {n : ℕ} :
    Function.Injective (@saw_flip v n) := by
      intro s₁ s₂ h_eq;
      cases s₁ ; cases s₂ ; simp_all
      injection h_eq;
      have h_flip_eq : ∀ {v w : HexVertex}, hexFlip v = hexFlip w → v = w := by
        unfold hexFlip; aesop;
      have h_flip_walk_eq : ∀ {v w : HexVertex} {p q : hexGraph.Walk v w}, hexFlip_walk p = hexFlip_walk q → p = q := by
        exact fun {v w} {p q} a => hexFlip_walk_injective p q a;
      grind


/-! ## SAW counts, from the general periodic-lattice theory -/

/-- The number of `n`-step SAWs is the same from every vertex of the honeycomb
lattice.  This is the general homogeneity statement
`PeriodicLattice.card_saw_eq_sawCount` for `hexLattice`. -/
lemma saw_count_vertex_independent (v : HexVertex) (n : ℕ) :
    Fintype.card (SAW v n) = saw_count n := by
  have h := PeriodicLattice.card_saw_eq_sawCount hexLattice_isHomogeneous v n
  rw [hexLattice_sawCount] at h
  rw [← h]
  exact Fintype.card_congr (sawEquivLatticeSAW v n)

/-- **Submultiplicativity**: `c_{n+m} ≤ c_n · c_m`.  This is the general
`PeriodicLattice.sawCount_submult` for `hexLattice`. -/
lemma saw_count_submult' : ∀ n m, saw_count (n + m) ≤ saw_count n * saw_count m := by
  intro n m
  have h := PeriodicLattice.sawCount_submult hexLattice_isHomogeneous n m
  rwa [hexLattice_sawCount, hexLattice_sawCount, hexLattice_sawCount] at h

end
