/-
# Periodic lattices and self-avoiding walks

This file introduces an abstract framework for the combinatorics of
self-avoiding walks (SAWs) on a *periodic lattice*: a locally finite simple
graph together with a geometric realization in the complex plane on which a
group `ℤ × ℤ` of translations acts by graph automorphisms, with finitely many
orbits of vertices.

The honeycomb lattice `hexGraph` of `RequestProject.SAW` is one such lattice
(see `RequestProject.PeriodicLatticeHex`), but nothing in this file is specific
to it: all the counting results below hold for an arbitrary periodic lattice,
sometimes under extra hypotheses (vertex homogeneity, existence of arbitrarily
long self-avoiding walks) that are recorded as explicit predicates and verified
for the honeycomb lattice separately.

## Main definitions

* `LatticeSAW G v n` — the type of `n`-step self-avoiding walks of a simple
  graph `G` starting at `v`; this is the graph-level notion underlying the
  hexagonal `SAW` of `RequestProject.SAW`.
* `PeriodicLattice` — the structure of a periodic lattice.
* `PeriodicLattice.sawCount L n` — the number of `n`-step SAWs from `L.origin`.
* `PeriodicLattice.connectiveConstant L` — `inf_{n ≥ 1} c_n^{1/n}`.
* `PeriodicLattice.IsHomogeneous`, `PeriodicLattice.HasLongPaths` — the two
  extra hypotheses used below (both hold for the honeycomb lattice).

## Main results

* `LatticeSAW.card_eq_of_iso` — the SAW count is invariant under graph
  automorphisms.
* `PeriodicLattice.sawCount_submult` — submultiplicativity `c_{n+m} ≤ c_n c_m`.
* `PeriodicLattice.connectiveConstant_isLimit` — Fekete's lemma: `c_n^{1/n}`
  converges to the connective constant.
-/

import RequestProject.SAW

open Filter Topology

noncomputable section

/-! ## Self-avoiding walks on an arbitrary simple graph -/

/-- An `n`-step self-avoiding walk of the simple graph `G` starting at `v`:
a path (a walk with pairwise distinct vertices) of length `n` issued from `v`. -/
structure LatticeSAW {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) where
  /-- the endpoint of the walk -/
  w : V
  /-- the walk itself, as a path of `G` -/
  p : G.Path v w
  /-- the walk has `n` steps -/
  l : p.1.length = n

namespace LatticeSAW

variable {V : Type} {G : SimpleGraph V}

/-- Two SAWs are equal as soon as their underlying (endpoint, walk) pairs are. -/
lemma ext_sigma {v : V} {n : ℕ} {s t : LatticeSAW G v n}
    (h : (⟨s.w, s.p.1⟩ : Σ w, G.Walk v w) = ⟨t.w, t.p.1⟩) : s = t := by
  obtain ⟨w₁, ⟨p₁, hp₁⟩, hl₁⟩ := s
  obtain ⟨w₂, ⟨p₂, hp₂⟩, hl₂⟩ := t
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq] at h2
  subst h2
  rfl

/-! ### Finiteness

The set of `n`-step SAWs from a fixed vertex of a locally finite graph is
finite: peeling off the first step injects the `(n+1)`-step SAWs from `v` into
the (finite) set of pairs consisting of a neighbour `u` of `v` and an `n`-step
SAW from `u`. -/

section Finite

variable [G.LocallyFinite]

/-- Peel off the first step of a nonempty SAW. -/
def tailSAW {v : V} {n : ℕ} (s : LatticeSAW G v (n + 1)) :
    Σ u : G.neighborSet v, LatticeSAW G u.1 n :=
  have hnn : ¬ s.p.1.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.2 (by rw [s.l]; omega)
  ⟨⟨s.p.1.snd, s.p.1.adj_snd hnn⟩,
    ⟨s.w, ⟨s.p.1.tail, s.p.2.tail⟩, by
      have h₁ := SimpleGraph.Walk.length_tail_add_one hnn
      have h₂ := s.l
      simp only
      omega⟩⟩

/-- Rebuild the walk from the peeled-off first step. -/
def consSAW {v : V} {n : ℕ} (x : Σ u : G.neighborSet v, LatticeSAW G u.1 n) :
    Σ w, G.Walk v w :=
  ⟨x.2.w, SimpleGraph.Walk.cons x.1.2 x.2.p.1⟩

omit [G.LocallyFinite] in
lemma consSAW_tailSAW {v : V} {n : ℕ} (s : LatticeSAW G v (n + 1)) :
    consSAW (tailSAW s) = ⟨s.w, s.p.1⟩ := by
  have hnn : ¬ s.p.1.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.2 (by rw [s.l]; omega)
  simp only [consSAW, tailSAW]
  exact congrArg _ (SimpleGraph.Walk.cons_tail_eq _ hnn)

omit [G.LocallyFinite] in
lemma tailSAW_injective {v : V} {n : ℕ} :
    Function.Injective (tailSAW (G := G) (v := v) (n := n)) := by
  intro s t h
  refine ext_sigma ?_
  rw [← consSAW_tailSAW s, ← consSAW_tailSAW t, h]

omit [G.LocallyFinite] in
lemma sigma_eq_nil {v w : V} (p : G.Walk v w) (h : p.length = 0) :
    (⟨w, p⟩ : Σ w, G.Walk v w) = ⟨v, .nil⟩ := by
  cases p with
  | nil => rfl
  | cons h1 q => simp at h

instance instFinite (v : V) (n : ℕ) : Finite (LatticeSAW G v n) := by
  induction n generalizing v with
  | zero =>
    have hsub : ∀ s t : LatticeSAW G v 0, s = t := fun s t =>
      ext_sigma ((sigma_eq_nil s.p.1 s.l).trans (sigma_eq_nil t.p.1 t.l).symm)
    haveI : Subsingleton (LatticeSAW G v 0) := ⟨hsub⟩
    infer_instance
  | succ n ih => exact Finite.of_injective _ (tailSAW_injective (G := G) (v := v) (n := n))

/-- The `n`-step SAWs from a site of a locally finite graph form a finite
type. -/
noncomputable instance instFintype (v : V) (n : ℕ) : Fintype (LatticeSAW G v n) :=
  Fintype.ofFinite _

/-- A degree bound gives an exponential bound on the number of SAWs: if every
site has at most `k` neighbours, there are at most `kⁿ` SAWs of length `n`. -/
theorem card_le_pow {k : ℕ} (hdeg : ∀ u : V, G.degree u ≤ k) (v : V) (n : ℕ) :
    Fintype.card (LatticeSAW G v n) ≤ k ^ n := by
  induction n generalizing v with
  | zero =>
    have hsub : ∀ s t : LatticeSAW G v 0, s = t := fun s t =>
      ext_sigma ((sigma_eq_nil s.p.1 s.l).trans (sigma_eq_nil t.p.1 t.l).symm)
    simpa using Fintype.card_le_one_iff.mpr hsub
  | succ n ih =>
    calc Fintype.card (LatticeSAW G v (n + 1))
        ≤ Fintype.card (Σ u : G.neighborSet v, LatticeSAW G u.1 n) :=
          Fintype.card_le_of_injective _ tailSAW_injective
      _ = ∑ u : G.neighborSet v, Fintype.card (LatticeSAW G u.1 n) := Fintype.card_sigma
      _ ≤ Fintype.card (G.neighborSet v) * k ^ n := by
          simpa [Finset.card_univ, mul_comm] using
            Finset.sum_le_card_nsmul Finset.univ
              (fun u : G.neighborSet v => Fintype.card (LatticeSAW G u.1 n)) (k ^ n)
              (fun u _ => ih u.1)
      _ ≤ k * k ^ n := by
          have := hdeg v
          rw [SimpleGraph.card_neighborSet_eq_degree]
          exact Nat.mul_le_mul_right _ this
      _ = k ^ (n + 1) := by ring

end Finite

/-! ### Invariance under graph automorphisms -/

/-- The image of a SAW under a graph automorphism. -/
def mapIso (f : G ≃g G) {v : V} {n : ℕ} (s : LatticeSAW G v n) :
    LatticeSAW G (f v) n :=
  ⟨f s.w, ⟨s.p.1.map f.toHom,
      SimpleGraph.Walk.map_isPath_of_injective (by exact f.toEquiv.injective) s.p.2⟩,
    by simpa using s.l⟩

lemma mapIso_injective (f : G ≃g G) {v : V} {n : ℕ} :
    Function.Injective (mapIso (G := G) f (v := v) (n := n)) := by
  rintro ⟨w₁, ⟨p₁, hp₁⟩, hl₁⟩ ⟨w₂, ⟨p₂, hp₂⟩, hl₂⟩ h
  have hinj : Function.Injective (f : V → V) := f.toEquiv.injective
  have hw : w₁ = w₂ := hinj (congrArg LatticeSAW.w h)
  subst hw
  refine ext_sigma ?_
  have h2 := congrArg (fun s : LatticeSAW G (f v) n => (⟨s.w, s.p.1⟩ : Σ w, G.Walk (f v) w)) h
  simp only [mapIso, Sigma.mk.injEq, heq_eq_eq, true_and] at h2
  have h3 := SimpleGraph.Walk.map_injective_of_injective (f := f.toHom) (by exact hinj) v w₁ h2
  simp [h3]

/-- The number of `n`-step SAWs from `v` is invariant under graph
automorphisms. -/
lemma card_eq_of_iso [DecidableEq V] [G.LocallyFinite] (f : G ≃g G) (v : V) (n : ℕ) :
    Fintype.card (LatticeSAW G (f v) n) = Fintype.card (LatticeSAW G v n) := by
  refine le_antisymm ?_ (Fintype.card_le_of_injective _ (mapIso_injective f))
  have h := Fintype.card_le_of_injective _ (mapIso_injective (G := G) f.symm (v := f v) (n := n))
  simpa using h

end LatticeSAW

/-! ### Prefixes and suffixes of paths -/

/-- A prefix of a path is a path. -/
lemma walk_take_isPath {V : Type} [DecidableEq V] {G : SimpleGraph V} {v w : V}
    (p : G.Walk v w) (hp : p.IsPath) (n : ℕ) : (p.take n).IsPath := by
  have h := hp.support_nodup
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.take_support_eq_support_take_succ]
  exact h.sublist (List.take_sublist _ _)

/-- A suffix of a path is a path. -/
lemma walk_drop_isPath {V : Type} [DecidableEq V] {G : SimpleGraph V} {v w : V}
    (p : G.Walk v w) (hp : p.IsPath) (n : ℕ) : (p.drop n).IsPath := by
  induction' p with _ _ _ _ ih generalizing n
  · cases n <;> aesop
  · cases n <;> simp_all +decide [SimpleGraph.Walk.drop, SimpleGraph.Walk.cons_isPath_iff]

namespace LatticeSAW

variable {V : Type} {G : SimpleGraph V}

/-! ### Splitting a SAW -/

/-- Split an `(n+m)`-step SAW into its `n`-step prefix and the `m`-step SAW
starting where the prefix ends. -/
def split {v : V} [DecidableEq V] (n m : ℕ) (s : LatticeSAW G v (n + m)) :
    Σ (s₁ : LatticeSAW G v n), LatticeSAW G s₁.w m :=
  ⟨⟨s.p.1.getVert n, ⟨s.p.1.take n, walk_take_isPath s.p.1 s.p.2 n⟩,
      by have := s.l; simp only [SimpleGraph.Walk.take_length]; omega⟩,
   ⟨s.w, ⟨s.p.1.drop n, walk_drop_isPath s.p.1 s.p.2 n⟩,
      by have := s.l; simp only [SimpleGraph.Walk.drop_length]; omega⟩⟩

/-- Concatenation of the two pieces of a split, as a walk. -/
def join {v : V} {n m : ℕ}
    (x : Σ (s₁ : LatticeSAW G v n), LatticeSAW G s₁.w m) : Σ w, G.Walk v w :=
  ⟨x.2.w, x.1.p.1.append x.2.p.1⟩

lemma join_split {v : V} [DecidableEq V] (n m : ℕ) (s : LatticeSAW G v (n + m)) :
    join (split n m s) = ⟨s.w, s.p.1⟩ := by
  simp only [join, split]
  exact congrArg _ (SimpleGraph.Walk.append_take_drop_eq _ _)

lemma split_injective {v : V} [DecidableEq V] (n m : ℕ) :
    Function.Injective (split (G := G) (v := v) n m) := by
  intro s t h
  refine ext_sigma ?_
  rw [← join_split n m s, ← join_split n m t, h]

end LatticeSAW

/-! ## Periodic lattices -/

/-- A **periodic lattice**: a locally finite simple graph, geometrically
realized in the complex plane, carrying an action of the group `ℤ × ℤ` by graph
automorphisms which acts on positions by translation by two `ℝ`-independent
period vectors, and which has finitely many orbits of vertices.

The honeycomb lattice is an instance (`hexLattice`, in
`RequestProject.PeriodicLatticeHex`), and so are the square and triangular
lattices. -/
structure PeriodicLattice where
  /-- the set of sites -/
  V : Type
  /-- the bonds, as a simple graph on the sites -/
  graph : SimpleGraph V
  /-- sites can be told apart -/
  decEqV : DecidableEq V
  /-- adjacency is decidable -/
  adjDec : DecidableRel graph.Adj
  /-- each site has finitely many neighbours -/
  locFin : graph.LocallyFinite
  /-- a distinguished site, the origin -/
  origin : V
  /-- the geometric realization of the sites in the plane -/
  pos : V → ℂ
  /-- first period vector -/
  period₁ : ℂ
  /-- second period vector -/
  period₂ : ℂ
  /-- the two period vectors are `ℝ`-linearly independent -/
  period_indep : ∀ s t : ℝ, (s : ℂ) * period₁ + (t : ℂ) * period₂ = 0 → s = 0 ∧ t = 0
  /-- the translation action of `ℤ × ℤ` on the sites -/
  shift : ℤ × ℤ → V → V
  /-- the trivial translation acts trivially -/
  shift_zero : ∀ v, shift 0 v = v
  /-- the action is additive -/
  shift_add : ∀ a b : ℤ × ℤ, ∀ v, shift (a + b) v = shift a (shift b v)
  /-- translations are graph automorphisms -/
  shift_adj : ∀ (a : ℤ × ℤ) (v w : V), graph.Adj (shift a v) (shift a w) ↔ graph.Adj v w
  /-- translations act on positions by translation by the period vectors -/
  shift_pos : ∀ (a : ℤ × ℤ) (v : V),
    pos (shift a v) = pos v + (a.1 : ℂ) * period₁ + (a.2 : ℂ) * period₂
  /-- a finite set of representatives of the orbits -/
  reps : Finset V
  /-- every site is a translate of a representative -/
  reps_cover : ∀ v : V, ∃ (a : ℤ × ℤ) (r : V), r ∈ reps ∧ v = shift a r

namespace PeriodicLattice

variable (L : PeriodicLattice)

instance : DecidableEq L.V := L.decEqV
instance : DecidableRel L.graph.Adj := L.adjDec
instance : L.graph.LocallyFinite := L.locFin

/-! ### The translations as automorphisms -/

/-- Translation by `a : ℤ × ℤ` is a bijection of the sites. -/
def shiftEquiv (a : ℤ × ℤ) : L.V ≃ L.V where
  toFun := L.shift a
  invFun := L.shift (-a)
  left_inv v := by
    have := L.shift_add (-a) a v
    simp only [neg_add_cancel] at this
    rw [← this, L.shift_zero]
  right_inv v := by
    have := L.shift_add a (-a) v
    simp only [add_neg_cancel] at this
    rw [← this, L.shift_zero]

@[simp] lemma shiftEquiv_apply (a : ℤ × ℤ) (v : L.V) : L.shiftEquiv a v = L.shift a v := rfl

/-- Translation by `a : ℤ × ℤ` is a graph automorphism. -/
def shiftIso (a : ℤ × ℤ) : L.graph ≃g L.graph where
  toEquiv := L.shiftEquiv a
  map_rel_iff' := by intro v w; exact L.shift_adj a v w

@[simp] lemma shiftIso_apply (a : ℤ × ℤ) (v : L.V) : L.shiftIso a v = L.shift a v := rfl

/-! ### Self-avoiding walks on a periodic lattice -/

/-- The `n`-step self-avoiding walks of `L` starting at the site `v`. -/
abbrev SAWs (v : L.V) (n : ℕ) := LatticeSAW L.graph v n

/-- The number `c_n` of `n`-step self-avoiding walks of `L` from the origin. -/
def sawCount (n : ℕ) : ℕ := Fintype.card (LatticeSAW L.graph L.origin n)

/-- The connective constant of `L`, namely `inf_{n ≥ 1} c_n^{1/n}`.
By Fekete's lemma (see `connectiveConstant_isLimit`) this infimum is the limit
of `c_n^{1/n}`. -/
def connectiveConstant : ℝ :=
  sInf ((fun n => (L.sawCount n : ℝ) ^ (1 / (n : ℝ))) '' Set.Ici 1)

/-! ### Extra hypotheses

These are not part of the definition of a periodic lattice (a periodic lattice
may well have inequivalent sites, or be a finite union of finite components),
but they hold for the honeycomb lattice and are what the counting arguments
below need. -/

/-- `L` is *homogeneous* if its automorphism group is transitive on sites: every
site is the image of the origin under some automorphism.  For a periodic lattice
this is automatic on each orbit of the translation group; homogeneity says the
extra symmetries of `L` merge all orbits. -/
def IsHomogeneous : Prop := ∀ v : L.V, ∃ f : L.graph ≃g L.graph, f L.origin = v

/-- `L` has arbitrarily long self-avoiding walks. -/
def HasLongPaths : Prop :=
  ∀ n : ℕ, ∃ (v w : L.V) (p : L.graph.Walk v w), p.IsPath ∧ p.length = n

variable {L}

/-- On a homogeneous lattice the SAW count does not depend on the starting
site. -/
theorem card_saw_eq_sawCount (h : L.IsHomogeneous) (v : L.V) (n : ℕ) :
    Fintype.card (LatticeSAW L.graph v n) = L.sawCount n := by
  obtain ⟨f, hf⟩ := h v
  rw [sawCount, ← hf]
  exact LatticeSAW.card_eq_of_iso f L.origin n

/-- Every translate of the origin carries the same number of SAWs. -/
theorem card_saw_shift (a : ℤ × ℤ) (v : L.V) (n : ℕ) :
    Fintype.card (LatticeSAW L.graph (L.shift a v) n)
      = Fintype.card (LatticeSAW L.graph v n) := by
  have := LatticeSAW.card_eq_of_iso (L.shiftIso a) v n
  simpa using this

/-- **Submultiplicativity** of the SAW counts of a homogeneous periodic
lattice: `c_{n+m} ≤ c_n · c_m`. -/
theorem sawCount_submult (h : L.IsHomogeneous) (n m : ℕ) :
    L.sawCount (n + m) ≤ L.sawCount n * L.sawCount m := by
  calc L.sawCount (n + m)
      = Fintype.card (LatticeSAW L.graph L.origin (n + m)) := rfl
    _ ≤ Fintype.card (Σ s₁ : LatticeSAW L.graph L.origin n, LatticeSAW L.graph s₁.w m) :=
        Fintype.card_le_of_injective _ (LatticeSAW.split_injective n m)
    _ = L.sawCount n * L.sawCount m := by
        rw [Fintype.card_sigma]
        rw [Finset.sum_congr rfl fun s₁ _ => card_saw_eq_sawCount h s₁.w m]
        simp [sawCount]

/-- On a homogeneous lattice with arbitrarily long paths there is at least one
`n`-step SAW from the origin. -/
theorem sawCount_pos (h : L.IsHomogeneous) (hlong : L.HasLongPaths) (n : ℕ) :
    0 < L.sawCount n := by
  obtain ⟨v, w, p, hp, hl⟩ := hlong n
  have : 0 < Fintype.card (LatticeSAW L.graph v n) :=
    Fintype.card_pos_iff.mpr ⟨⟨w, ⟨p, hp⟩, hl⟩⟩
  rwa [card_saw_eq_sawCount h v n] at this

/-- The SAW count is at least `1` in the presence of long paths. -/
theorem one_le_sawCount (h : L.IsHomogeneous) (hlong : L.HasLongPaths) (n : ℕ) :
    1 ≤ L.sawCount n := sawCount_pos h hlong n

/-- **Fekete's lemma** for a homogeneous periodic lattice: `c_n^{1/n}` converges
to the connective constant `inf_{n ≥ 1} c_n^{1/n}`. -/
theorem connectiveConstant_isLimit (h : L.IsHomogeneous) (hlong : L.HasLongPaths) :
    Filter.Tendsto (fun n => (L.sawCount n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds L.connectiveConstant) := by
  have ha_pos : ∀ n, (0 : ℝ) < (L.sawCount n : ℝ) := fun n =>
    Nat.cast_pos.mpr (sawCount_pos h hlong n)
  have ha_submult : ∀ n m, (L.sawCount (n + m) : ℝ) ≤ (L.sawCount n : ℝ) * (L.sawCount m : ℝ) :=
    fun n m => by exact_mod_cast sawCount_submult h n m
  obtain ⟨μ, hμ⟩ := fekete_submultiplicative ha_pos ha_submult
  suffices hμc : μ = L.connectiveConstant by rw [← hμc]; exact hμ
  apply le_antisymm
  · refine' le_csInf _ _ <;> norm_num [connectiveConstant]
    intro n hn
    have h_le : ∀ k ≥ 1, (L.sawCount (k * n) : ℝ) ^ (1 / (k * n : ℝ))
        ≤ (L.sawCount n : ℝ) ^ (1 / (n : ℝ)) := by
      intro k hk
      have h_le : (L.sawCount (k * n) : ℝ) ≤ (L.sawCount n : ℝ) ^ k := by
        induction hk <;> simp_all +decide [Nat.succ_mul, pow_succ']
        exact le_trans (ha_submult _ _)
          (by nlinarith [show (0 : ℝ) < L.sawCount n from
            by exact_mod_cast sawCount_pos h hlong n])
      convert Real.rpow_le_rpow (by positivity) h_le _ using 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf; norm_num [show k ≠ 0 by omega]
      · positivity
    have h_lim_le : Filter.Tendsto (fun k : ℕ => (L.sawCount (k * n) : ℝ) ^ (1 / (k * n : ℝ)))
        Filter.atTop (nhds μ) := by
      convert hμ.comp (Filter.tendsto_id.atTop_mul_const' <| Nat.cast_pos.mpr hn) using 2
      norm_num
    exact le_of_tendsto h_lim_le
      (Filter.eventually_atTop.mpr ⟨1, fun k hk => by simpa using h_le k hk⟩)
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds hμ
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    exact csInf_le ⟨0, Set.forall_mem_image.mpr fun n _ =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ ⟨n, hn, rfl⟩

/-- The connective constant of a homogeneous periodic lattice with long paths is
at least `1`. -/
theorem one_le_connectiveConstant (h : L.IsHomogeneous) (hlong : L.HasLongPaths) :
    1 ≤ L.connectiveConstant := by
  refine le_csInf (Set.Nonempty.image _ ⟨1, le_refl 1⟩) ?_
  rintro x ⟨n, hn, rfl⟩
  exact Real.one_le_rpow (mod_cast one_le_sawCount h hlong n) (by
    have : (0:ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    positivity)

/-- In particular the connective constant is positive. -/
theorem connectiveConstant_pos (h : L.IsHomogeneous) (hlong : L.HasLongPaths) :
    0 < L.connectiveConstant :=
  lt_of_lt_of_le zero_lt_one (one_le_connectiveConstant h hlong)

/-! ### Consequences of periodicity -/

/-- Distinct translations move a site to sites with distinct positions; in
particular they move it to distinct sites. -/
theorem shift_injective_index (v : L.V) :
    Function.Injective (fun a : ℤ × ℤ => L.shift a v) := by
  intro a b hab
  have hpos : L.pos (L.shift a v) = L.pos (L.shift b v) := congrArg L.pos hab
  rw [L.shift_pos, L.shift_pos] at hpos
  have h0 : ((a.1 - b.1 : ℤ) : ℂ) * L.period₁ + ((a.2 - b.2 : ℤ) : ℂ) * L.period₂ = 0 := by
    push_cast
    linear_combination hpos
  obtain ⟨h1, h2⟩ := L.period_indep ((a.1 - b.1 : ℤ) : ℝ) ((a.2 - b.2 : ℤ) : ℝ) (by
    push_cast
    push_cast at h0
    linear_combination h0)
  have h1' : a.1 = b.1 := by exact_mod_cast sub_eq_zero.mp (by exact_mod_cast h1)
  have h2' : a.2 = b.2 := by exact_mod_cast sub_eq_zero.mp (by exact_mod_cast h2)
  exact Prod.ext h1' h2'

/-- A periodic lattice has infinitely many sites. -/
theorem infinite_sites (M : PeriodicLattice) : Infinite M.V :=
  Infinite.of_injective _ (shift_injective_index M.origin)

/-! ### A priori bound from the degree -/

/-- If every site of `L` has at most `k` neighbours then `c_n ≤ kⁿ`. -/
theorem sawCount_le_pow {k : ℕ} (hdeg : ∀ v : L.V, L.graph.degree v ≤ k) (n : ℕ) :
    L.sawCount n ≤ k ^ n :=
  LatticeSAW.card_le_pow hdeg L.origin n

/-- If every site of `L` has at most `k` neighbours then the connective constant
of `L` is at most `k`. -/
theorem connectiveConstant_le {k : ℕ} (hdeg : ∀ v : L.V, L.graph.degree v ≤ k) :
    L.connectiveConstant ≤ k := by
  have hmem : ((L.sawCount 1 : ℝ) ^ (1 / (1 : ℝ)))
      ∈ (fun n => (L.sawCount n : ℝ) ^ (1 / (n : ℝ))) '' Set.Ici 1 := by
    exact ⟨1, le_refl 1, by norm_num⟩
  have hbdd : BddBelow ((fun n => (L.sawCount n : ℝ) ^ (1 / (n : ℝ))) '' Set.Ici 1) :=
    ⟨0, Set.forall_mem_image.mpr fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  refine le_trans (csInf_le hbdd hmem) ?_
  have h1 : (L.sawCount 1 : ℝ) ^ (1 / (1 : ℝ)) = (L.sawCount 1 : ℝ) := by norm_num
  rw [h1]
  have := sawCount_le_pow hdeg 1
  simpa using (Nat.cast_le (α := ℝ)).2 this

end PeriodicLattice

end
