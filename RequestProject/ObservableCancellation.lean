/-
# Where else does the parafermionic observable cancel?

The heart of Duminil-Copin and Smirnov's proof (Lemma 1 of *"The connective
constant of the honeycomb lattice equals √(2+√2)"*, formalized elsewhere in this
project) is a purely local, purely algebraic cancellation at a vertex `v` of the
honeycomb lattice: with the spin `σ = 5/8` and the fugacity
`x = x_c = 1/(2 cos (π/8))`,

* the contributions of a **pair** of walks visiting all three mid-edges at `v`
  (the same edges, with the attached loop explored in the two directions) cancel;
* the contributions of a **triplet** consisting of a walk stopping at one
  mid-edge and its two one-step prolongations cancel.

This file asks the natural follow-up question: *on which other planar lattices
does this cancellation occur?*

## The set-up

Only three ingredients of the lattice enter the two identities:

* the vertex is **trivalent** (this is what makes the pairing and tripling of
  walks possible in the first place);
* the three **gaps** `α, β, γ > 0` between consecutive edges at the vertex,
  measured counterclockwise, with `α + β + γ = 2π`.  A walk that comes in along
  one edge and leaves along the edge at counterclockwise offset `g` turns by
  `g - π`, and the coefficient of the corresponding mid-edge in the vertex
  relation is its direction `e^{ig}` relative to the entry edge;
* the winding accumulated by the loop of a *pair*, which is `∓2π` by the
  Umlaufsatz (the sign being fixed by the fact that the walk arrives from
  outside the loop, `a` being on the boundary of a simply connected domain).

`Cancels s x α β γ` below packages the six resulting complex identities: three
triplet relations and three pair relations, one for each choice of the entry
edge.

## Main results

* `cancels_of_phase` — a sufficient criterion: it suffices that the three gaps
  have a common *phase* `φ ≡ g(1-s) + sπ (mod 2π)`, that `2x cos φ = -1`, and
  that `cos (φ + sπ) = 0`.
* `honeycomb_cancels` — the classical solution: the honeycomb lattice
  (`α = β = γ = 2π/3`) with `σ = 5/8` and `x = 1/(2 cos (π/8))`.
* `honeycomb_dense_cancels` — a *second* solution on the honeycomb lattice, with
  spin `σ = -1/8` and the other fugacity `x = 1/(2 sin (π/8))`.
* `flatHex_cancels` — **another lattice**: the trivalent lattice whose vertex
  angles are `(2π/19, 18π/19, 18π/19)`, with spin `σ = -11/8` and the *same*
  critical fugacity `x = 1/(2 cos (π/8))`.  It is realized by the plane tiling by
  the centrally symmetric convex hexagon with those angles; that this vertex
  figure closes up into a hexagon is `flatHex_vertex_closes`.
* `cancels_iff` — the complete local classification (the criterion above is also
  necessary).
* `pair_forces_spin_quantized` — a rigidity statement: cancellation forces
  `8σ ∈ 5 + 2ℤ`.
* `fugacity_dichotomy` — on *any* trivalent lattice the fugacity must be one of
  the two honeycomb values `1/√(2+√2)` and `1/√(2-√2)`.
* `honeycomb_unique_at_five_eighths` — at the physical spin `σ = 5/8` the
  honeycomb angles are the *only* possibility.
* `gap_values_at_flat_spin` — at the spin `σ = -11/8` of `flatHex_cancels` the
  only possible angles are `2π/19`, `18π/19` and `34π/19`.
* `not_cancels_squareOctagon`, `not_cancels_triangleDodecagon`,
  `not_cancels_squareHexDodecagon` — the three other Archimedean trivalent
  lattices (`4.8.8`, `3.12.12`, `4.6.12`) admit *no* spin at all.
-/

import RequestProject.SAW

open Real Complex ComplexConjugate

noncomputable section

namespace Parafermion

/-! ## Unit complex exponentials -/

/-- `expI θ = e^{iθ}`. -/
def expI (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma expI_eq (θ : ℝ) : expI θ = Real.cos θ + Real.sin θ * Complex.I := by
  rw [expI, Complex.exp_mul_I]
  push_cast [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

lemma expI_ne_zero (θ : ℝ) : expI θ ≠ 0 := Complex.exp_ne_zero _

lemma expI_add (a b : ℝ) : expI (a + b) = expI a * expI b := by
  simp only [expI, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma expI_zero : expI 0 = 1 := by simp [expI]

lemma expI_pi : expI π = -1 := by rw [expI_eq]; simp

/-- `e^{iθ}` is `2π`-periodic. -/
lemma expI_add_int_mul_two_pi (θ : ℝ) (k : ℤ) : expI (θ + k * (2 * π)) = expI θ := by
  have h : ((θ + k * (2 * π) : ℝ) : ℂ) * Complex.I
      = (θ : ℝ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by push_cast; ring
  rw [expI, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, expI]

lemma expI_congr {θ ψ : ℝ} (k : ℤ) (h : θ = ψ + k * (2 * π)) : expI θ = expI ψ := by
  rw [h, expI_add_int_mul_two_pi]

/-- `e^{iθ} + e^{-iθ} = 2 cos θ`. -/
lemma expI_add_expI_neg (θ : ℝ) : expI θ + expI (-θ) = 2 * (Real.cos θ : ℂ) := by
  rw [expI_eq, expI_eq, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `e^{iA} + e^{iB} = 0` exactly when `A - B` is an odd multiple of `π`. -/
lemma expI_add_eq_zero_iff (A B : ℝ) :
    expI A + expI B = 0 ↔ ∃ k : ℤ, A - B = π + k * (2 * π) := by
  constructor
  · intro h
    have h1 : expI (A - B - π) = 1 := by
      have hmul : expI (A - B - π) * expI B * expI π = expI A := by
        rw [← expI_add, ← expI_add]
        congr 1
        ring
      have hA : expI A = -expI B := by linear_combination h
      rw [expI_pi, hA] at hmul
      have hcan : expI (A - B - π) * expI B = 1 * expI B := by linear_combination -hmul
      exact mul_right_cancel₀ (expI_ne_zero B) hcan
    rw [expI, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    have hcast : ((A - B - π : ℝ) : ℂ) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      rw [hn]
      push_cast
      ring
    have := Complex.ofReal_injective hcast
    linarith [this]
  · rintro ⟨k, hk⟩
    have hA : A = (B + π) + k * (2 * π) := by linarith
    rw [expI_congr k hA, expI_add, expI_pi]
    ring

/-! ## The local relations at a trivalent vertex -/

/-- The turn angle of a walk that arrives at a vertex along one edge and leaves along the
edge whose direction makes a counterclockwise angle `g` with the arrival edge. -/
def turn (g : ℝ) : ℝ := g - π

/-- The contribution, relative to the entry mid-edge, of prolonging a walk through the
vertex to the mid-edge at counterclockwise offset `g`: the direction `e^{ig}` of that
mid-edge, the parafermionic weight `e^{-iσ·turn}` of the turn, and one extra step of
fugacity `x`. -/
def stepTerm (s x g : ℝ) : ℂ := (x : ℂ) * (expI g * expI (-(s * turn g)))

/-- The contribution, relative to the entry mid-edge, of a walk that goes through the
vertex, runs around a loop of total winding `W` and ends at the mid-edge at
counterclockwise offset `g`.  (The two walks of a *pair* have the same length, so the
fugacity plays no role here.) -/
def loopTerm (s g W : ℝ) : ℂ := expI g * expI (-(s * W))

/-- The phase `f(g) = g(1-σ) + σπ` attached to the counterclockwise offset `g`. -/
def phase (s g : ℝ) : ℝ := g * (1 - s) + s * π

lemma stepTerm_eq (s x g : ℝ) : stepTerm s x g = (x : ℂ) * expI (phase s g) := by
  rw [stepTerm, ← expI_add, phase, turn]
  ring_nf

lemma loopTerm_eq (s g W : ℝ) : loopTerm s g W = expI (g - s * W) := by
  rw [loopTerm, ← expI_add]
  ring_nf

/-- The three *triplet* relations at a trivalent vertex with counterclockwise gaps
`α, β, γ`: a walk stopping at one of the three mid-edges, together with its two
prolongations through the vertex, contributes zero. -/
def TripletCancels (s x α β γ : ℝ) : Prop :=
  1 + stepTerm s x α + stepTerm s x (α + β) = 0 ∧
  1 + stepTerm s x β + stepTerm s x (β + γ) = 0 ∧
  1 + stepTerm s x γ + stepTerm s x (γ + α) = 0

/-- The three *pair* relations at a trivalent vertex with counterclockwise gaps
`α, β, γ`: a walk visiting all three mid-edges, together with the walk using the same
edges but exploring the attached loop in the opposite direction, contributes zero.  The
loop contributes a winding `∓2π`. -/
def PairCancels (s α β γ : ℝ) : Prop :=
  loopTerm s α (α - 2 * π) + loopTerm s (α + β) (α + β) = 0 ∧
  loopTerm s β (β - 2 * π) + loopTerm s (β + γ) (β + γ) = 0 ∧
  loopTerm s γ (γ - 2 * π) + loopTerm s (γ + α) (γ + α) = 0

/-- The parafermionic observable with spin `s` and fugacity `x` *cancels* at a trivalent
vertex whose counterclockwise gaps are `α, β, γ` if both the triplet and the pair
relations hold there. -/
structure Cancels (s x α β γ : ℝ) : Prop where
  /-- the gaps are positive -/
  alpha_pos : 0 < α
  /-- the gaps are positive -/
  beta_pos : 0 < β
  /-- the gaps are positive -/
  gamma_pos : 0 < γ
  /-- the gaps at a vertex add up to a full turn -/
  sum_eq : α + β + γ = 2 * π
  /-- the fugacity is a positive real -/
  x_pos : 0 < x
  /-- the triplet relations -/
  triplet : TripletCancels s x α β γ
  /-- the pair relations -/
  pair : PairCancels s α β γ

/-! ## A sufficient criterion -/

/-- The phase of a *double* gap is minus the phase of the remaining gap, up to `2π`. -/
lemma phase_double {s u v w : ℝ} (h : u + v + w = 2 * π) :
    phase s (u + v) = -(phase s w) + (1 : ℤ) * (2 * π) := by
  have huv : u + v = 2 * π - w := by linarith
  rw [phase, phase, huv]
  push_cast
  ring

/-- The contribution of the walk of a pair that ends at the *entry* side, in terms of the
phase of its gap. -/
lemma loopTerm_entry {s g φ : ℝ} (k : ℤ) (h : phase s g = φ + k * (2 * π)) :
    loopTerm s g (g - 2 * π) = expI (φ + s * π) := by
  rw [loopTerm_eq]
  refine expI_congr k ?_
  simp only [phase] at h
  linear_combination h

/-- The contribution of the walk of a pair that ends at the far mid-edge, in terms of the
phase of the remaining gap. -/
lemma loopTerm_exit {s u v w φ : ℝ} (huvw : u + v + w = 2 * π) (k : ℤ)
    (h : phase s w = φ + k * (2 * π)) :
    loopTerm s (u + v) (u + v) = expI (-(φ + s * π)) := by
  rw [loopTerm_eq]
  refine expI_congr (1 - k) ?_
  simp only [phase] at h
  push_cast
  linear_combination (1 - s) * huvw - h

/-- **Sufficient criterion for cancellation.**  If the three gaps of a trivalent vertex
have a common phase `φ` modulo `2π`, and if `2x cos φ = -1` and `cos (φ + sπ) = 0`, then
the observable of spin `s` and fugacity `x` cancels at that vertex. -/
theorem cancels_of_phase {s x α β γ φ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = 2 * π) (hx : 0 < x)
    (kα : ℤ) (hpα : phase s α = φ + kα * (2 * π))
    (kβ : ℤ) (hpβ : phase s β = φ + kβ * (2 * π))
    (kγ : ℤ) (hpγ : phase s γ = φ + kγ * (2 * π))
    (hcos : 2 * x * Real.cos φ = -1)
    (hcos' : Real.cos (φ + s * π) = 0) :
    Cancels s x α β γ := by
  -- the triplet identity `1 + x e^{iφ} + x e^{-iφ} = 0`
  have key : (1 : ℂ) + (x : ℂ) * expI φ + (x : ℂ) * expI (-φ) = 0 := by
    have h2 : (x : ℂ) * expI φ + (x : ℂ) * expI (-φ) = (x : ℂ) * (2 * (Real.cos φ : ℂ)) := by
      rw [← mul_add, expI_add_expI_neg]
    rw [add_assoc, h2, show (x : ℂ) * (2 * (Real.cos φ : ℂ)) = ((2 * x * Real.cos φ : ℝ) : ℂ) by
      push_cast; ring, hcos]
    push_cast
    ring
  -- the pair identity `e^{i(φ+sπ)} + e^{-i(φ+sπ)} = 0`
  have keyp : expI (φ + s * π) + expI (-(φ + s * π)) = 0 := by
    rw [expI_add_expI_neg, hcos']
    push_cast
    ring
  have negp : ∀ (g : ℝ) (k : ℤ), phase s g = φ + k * (2 * π) →
      expI (-(phase s g)) = expI (-φ) := by
    intro g k h
    exact expI_congr (-k) (by rw [h]; push_cast; ring)
  have trip : ∀ (u v w : ℝ) (ku kw : ℤ), u + v + w = 2 * π → phase s u = φ + ku * (2 * π) →
      phase s w = φ + kw * (2 * π) → 1 + stepTerm s x u + stepTerm s x (u + v) = 0 := by
    intro u v w ku kw huvw hu hw
    rw [stepTerm_eq, stepTerm_eq, expI_congr ku hu,
      expI_congr (1 : ℤ) (phase_double (s := s) huvw), negp w kw hw]
    exact key
  have prs : ∀ (u v w : ℝ) (ku kw : ℤ), u + v + w = 2 * π → phase s u = φ + ku * (2 * π) →
      phase s w = φ + kw * (2 * π) →
      loopTerm s u (u - 2 * π) + loopTerm s (u + v) (u + v) = 0 := by
    intro u v w ku kw huvw hu hw
    rw [loopTerm_entry ku hu, loopTerm_exit huvw kw hw]
    exact keyp
  exact ⟨hα, hβ, hγ, hsum, hx,
    ⟨trip α β γ kα kγ hsum hpα hpγ,
     trip β γ α kβ kα (by linarith) hpβ hpα,
     trip γ α β kγ kβ (by linarith) hpγ hpβ⟩,
    ⟨prs α β γ kα kγ hsum hpα hpγ,
     prs β γ α kβ kα (by linarith) hpβ hpα,
     prs γ α β kγ kβ (by linarith) hpγ hpβ⟩⟩

/-! ## Three solutions -/

lemma cos_pi_div_eight_pos : 0 < Real.cos (π / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma sin_pi_div_eight_pos : 0 < Real.sin (π / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

lemma cos_seven_pi_div_eight : Real.cos (7 * π / 8) = -Real.cos (π / 8) := by
  rw [show (7 * π / 8 : ℝ) = π - π / 8 by ring, Real.cos_pi_sub]

lemma cos_five_pi_div_eight : Real.cos (5 * π / 8) = -Real.sin (π / 8) := by
  rw [show (5 * π / 8 : ℝ) = π / 2 + π / 8 by ring, Real.cos_add]
  simp

lemma cos_three_pi_div_two : Real.cos (3 * π / 2) = 0 := by
  rw [show (3 * π / 2 : ℝ) = π + π / 2 by ring, Real.cos_add]
  simp

lemma cos_nine_pi_div_eight : Real.cos (9 * π / 8) = -Real.cos (π / 8) := by
  rw [show (9 * π / 8 : ℝ) = π + π / 8 by ring, Real.cos_add]
  simp

lemma cos_three_pi_div_eight : Real.cos (3 * π / 8) = Real.sin (π / 8) := by
  rw [show (3 * π / 8 : ℝ) = π / 2 - π / 8 by ring, Real.cos_pi_div_two_sub]

/-- **The honeycomb lattice** (Duminil-Copin–Smirnov): vertex angles `2π/3`, spin
`σ = 5/8`, fugacity `x_c = 1/(2 cos (π/8)) = 1/√(2+√2)`. -/
theorem honeycomb_cancels :
    Cancels (5 / 8) (1 / (2 * Real.cos (π / 8))) (2 * π / 3) (2 * π / 3) (2 * π / 3) := by
  have hc := cos_pi_div_eight_pos
  refine cancels_of_phase (φ := 7 * π / 8) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos]) (by ring) (by positivity)
    0 (by simp [phase]; ring) 0 (by simp [phase]; ring) 0 (by simp [phase]; ring) ?_ ?_
  · rw [cos_seven_pi_div_eight]
    field_simp
  · rw [show (7 * π / 8 + 5 / 8 * π : ℝ) = 3 * π / 2 by ring, cos_three_pi_div_two]

/-- A **second solution on the honeycomb lattice**: the same vertex angles `2π/3`, but
spin `σ = -1/8` and the other fugacity `x = 1/(2 sin (π/8)) = 1/√(2-√2)`. -/
theorem honeycomb_dense_cancels :
    Cancels (-(1 / 8)) (1 / (2 * Real.sin (π / 8))) (2 * π / 3) (2 * π / 3) (2 * π / 3) := by
  have hs := sin_pi_div_eight_pos
  refine cancels_of_phase (φ := 5 * π / 8) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos]) (by ring) (by positivity)
    0 (by simp [phase]; ring) 0 (by simp [phase]; ring) 0 (by simp [phase]; ring) ?_ ?_
  · rw [cos_five_pi_div_eight]
    field_simp
  · rw [show (5 * π / 8 + -(1 / 8) * π : ℝ) = π / 2 by ring, Real.cos_pi_div_two]

/-- **Another lattice.**  The trivalent lattice whose vertex angles are
`(2π/19, 18π/19, 18π/19)` — realized by the plane tiling by the centrally symmetric
convex hexagon with these angles — carries a cancelling parafermionic observable, with
spin `σ = -11/8` and with the *same* critical fugacity `1/(2 cos (π/8)) = 1/√(2+√2)` as
the honeycomb lattice. -/
theorem flatHex_cancels :
    Cancels (-(11 / 8)) (1 / (2 * Real.cos (π / 8)))
      (2 * π / 19) (18 * π / 19) (18 * π / 19) := by
  have hc := cos_pi_div_eight_pos
  refine cancels_of_phase (φ := 7 * π / 8) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos]) (by ring) (by positivity)
    (-1) (by simp [phase]; ring) 0 (by simp [phase]; ring) 0 (by simp [phase]; ring) ?_ ?_
  · rw [cos_seven_pi_div_eight]
    field_simp
  · rw [show (7 * π / 8 + -(11 / 8) * π : ℝ) = -(π / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]

/-- The vertex figure of the new lattice closes up: the three edge vectors at a vertex,
in the directions `0`, `2π/19` and `20π/19` and with lengths `1`, `1` and `2 cos (π/19)`,
add up to zero.  Equivalently, the hexagon with angles `(2π/19, 18π/19, 18π/19,
2π/19, 18π/19, 18π/19)` and these side lengths closes up; being convex and centrally
symmetric, it tiles the plane by translations, and the resulting tiling is the lattice of
`flatHex_cancels`. -/
theorem flatHex_vertex_closes :
    (1 : ℂ) * expI 0 + (1 : ℂ) * expI (2 * π / 19)
      + ((2 * Real.cos (π / 19) : ℝ) : ℂ) * expI (2 * π / 19 + 18 * π / 19) = 0 := by
  have h1 : expI (2 * π / 19 + 18 * π / 19) = -expI (π / 19) := by
    rw [show (2 * π / 19 + 18 * π / 19 : ℝ) = π / 19 + π by ring, expI_add, expI_pi]
    ring
  have h2 : (1 : ℂ) * expI 0 + (1 : ℂ) * expI (2 * π / 19)
      = ((2 * Real.cos (π / 19) : ℝ) : ℂ) * expI (π / 19) := by
    calc (1 : ℂ) * expI 0 + (1 : ℂ) * expI (2 * π / 19)
        = expI (π / 19) * (expI (-(π / 19)) + expI (π / 19)) := by
          rw [mul_add, ← expI_add, ← expI_add, show (π / 19 + -(π / 19) : ℝ) = 0 by ring,
            show (π / 19 + π / 19 : ℝ) = 2 * π / 19 by ring]
          ring
      _ = expI (π / 19) * (2 * (Real.cos (π / 19) : ℂ)) := by
          rw [add_comm, expI_add_expI_neg]
      _ = ((2 * Real.cos (π / 19) : ℝ) : ℂ) * expI (π / 19) := by push_cast; ring
  rw [h1, h2]
  ring

/-! ## Rigidity -/

/-- Each pair relation says that a gap angle satisfies a congruence modulo `2π`. -/
lemma pair_relation (s u v : ℝ)
    (h : loopTerm s u (u - 2 * π) + loopTerm s (u + v) (u + v) = 0) :
    ∃ k : ℤ, 2 * π * s - v * (1 - s) = π + k * (2 * π) := by
  rw [loopTerm_eq, loopTerm_eq, expI_add_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith [hk]⟩

/-- The three pair relations pin each gap angle down modulo `2π`. -/
theorem pair_forces_gap_congruence {s α β γ : ℝ} (h : PairCancels s α β γ) :
    (∃ k : ℤ, 2 * π * s - α * (1 - s) = π + k * (2 * π)) ∧
    (∃ k : ℤ, 2 * π * s - β * (1 - s) = π + k * (2 * π)) ∧
    (∃ k : ℤ, 2 * π * s - γ * (1 - s) = π + k * (2 * π)) :=
  ⟨pair_relation s γ α h.2.2, pair_relation s α β h.1, pair_relation s β γ h.2.1⟩

/-- **Quantization of the spin.**  Cancellation at a trivalent vertex forces
`σ = (5 + 2K)/8` for some integer `K`; the honeycomb value `σ = 5/8` is the case
`K = 0`. -/
theorem pair_forces_spin_quantized {s α β γ : ℝ} (h : PairCancels s α β γ)
    (hsum : α + β + γ = 2 * π) : ∃ K : ℤ, s = (5 + 2 * K) / 8 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := pair_forces_gap_congruence h
  refine ⟨a + b + c, ?_⟩
  have hπ : π ≠ 0 := ne_of_gt pi_pos
  have hkey : π * (8 * s - (5 + 2 * ((a : ℝ) + b + c))) = 0 := by
    linear_combination ha + hb + hc + (1 - s) * hsum
  rcases mul_eq_zero.mp hkey with h0 | h0
  · exact absurd h0 hπ
  · push_cast
    linarith

/-- **At the physical spin `σ = 5/8` the honeycomb is the only possibility.**  Any
trivalent vertex at which the observable of spin `5/8` cancels has all three angles equal
to `2π/3`. -/
theorem honeycomb_unique_at_five_eighths {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = 2 * π) (h : PairCancels (5 / 8) α β γ) :
    α = 2 * π / 3 ∧ β = 2 * π / 3 ∧ γ = 2 * π / 3 := by
  have hπ := pi_pos
  have main : ∀ g : ℝ, 0 < g → g < 2 * π →
      (∃ k : ℤ, 2 * π * (5 / 8 : ℝ) - g * (1 - 5 / 8) = π + k * (2 * π)) → g = 2 * π / 3 := by
    intro g hg hg' ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    rw [hk0] at hk
    push_cast at hk
    linarith
  obtain ⟨hA, hB, hC⟩ := pair_forces_gap_congruence h
  exact ⟨main α hα (by linarith) hA, main β hβ (by linarith) hB, main γ hγ (by linarith) hC⟩

/-- **The angles of the new lattice are forced by its spin.**  At the spin `σ = -11/8` of
`flatHex_cancels`, the only gap angles allowed by the pair relations are `2π/19`,
`18π/19` and `34π/19`; the vertex figure of `flatHex_cancels` uses the first two. -/
theorem gap_values_at_flat_spin {g : ℝ} (hg0 : 0 < g) (hg : g < 2 * π)
    (h : ∃ k : ℤ, 2 * π * (-(11 / 8) : ℝ) - g * (1 - -(11 / 8)) = π + k * (2 * π)) :
    g = 2 * π / 19 ∨ g = 18 * π / 19 ∨ g = 34 * π / 19 := by
  have hpi := pi_pos
  obtain ⟨k, hk⟩ := h
  have key : 19 * g + 30 * π + 16 * ((k : ℝ) * π) = 0 := by linear_combination (-8 : ℝ) * hk
  have hub : k ≤ -2 := by
    by_contra hcon
    push_neg at hcon
    have : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcon
    nlinarith
  have hlb : -4 ≤ k := by
    by_contra hcon
    push_neg at hcon
    have : (k : ℝ) ≤ -5 := by exact_mod_cast Int.le_sub_one_of_lt hcon
    nlinarith
  interval_cases k <;> push_cast at key
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)

/-- Two different gap angles at the same vertex force a strong congruence on the spin. -/
lemma gap_difference {s g g' : ℝ} (h : ∃ k : ℤ, 2 * π * s - g * (1 - s) = π + k * (2 * π))
    (h' : ∃ k : ℤ, 2 * π * s - g' * (1 - s) = π + k * (2 * π)) :
    ∃ m : ℤ, (g - g') * (1 - s) = m * (2 * π) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  exact ⟨k' - k, by push_cast; linarith⟩

/-- The `4.8.8` (square–octagon) lattice, with vertex angles `(π/2, 3π/4, 3π/4)`, carries
no cancelling observable, for any spin and any fugacity. -/
theorem not_cancels_squareOctagon (s x : ℝ) :
    ¬ Cancels s x (π / 2) (3 * π / 4) (3 * π / 4) := by
  intro hC
  have hπ : π ≠ 0 := ne_of_gt pi_pos
  obtain ⟨hA, hB, _⟩ := pair_forces_gap_congruence hC.pair
  obtain ⟨m, hm⟩ := gap_difference hA hB
  obtain ⟨K, hK⟩ := pair_forces_spin_quantized hC.pair hC.sum_eq
  -- the difference of the two angles is `-π/4`, so `1 - s = 8m` and `8s = 5 + 2K`
  have hs : π * ((1 - s) + 8 * (m : ℝ)) = 0 := by linear_combination (-4 : ℝ) * hm
  have hs' : (1 : ℝ) - s + 8 * m = 0 := by
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact absurd h0 hπ
    · exact h0
  have : ((8 + 64 * m : ℤ) : ℝ) = ((5 + 2 * K : ℤ) : ℝ) := by push_cast; linarith
  have hz : (8 + 64 * m : ℤ) = 5 + 2 * K := by exact_mod_cast this
  omega

/-- The `3.12.12` (triangle–dodecagon) lattice, with vertex angles `(π/3, 5π/6, 5π/6)`,
carries no cancelling observable, for any spin and any fugacity. -/
theorem not_cancels_triangleDodecagon (s x : ℝ) :
    ¬ Cancels s x (π / 3) (5 * π / 6) (5 * π / 6) := by
  intro hC
  have hπ : π ≠ 0 := ne_of_gt pi_pos
  obtain ⟨hA, hB, _⟩ := pair_forces_gap_congruence hC.pair
  obtain ⟨m, hm⟩ := gap_difference hA hB
  obtain ⟨K, hK⟩ := pair_forces_spin_quantized hC.pair hC.sum_eq
  have hs : π * ((1 - s) + 4 * (m : ℝ)) = 0 := by linear_combination (-2 : ℝ) * hm
  have hs' : (1 : ℝ) - s + 4 * m = 0 := by
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact absurd h0 hπ
    · exact h0
  have : ((8 + 32 * m : ℤ) : ℝ) = ((5 + 2 * K : ℤ) : ℝ) := by push_cast; linarith
  have hz : (8 + 32 * m : ℤ) = 5 + 2 * K := by exact_mod_cast this
  omega

/-- The `4.6.12` lattice, with vertex angles `(π/2, 2π/3, 5π/6)`, carries no cancelling
observable, for any spin and any fugacity. -/
theorem not_cancels_squareHexDodecagon (s x : ℝ) :
    ¬ Cancels s x (π / 2) (2 * π / 3) (5 * π / 6) := by
  intro hC
  have hπ : π ≠ 0 := ne_of_gt pi_pos
  obtain ⟨hA, hB, _⟩ := pair_forces_gap_congruence hC.pair
  obtain ⟨m, hm⟩ := gap_difference hA hB
  obtain ⟨K, hK⟩ := pair_forces_spin_quantized hC.pair hC.sum_eq
  have hs : π * ((1 - s) + 12 * (m : ℝ)) = 0 := by linear_combination (-6 : ℝ) * hm
  have hs' : (1 : ℝ) - s + 12 * m = 0 := by
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact absurd h0 hπ
    · exact h0
  have : ((8 + 96 * m : ℤ) : ℝ) = ((5 + 2 * K : ℤ) : ℝ) := by push_cast; linarith
  have hz : (8 + 96 * m : ℤ) = 5 + 2 * K := by exact_mod_cast this
  omega

/-! ## The fugacity is always one of the two honeycomb values -/

/-- Under the pair relations every gap has phase `3sπ - π` modulo `2π`. -/
lemma phase_eq_of_pair {s g : ℝ} (h : ∃ k : ℤ, 2 * π * s - g * (1 - s) = π + k * (2 * π)) :
    ∃ k : ℤ, phase s g = (3 * s * π - π) + k * (2 * π) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  simp only [phase]
  push_cast
  linear_combination -hk

/-- **The triplet relations pin down the fugacity**: `2x cos (3sπ - π) = -1`. -/
theorem triplet_forces_fugacity {s x α β γ : ℝ} (h : Cancels s x α β γ) :
    2 * x * Real.cos (3 * s * π - π) = -1 := by
  obtain ⟨hA, _, hC⟩ := pair_forces_gap_congruence h.pair
  obtain ⟨kα, hkα⟩ := phase_eq_of_pair hA
  obtain ⟨kγ, hkγ⟩ := phase_eq_of_pair hC
  have h1 := h.triplet.1
  rw [stepTerm_eq, stepTerm_eq, expI_congr kα hkα,
    expI_congr (1 : ℤ) (phase_double (s := s) h.sum_eq),
    expI_congr (-kγ) (show -(phase s γ) = -(3 * s * π - π) + (-kγ : ℤ) * (2 * π) by
      rw [hkγ]; push_cast; ring)] at h1
  have h3 : (1 : ℂ) + 2 * (x : ℂ) * ((Real.cos (3 * s * π - π) : ℝ) : ℂ) = 0 := by
    linear_combination h1 - (x : ℂ) * expI_add_expI_neg (3 * s * π - π)
  have h4 : (1 : ℝ) + 2 * x * Real.cos (3 * s * π - π) = 0 := by
    have := congrArg Complex.re h3
    simpa [-Complex.ofReal_cos] using this
  linarith

/-- **The fugacity is rigid.**  On *any* trivalent lattice carrying a cancelling
parafermionic observable, the fugacity is one of the two honeycomb critical values
`1/(2 cos (π/8)) = 1/√(2+√2)` (the dilute point) and `1/(2 sin (π/8)) = 1/√(2-√2)` (the
dense point). -/
theorem fugacity_dichotomy {s x α β γ : ℝ} (h : Cancels s x α β γ) :
    x = 1 / (2 * Real.cos (π / 8)) ∨ x = 1 / (2 * Real.sin (π / 8)) := by
  have hx := h.x_pos
  have hcpos := cos_pi_div_eight_pos
  have hspos := sin_pi_div_eight_pos
  have hfug := triplet_forces_fugacity h
  obtain ⟨K, hK⟩ := pair_forces_spin_quantized h.pair h.sum_eq
  obtain ⟨q, r, hr0, hr8, hKqr⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 8 ∧ K = 8 * q + r :=
    ⟨K / 8, K % 8, by omega, by omega, by omega⟩
  have hcos : Real.cos (3 * s * π - π) = -Real.cos (π / 8) ∨
      Real.cos (3 * s * π - π) = -Real.sin (π / 8) ∨
      Real.cos (3 * s * π - π) = Real.cos (π / 8) ∨
      Real.cos (3 * s * π - π) = Real.sin (π / 8) := by
    subst hKqr
    interval_cases r
    · rw [show 3 * s * π - π = 7 * π / 8 + ((3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, cos_seven_pi_div_eight]
      exact Or.inl rfl
    · rw [show 3 * s * π - π = -(3 * π / 8) + ((1 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg,
        cos_three_pi_div_eight]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [show 3 * s * π - π = 3 * π / 8 + ((1 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, cos_three_pi_div_eight]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [show 3 * s * π - π = 9 * π / 8 + ((1 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, cos_nine_pi_div_eight]
      exact Or.inl rfl
    · rw [show 3 * s * π - π = -(π / 8) + ((2 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [show 3 * s * π - π = 5 * π / 8 + ((2 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, cos_five_pi_div_eight]
      exact Or.inr (Or.inl rfl)
    · rw [show 3 * s * π - π = -(5 * π / 8) + ((3 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg,
        cos_five_pi_div_eight]
      exact Or.inr (Or.inl rfl)
    · rw [show 3 * s * π - π = π / 8 + ((3 + 3 * q : ℤ) : ℝ) * (2 * π) by
        rw [hK]; push_cast; ring, Real.cos_add_int_mul_two_pi]
      exact Or.inr (Or.inr (Or.inl rfl))
  rcases hcos with hc | hc | hc | hc
  · left
    rw [hc] at hfug
    field_simp
    linarith
  · right
    rw [hc] at hfug
    field_simp
    linarith
  · exfalso
    rw [hc] at hfug
    nlinarith
  · exfalso
    rw [hc] at hfug
    nlinarith

/-- **The pair relations force `cos (3sπ - π + sπ) = 0`.** -/
theorem pair_forces_cos_zero {s x α β γ : ℝ} (h : Cancels s x α β γ) :
    Real.cos ((3 * s * π - π) + s * π) = 0 := by
  obtain ⟨hA, _, hC⟩ := pair_forces_gap_congruence h.pair
  obtain ⟨kα, hkα⟩ := phase_eq_of_pair hA
  obtain ⟨kγ, hkγ⟩ := phase_eq_of_pair hC
  have h1 := h.pair.1
  rw [loopTerm_entry kα hkα, loopTerm_exit h.sum_eq kγ hkγ, expI_add_expI_neg] at h1
  have h2 : 2 * Real.cos ((3 * s * π - π) + s * π) = 0 := by
    have := congrArg Complex.re h1
    simpa [-Complex.ofReal_cos] using this
  linarith

/-- **The complete local classification.**  A trivalent vertex with counterclockwise gaps
`α, β, γ` carries a cancelling observable of spin `s` and fugacity `x > 0` if and only if
the three gaps share the phase `φ = 3sπ - π` modulo `2π`, the fugacity satisfies
`2x cos φ = -1`, and `cos (φ + sπ) = 0`. -/
theorem cancels_iff {s x α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = 2 * π) (hx : 0 < x) :
    Cancels s x α β γ ↔
      ((∃ k : ℤ, phase s α = (3 * s * π - π) + k * (2 * π)) ∧
       (∃ k : ℤ, phase s β = (3 * s * π - π) + k * (2 * π)) ∧
       (∃ k : ℤ, phase s γ = (3 * s * π - π) + k * (2 * π)) ∧
       2 * x * Real.cos (3 * s * π - π) = -1 ∧
       Real.cos ((3 * s * π - π) + s * π) = 0) := by
  constructor
  · intro h
    obtain ⟨hA, hB, hC⟩ := pair_forces_gap_congruence h.pair
    exact ⟨phase_eq_of_pair hA, phase_eq_of_pair hB, phase_eq_of_pair hC,
      triplet_forces_fugacity h, pair_forces_cos_zero h⟩
  · rintro ⟨⟨kα, hkα⟩, ⟨kβ, hkβ⟩, ⟨kγ, hkγ⟩, hcos, hcos'⟩
    exact cancels_of_phase hα hβ hγ hsum hx kα hkα kβ hkβ kγ hkγ hcos hcos'

/-! ## Consistency with the formalized paper -/

/-- The honeycomb solution, stated with the constants `sigma = 5/8` and
`xc = 1/√(2+√2)` of the formalized paper. -/
theorem honeycomb_cancels_paper : Cancels sigma xc (2 * π / 3) (2 * π / 3) (2 * π / 3) := by
  have hx : xc = 1 / (2 * Real.cos (π / 8)) := by
    simp only [xc, sqrt_two_add_sqrt_two_eq]
  have hs : sigma = 5 / 8 := rfl
  rw [hs, hx]
  exact honeycomb_cancels

end Parafermion
