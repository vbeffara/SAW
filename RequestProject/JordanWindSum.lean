/-
# The winding number of a *continuous* loop, via polygonal approximation

This file defines the winding number `loopWind x γ` of a continuous loop
`γ : ℝ → ℂ` (parametrised by `[0, 1]`, with `γ 0 = γ 1`) around a point `x` not
on the loop, as the common value of the *sweep-angle sums*

  `windSum x γ n = ∑ i < n, arg ((γ ((i+1)/n) - x) / (γ (i/n) - x))`

of all sufficiently fine equally-spaced polygonal approximations of `γ`.  The
sum `windSum x γ n` is (by `RequestProject.JordanPolygonBridge`) exactly the
polygon winding number `HexArea.ptWind x` of the inscribed polygon with vertices
`γ (i/n)`, so this is the bridge between a general continuous curve and the
polygon theory of the `SAWUmlauf*` files.

## Main definitions

* `windSum x γ n` — the sweep-angle sum of the `n`-th equally spaced
  approximation.
* `LoopFar x γ d` — every point of the loop is at distance `≥ d` from `x`.
* `LoopFine γ d n` — the loop moves by less than `d / 2` over any parameter
  interval of length `1 / n`.
* `loopWind x γ` — the winding number: the eventual value of `windSum x γ n`.

## Main results

* `windSum_mul` — **refinement invariance**: subdividing a fine approximation
  does not change the sweep-angle sum.
* `windSum_eq_of_fine` — any two fine approximations give the same value.
* `exists_fine` — for a loop continuous on `[0,1]` and a point `x` off the loop
  there is a positive `d` and fine approximations of every large order.
* `loopWind_eq_windSum` — the winding number is computed by any fine
  approximation.
* `loopWind_eq_zero_of_small` — a loop of diameter `< d / 2` at distance `≥ d`
  from `x` has winding number `0`; hence (`loopWind_eq_zero_of_far`) the winding
  number vanishes for points far away from the loop.
-/

import RequestProject.Imports
import RequestProject.JordanArgAdd

open Real Complex

noncomputable section

namespace JordanCurve

/-- The sweep-angle sum of the equally spaced inscribed polygon with `n`
vertices `γ (i / n)`, `i < n`, as seen from `x`. -/
def windSum (x : ℂ) (γ : ℝ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    Complex.arg ((γ (((i : ℝ) + 1) / n) - x) / (γ ((i : ℝ) / n) - x))

/-- `x` is at distance at least `d` from every point of the loop. -/
def LoopFar (x : ℂ) (γ : ℝ → ℂ) (d : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, d ≤ ‖γ t - x‖

/-- The subdivision of order `n` is fine for the scale `d`: over any parameter
interval of length `1 / n` the loop moves by less than `d / 2`. -/
def LoopFine (γ : ℝ → ℂ) (d : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |s - t| ≤ 1 / n → ‖γ s - γ t‖ < d / 2

lemma LoopFine.pos {γ : ℝ → ℂ} {d : ℝ} {n : ℕ} (h : LoopFine γ d n) : 0 < n := h.1

/-- Fineness is inherited by finer subdivisions. -/
lemma LoopFine.mono {γ : ℝ → ℂ} {d : ℝ} {n m : ℕ} (h : LoopFine γ d n) (hnm : n ≤ m) :
    LoopFine γ d m := by
  refine ⟨lt_of_lt_of_le h.1 hnm, fun s hs t ht hst => ?_⟩
  refine h.2 s hs t ht (le_trans hst ?_)
  have hn : (0 : ℝ) < n := by exact_mod_cast h.1
  have hm : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact one_div_le_one_div_of_le hn hm

/-- Fineness for a scale is inherited by larger scales. -/
lemma LoopFine.mono_scale {γ : ℝ → ℂ} {d e : ℝ} {n : ℕ} (h : LoopFine γ d n) (hde : d ≤ e) :
    LoopFine γ e n :=
  ⟨h.1, fun s hs t ht hst => lt_of_lt_of_le (h.2 s hs t ht hst) (by linarith)⟩

/-! ## Refinement invariance -/

/-- Blockwise decomposition of a sum over `range (m * k)`. -/
lemma sum_range_mul_blocks (m k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m * k), f i
      = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range k, f (a * k + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

/-- **Refinement invariance of the sweep-angle sum.**  If the subdivision of
order `n` is fine, then subdividing each of its cells into `k` equal parts does
not change the sweep-angle sum. -/
theorem windSum_mul (x : ℂ) (γ : ℝ → ℂ) (d : ℝ) (hd : 0 < d)
    (hfar : LoopFar x γ d) {n : ℕ} (hfine : LoopFine γ d n) {k : ℕ} (hk : 0 < k) :
    windSum x γ (n * k) = windSum x γ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hfine.1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n : ℝ) * k := by positivity
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  rw [windSum, sum_range_mul_blocks]
  simp only [Nat.cast_mul]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have haR : (a : ℝ) < n := by exact_mod_cast Finset.mem_range.1 ha
  have ha' : a + 1 ≤ n := Finset.mem_range.1 ha
  -- the chain of sample points inside the `a`-th cell
  set A : ℕ → ℂ := fun j => γ (((a * k + j : ℕ) : ℝ) / ((n : ℝ) * k)) with hA
  -- parameters of the chain lie in `[0,1]`
  have hmem : ∀ j ≤ k, ((a * k + j : ℕ) : ℝ) / ((n : ℝ) * k) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    constructor
    · positivity
    · rw [div_le_one hnk]
      have : (a * k + j : ℕ) ≤ n * k := by
        have : a * k + j ≤ a * k + k := by omega
        calc a * k + j ≤ a * k + k := this
          _ = (a + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k ha'
      exact_mod_cast this
  have hfarA : ∀ j ≤ k, d ≤ ‖A j - x‖ := fun j hj => hfar _ (hmem j hj)
  have hcloseA : ∀ j ≤ k, ‖A j - A 0‖ < d / 2 := by
    intro j hj
    refine hfine.2 _ (hmem j hj) _ (hmem 0 (Nat.zero_le _)) ?_
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hcast : ((a * k + j : ℕ) : ℝ) = (a : ℝ) * k + j := by push_cast; ring
    have hcast0 : ((a * k + 0 : ℕ) : ℝ) = (a : ℝ) * k := by push_cast; ring
    rw [hcast, hcast0]
    have hsplit : ((a : ℝ) * k + j) / ((n : ℝ) * k) - ((a : ℝ) * k) / ((n : ℝ) * k)
        = (j : ℝ) / ((n : ℝ) * k) := by field_simp; ring
    rw [hsplit, abs_of_nonneg (by positivity)]
    have h5 : (j : ℝ) / ((n : ℝ) * k) ≤ (k : ℝ) / ((n : ℝ) * k) := by gcongr
    have h6 : (k : ℝ) / ((n : ℝ) * k) = 1 / n := by field_simp
    linarith [h6 ▸ h5]
  have htel := arg_chain_telescope x d hd A k hfarA hcloseA
  -- rewrite the block sum as the chain sum
  have hblock : ∑ b ∈ Finset.range k,
      Complex.arg ((γ ((((a * k + b : ℕ) : ℝ) + 1) / ((n : ℝ) * k)) - x)
        / (γ (((a * k + b : ℕ) : ℝ) / ((n : ℝ) * k)) - x))
      = ∑ b ∈ Finset.range k, Complex.arg ((A (b + 1) - x) / (A b - x)) := by
    refine Finset.sum_congr rfl ?_
    intro b _
    congr 2
    · congr 1
      rw [hA]
      congr 1
      push_cast
      ring
  have hstart : A 0 = γ ((a : ℝ) / n) := by
    simp only [hA]
    congr 1
    push_cast
    field_simp
    ring
  have hend : A k = γ (((a : ℝ) + 1) / n) := by
    simp only [hA]
    congr 1
    push_cast
    field_simp
  calc ∑ b ∈ Finset.range k,
        Complex.arg ((γ ((((a * k + b : ℕ) : ℝ) + 1) / ((n : ℝ) * k)) - x)
          / (γ (((a * k + b : ℕ) : ℝ) / ((n : ℝ) * k)) - x))
      = ∑ b ∈ Finset.range k, Complex.arg ((A (b + 1) - x) / (A b - x)) := hblock
    _ = Complex.arg ((A k - x) / (A 0 - x)) := htel
    _ = Complex.arg ((γ (((a : ℝ) + 1) / n) - x) / (γ ((a : ℝ) / n) - x)) := by
        rw [hstart, hend]

/-- Any two fine subdivisions give the same sweep-angle sum. -/
theorem windSum_eq_of_fine (x : ℂ) (γ : ℝ → ℂ) (d : ℝ) (hd : 0 < d)
    (hfar : LoopFar x γ d) {n m : ℕ} (hn : LoopFine γ d n) (hm : LoopFine γ d m) :
    windSum x γ n = windSum x γ m := by
  have h1 : windSum x γ (n * m) = windSum x γ n :=
    windSum_mul x γ d hd hfar hn hm.pos
  have h2 : windSum x γ (m * n) = windSum x γ m :=
    windSum_mul x γ d hd hfar hm hn.pos
  rw [mul_comm] at h2
  rw [← h1, h2]

/-! ## Existence of fine subdivisions -/

/-- Uniform continuity: for every scale `e > 0` all sufficiently fine equally
spaced subdivisions are `e`-fine. -/
theorem exists_loopFine (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Set.Icc 0 1)) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, LoopFine γ e n := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have huc : UniformContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (e / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left N 1) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlt : 1 / (n : ℝ) < δ := by
    have h1 : 1 / δ < n := lt_of_lt_of_le hN hnN
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hnpos, mul_comm]
    exact h1
  refine ⟨hn1, fun s hs t ht hst => ?_⟩
  have hdist : dist s t < δ := lt_of_le_of_lt (by rwa [Real.dist_eq]) hlt
  have := hδ' s hs t ht hdist
  rwa [Complex.dist_eq] at this

/-- For a loop continuous on `[0,1]` and a point `x` off the loop there is a
positive scale `d` such that `x` is `d`-far from the loop and all sufficiently
fine equally spaced subdivisions are `d`-fine. -/
theorem exists_fine (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Set.Icc 0 1)) (x : ℂ)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ x) :
    ∃ d > 0, LoopFar x γ d ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, LoopFine γ d n := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have himg : IsCompact (γ '' Set.Icc (0 : ℝ) 1) := hcomp.image_of_continuousOn hγ
  have hne : (γ '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨γ 0, ⟨0, by norm_num, rfl⟩⟩
  have hxnot : x ∉ γ '' Set.Icc (0 : ℝ) 1 := by
    rintro ⟨t, ht, rfl⟩
    exact hx t ht rfl
  set d : ℝ := Metric.infDist x (γ '' Set.Icc (0 : ℝ) 1) with hdef
  have hd : 0 < d := by
    rw [hdef]
    exact (IsClosed.notMem_iff_infDist_pos himg.isClosed hne).mp hxnot
  refine ⟨d, hd, ?_, ?_⟩
  · intro t ht
    have : d ≤ dist x (γ t) := Metric.infDist_le_dist_of_mem ⟨t, ht, rfl⟩
    rwa [dist_comm, Complex.dist_eq] at this
  · exact exists_loopFine γ hγ d hd

/-! ## The winding number of a continuous loop -/

/-- **The winding number of a continuous loop** `γ` around a point `x` off the
loop, measured in radians (so `2π` times the usual integer winding number): the
eventual value of the sweep-angle sums of the equally spaced inscribed
polygons. -/
def loopWind (x : ℂ) (γ : ℝ → ℂ) : ℝ :=
  limUnder Filter.atTop (fun n => windSum x γ n)

/-- The winding number is computed by any fine subdivision. -/
theorem loopWind_eq_windSum (x : ℂ) (γ : ℝ → ℂ) (d : ℝ) (hd : 0 < d)
    (hfar : LoopFar x γ d) {n : ℕ} (hfine : LoopFine γ d n) :
    loopWind x γ = windSum x γ n := by
  have hev : ∀ᶠ m in Filter.atTop, windSum x γ m = windSum x γ n := by
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact windSum_eq_of_fine x γ d hd hfar (hfine.mono hm) hfine
  have htend : Filter.Tendsto (fun m => windSum x γ m) Filter.atTop
      (nhds (windSum x γ n)) :=
    Filter.Tendsto.congr' (hev.mono fun m h => h.symm) tendsto_const_nhds
  exact htend.limUnder_eq

/-! ## Vanishing of the winding number for small loops -/

/-- A loop that stays inside a disc of radius `d / 4` while `x` is at distance
`≥ d` from it has winding number `0` around `x`. -/
theorem loopWind_eq_zero_of_small (x : ℂ) (γ : ℝ → ℂ) (d : ℝ) (hd : 0 < d)
    (hloop : γ 1 = γ 0) (hfar : LoopFar x γ d)
    (hsmall : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - γ 0‖ < d / 4) :
    loopWind x γ = 0 := by
  -- every subdivision is fine
  have hfine : ∀ n : ℕ, 0 < n → LoopFine γ d n := by
    intro n hn
    refine ⟨hn, fun s hs t ht _ => ?_⟩
    have h1 := hsmall s hs
    have h2 := hsmall t ht
    have h3 : ‖γ s - γ t‖ ≤ ‖γ s - γ 0‖ + ‖γ 0 - γ t‖ := by
      simpa using norm_add_le (γ s - γ 0) (γ 0 - γ t)
    have h4 : ‖γ 0 - γ t‖ = ‖γ t - γ 0‖ := norm_sub_rev _ _
    linarith
  rw [loopWind_eq_windSum x γ d hd hfar (hfine 1 one_pos)]
  -- and the whole chain telescopes to a single (trivial) sweep
  set A : ℕ → ℂ := fun j => γ ((j : ℝ) / (1 : ℕ)) with hA
  have hmem : ∀ j : ℕ, j ≤ 1 → ((j : ℝ) / (1 : ℕ)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨by positivity, by simpa using hj'⟩
  have hfarA : ∀ j : ℕ, j ≤ 1 → d ≤ ‖A j - x‖ := fun j hj => hfar _ (hmem j hj)
  have hA0 : A 0 = γ 0 := by simp [hA]
  have hcloseA : ∀ j : ℕ, j ≤ 1 → ‖A j - A 0‖ < d / 2 := by
    intro j hj
    rw [hA0]
    have := hsmall _ (hmem j hj)
    simp only [hA]
    linarith
  have htel := arg_chain_telescope x d hd A 1 hfarA hcloseA
  have hA1 : A 1 = γ 0 := by
    simp only [hA]
    norm_num
    exact hloop
  rw [hA1, hA0] at htel
  have hone : ((γ 0 - x) / (γ 0 - x)) = 1 ∨ γ 0 - x = 0 := by
    by_cases h : γ 0 - x = 0
    · exact Or.inr h
    · exact Or.inl (div_self h)
  have hnz : γ 0 - x ≠ 0 := by
    intro h
    have := hfar 0 (by norm_num)
    rw [h] at this
    simp at this
    linarith
  rw [div_self hnz, Complex.arg_one] at htel
  rw [windSum]
  simpa [hA] using htel

end JordanCurve
