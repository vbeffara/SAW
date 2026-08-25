/-
# Counting the escape contributions of the finite strips

This file supplies the combinatorial input for the *first* branch of the case
split of `RequestProject/SAWStripEscapeLimit.lean`: if the escape defect of the
infinite strip is positive, the partition function diverges at `x_c`.

The escape defect of the finite strip `S_{T,L}` is (Lemma 2) the real part of
the sum of the boundary terms over the *escape* mid-edges, i.e. the mid-edges
that leave `S_{T,L}` neither through the left diagonal (`α`), nor through the
right diagonal (`β`), nor at the starting vertex.  The geometric point proved
here is that such a mid-edge leaves the strip through its *top or bottom*
side:

  `epair_endpoint_x` : an escape mid-edge `(v, w)` of `S_{T,L}` has `v.1 = ±L`,

and moreover `w` is then one of two explicitly described neighbours of `v`
(`epair_shape`).  Consequently a single configuration contributes to the escape
defect for **exactly one** width `L`, and the partial sums `∑_L E_{T,L}` are
bounded by a constant times the partition function `Z(x_c)`.
-/

import RequestProject.Imports
import RequestProject.SAWStripBoundarySum
import RequestProject.SAWPaperChain
import RequestProject.SAWFreshTrailPath

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## A finite family of self-avoiding walks weighs at most `Z(x_c)` -/

/-- If a finite family is mapped injectively to self-avoiding walks from
`paperStart` in a length-preserving way, its total `x_c`-weight is at most
`Z(x_c)`. -/
lemma saw_family_sum_le_Z {ι : Type*} (F : Finset ι) (len : ι → ℕ)
    (f : ι → Σ n : ℕ, SAW paperStart n) (hinj : Set.InjOn f F)
    (hlen : ∀ i ∈ F, (f i).1 = len i)
    (hZ : Summable (fun n => (saw_count n : ℝ) * xc ^ n)) :
    ∑ i ∈ F, xc ^ (len i) ≤ ∑' n, (saw_count n : ℝ) * xc ^ n := by
  classical
  have hxc : (0:ℝ) ≤ xc := xc_pos.le
  have transport : ∀ (m n : ℕ) (t : SAW paperStart m) (h : m = n),
      (⟨n, h ▸ t⟩ : Σ k, SAW paperStart k) = ⟨m, t⟩ := by
    intro m n t h; subst h; rfl
  have h1 : ∑ i ∈ F, xc ^ (len i)
      = ∑ n ∈ F.image len, ((F.filter (fun i => len i = n)).card : ℝ) * xc ^ n := by
    rw [Finset.sum_image']
    intro i hi
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
    simp [mul_comm]
  have h2 : ∀ n ∈ F.image len,
      ((F.filter (fun i => len i = n)).card : ℝ) ≤ (saw_count n : ℝ) := by
    intro n _
    have hsub : (F.filter (fun i => len i = n)).image f ⊆
        (Finset.univ : Finset (SAW paperStart n)).image
          (fun t => (⟨n, t⟩ : Σ m, SAW paperStart m)) := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_filter] at hz ⊢
      obtain ⟨i, ⟨hiF, hin⟩, rfl⟩ := hz
      have hm : (f i).1 = n := by rw [hlen i hiF, hin]
      exact ⟨hm ▸ (f i).2, Finset.mem_univ _, by rw [transport _ _ _ hm]⟩
    have hcard : (F.filter (fun i => len i = n)).card
        ≤ ((Finset.univ : Finset (SAW paperStart n)).image
            (fun t => (⟨n, t⟩ : Σ m, SAW paperStart m))).card := by
      rw [← Finset.card_image_of_injOn
        (hinj.mono (fun x hx => (Finset.mem_filter.1 hx).1))]
      exact Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ sigma_mk_injective] at hcard
    have : Fintype.card (SAW paperStart n) = saw_count n := saw_count_paperStart n
    simp only [Finset.card_univ, this] at hcard
    exact_mod_cast hcard
  rw [h1]
  calc ∑ n ∈ F.image len, ((F.filter (fun i => len i = n)).card : ℝ) * xc ^ n
      ≤ ∑ n ∈ F.image len, (saw_count n : ℝ) * xc ^ n := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact mul_le_mul_of_nonneg_right (h2 n hn) (pow_nonneg hxc _)
    _ ≤ ∑' n, (saw_count n : ℝ) * xc ^ n :=
        hZ.sum_le_tsum _ (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hxc _))

/-! ## Norms -/

/-- Every hex edge has unit length in the embedding. -/
lemma midDir_norm_one {v w : HexVertex} (h : hexGraph.Adj v w) : ‖midDir v w‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have main : ∀ a b : HexVertex, a.2.2 = false → hexGraph.Adj a b → ‖midDir a b‖ = 1 := by
    intro a b ha hab
    rcases hexEdge_dir a b ha hab with hd | hd | hd <;>
      simp only [midDir, hd] <;>
      [skip; rw [Complex.norm_def, Complex.normSq_mk]; rw [Complex.norm_def, Complex.normSq_mk]]
    · simp
    · rw [show (-1/2 * (-1/2) + Real.sqrt 3/2 * (Real.sqrt 3/2)) = 1 by nlinarith]; simp
    · rw [show (-1/2 * (-1/2) + -(Real.sqrt 3/2) * -(Real.sqrt 3/2)) = 1 by nlinarith]; simp
  rcases hb : v.2.2 with _ | _
  · exact main v w hb h
  · have hw : w.2.2 = false := by
      rcases h with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · rw [h1] at hb; exact absurd hb (by simp)
      · exact h2
    have := main w v hw h.symm
    rw [midDir_antisymm] at this
    simpa using this

/-- The weight of a configuration has modulus `x_c^ℓ`. -/
lemma freshTrail_weight_norm {T L : ℕ} {v w : HexVertex} (γ : FreshTrail T L v w) :
    ‖γ.weight‖ = xc ^ (γ.walk.length + 1) := by
  simp only [FreshTrail.weight, walkWeight, FreshTrail.len]
  rw [norm_mul, Complex.norm_exp]
  simp [abs_of_nonneg xc_pos.le]

/-! ## Escape mid-edges leave through the top or the bottom -/

/-- **Shape of an escape mid-edge.**  A boundary mid-edge of `S_{T,L}` that is
neither the starting one nor an `α`- nor a `β`-mid-edge leaves the strip through
its top or bottom side: the `x`-coordinate of its inner endpoint is `±L`, and
the outer endpoint is one of two explicit neighbours. -/
lemma epair_shape (T L : ℕ) {p : HexVertex × HexVertex}
    (hp : p ∈ bdryPairs T L) (he : IsEPair T p) :
    (p.1.1 = (L : ℤ) ∧ p.1.2.2 = true ∧
        (p.2 = (p.1.1, p.1.2.1, false) ∨ p.2 = (p.1.1, p.1.2.1 - 1, false))) ∨
    (p.1.1 = -(L : ℤ) ∧ p.1.2.2 = false ∧
        (p.2 = (p.1.1, p.1.2.1, true) ∨ p.2 = (p.1.1, p.1.2.1 + 1, true))) := by
  obtain ⟨v, w⟩ := p
  obtain ⟨hin, hadj, hout⟩ := mem_bdryPairs.1 hp
  obtain ⟨hstart, hA, hB⟩ := he
  obtain ⟨x, y, b⟩ := v
  obtain ⟨x', y', b'⟩ := w
  simp only [IsStartPair, IsAPair, IsBPair, paperStart, Prod.mk.injEq,
    not_and] at hstart hA hB
  simp only [PaperFinStrip, PaperInfStrip] at hin hout
  rcases hadj with ⟨hb, hb', h3 | h3 | h3⟩ | ⟨hb, hb', h3 | h3 | h3⟩ <;>
    simp_all <;> omega

/-- The width is determined by the escape mid-edge. -/
lemma epair_width_eq (T L : ℕ) {p : HexVertex × HexVertex}
    (hp : p ∈ bdryPairs T L) (he : IsEPair T p) : (L : ℤ) = |p.1.1| := by
  rcases epair_shape T L hp he with ⟨hx, -, -⟩ | ⟨hx, -, -⟩ <;>
    rw [hx] <;> simp

/-! ## Escape configurations -/

/-- An **escape configuration** of the strip `S_{T,L}`: an escape mid-edge
together with a configuration ending on it. -/
def EscConfig (T L : ℕ) : Type :=
  Σ p : {p : HexVertex × HexVertex // p ∈ (bdryPairs T L).filter (IsEPair T)},
    FreshTrail T L p.1.1 p.1.2

instance escConfig_finite (T L : ℕ) : Finite (EscConfig T L) := by
  unfold EscConfig; infer_instance

noncomputable instance freshTrail_fintype (T L : ℕ) (v w : HexVertex) :
    Fintype (FreshTrail T L v w) := Fintype.ofFinite _

noncomputable instance escConfig_fintype (T L : ℕ) : Fintype (EscConfig T L) :=
  inferInstanceAs (Fintype (Σ p : {p : HexVertex × HexVertex //
    p ∈ (bdryPairs T L).filter (IsEPair T)}, FreshTrail T L p.1.1 p.1.2))

namespace EscConfig

variable {T L : ℕ}

/-- The escape mid-edge of an escape configuration. -/
def pair (c : EscConfig T L) : HexVertex × HexVertex := c.1.1

/-- The configuration itself. -/
def trail (c : EscConfig T L) : FreshTrail T L c.pair.1 c.pair.2 := c.2

/-- The number of edges of the configuration. -/
def len (c : EscConfig T L) : ℕ := c.trail.walk.length

lemma mem_bdry (c : EscConfig T L) : c.pair ∈ bdryPairs T L :=
  (Finset.mem_filter.1 c.1.2).1

lemma isE (c : EscConfig T L) : IsEPair T c.pair := (Finset.mem_filter.1 c.1.2).2

lemma ne_start (c : EscConfig T L) : c.pair.1 ≠ paperStart := c.isE.1

/-- The self-avoiding walk underlying an escape configuration. -/
def saw (c : EscConfig T L) : SAW paperStart c.len := c.trail.toSAW c.ne_start

/-- Which of the two possible escape mid-edges at `c.pair.1` is used. -/
def side (c : EscConfig T L) : Bool := decide (c.pair.2.2.1 = c.pair.1.2.1)

end EscConfig

/-! ## The escape term is dominated by the weight of its configurations -/

lemma escape_term_re_le (T L : ℕ) :
    (∑ p ∈ (bdryPairs T L).filter (IsEPair T), bdryTerm T L p).re
      ≤ ∑ c : EscConfig T L, xc ^ (c.len + 1) := by
  classical
  have h1 : (∑ p ∈ (bdryPairs T L).filter (IsEPair T), bdryTerm T L p).re
      ≤ ‖∑ p ∈ (bdryPairs T L).filter (IsEPair T), bdryTerm T L p‖ :=
    Complex.re_le_norm _
  have h2 : ‖∑ p ∈ (bdryPairs T L).filter (IsEPair T), bdryTerm T L p‖
      ≤ ∑ p ∈ (bdryPairs T L).filter (IsEPair T), ‖bdryTerm T L p‖ :=
    norm_sum_le _ _
  have h3 : ∀ p ∈ (bdryPairs T L).filter (IsEPair T),
      ‖bdryTerm T L p‖ ≤ ∑ γ : FreshTrail T L p.1 p.2, xc ^ (γ.walk.length + 1) := by
    intro p hp
    have hadj : hexGraph.Adj p.1 p.2 := (mem_bdryPairs.1 (Finset.mem_filter.1 hp).1).2.1
    calc ‖bdryTerm T L p‖ = ‖midDir p.1 p.2‖ * ‖freshObs T L p.1 p.2‖ := by
          rw [bdryTerm, norm_mul]
      _ = ‖freshObs T L p.1 p.2‖ := by rw [midDir_norm_one hadj, one_mul]
      _ = ‖∑ γ : FreshTrail T L p.1 p.2, γ.weight‖ := by rw [freshObs, tsum_fintype]
      _ ≤ ∑ γ : FreshTrail T L p.1 p.2, ‖γ.weight‖ := norm_sum_le _ _
      _ = ∑ γ : FreshTrail T L p.1 p.2, xc ^ (γ.walk.length + 1) :=
          Finset.sum_congr rfl fun γ _ => freshTrail_weight_norm γ
  have h4 : ∑ p ∈ (bdryPairs T L).filter (IsEPair T), ‖bdryTerm T L p‖
      ≤ ∑ c : EscConfig T L, xc ^ (c.len + 1) := by
    calc ∑ p ∈ (bdryPairs T L).filter (IsEPair T), ‖bdryTerm T L p‖
        ≤ ∑ p ∈ (bdryPairs T L).filter (IsEPair T),
            ∑ γ : FreshTrail T L p.1 p.2, xc ^ (γ.walk.length + 1) :=
          Finset.sum_le_sum h3
      _ = ∑ p : {p : HexVertex × HexVertex // p ∈ (bdryPairs T L).filter (IsEPair T)},
            ∑ γ : FreshTrail T L p.1.1 p.1.2, xc ^ (γ.walk.length + 1) :=
          (Finset.sum_coe_sort _ _).symm
      _ = ∑ c : EscConfig T L, xc ^ (c.len + 1) :=
          (Fintype.sum_sigma (α := fun p : {p : HexVertex × HexVertex //
            p ∈ (bdryPairs T L).filter (IsEPair T)} => FreshTrail T L p.1.1 p.1.2)
            (fun c => xc ^ (EscConfig.len c + 1))).symm
  linarith

/-! ## Each configuration escapes at exactly one width -/

/-- At an escape mid-edge the outer endpoint is determined by the inner one
together with the side (`same y-coordinate` or not). -/
lemma epair_snd_determined (T L₁ L₂ : ℕ) {p q : HexVertex × HexVertex}
    (hp : p ∈ bdryPairs T L₁) (hep : IsEPair T p)
    (hq : q ∈ bdryPairs T L₂) (heq : IsEPair T q)
    (h1 : p.1 = q.1)
    (hs : (decide (p.2.2.1 = p.1.2.1) : Bool) = decide (q.2.2.1 = q.1.2.1)) :
    p.2 = q.2 := by
  simp only [decide_eq_decide] at hs
  rcases epair_shape T L₁ hp hep with ⟨hx1, hb1, hw1 | hw1⟩ | ⟨hx1, hb1, hw1 | hw1⟩ <;>
  rcases epair_shape T L₂ hq heq with ⟨hx2, hb2, hw2 | hw2⟩ | ⟨hx2, hb2, hw2 | hw2⟩ <;>
    rw [hw1, hw2] <;> rw [hw1, hw2] at hs <;> simp_all

/-- **The width and the configuration are recovered from the walk and the
side.**  Consequently a configuration escapes from `S_{T,L}` for at most one
width `L` and one side. -/
lemma escConfig_eq_of_saw_eq {T L₁ L₂ : ℕ}
    (c₁ : EscConfig T L₁) (c₂ : EscConfig T L₂)
    (hsaw : (⟨c₁.len, c₁.saw⟩ : Σ n, SAW paperStart n) = ⟨c₂.len, c₂.saw⟩)
    (hside : c₁.side = c₂.side) :
    L₁ = L₂ ∧ c₁ ≍ c₂ := by
  have hv : c₁.pair.1 = c₂.pair.1 :=
    congrArg (fun x : Σ n, SAW paperStart n => x.2.w) hsaw
  have hL : L₁ = L₂ := by
    have e1 := epair_width_eq T L₁ c₁.mem_bdry c₁.isE
    have e2 := epair_width_eq T L₂ c₂.mem_bdry c₂.isE
    rw [hv] at e1
    omega
  subst hL
  refine ⟨rfl, heq_of_eq ?_⟩
  have hw : c₁.pair.2 = c₂.pair.2 :=
    epair_snd_determined T L₁ L₁ c₁.mem_bdry c₁.isE c₂.mem_bdry c₂.isE hv hside
  have hpair : c₁.pair = c₂.pair := Prod.ext hv hw
  obtain ⟨⟨p₁, m₁⟩, t₁⟩ := c₁
  obtain ⟨⟨p₂, m₂⟩, t₂⟩ := c₂
  simp only [EscConfig.pair] at hpair
  subst hpair
  obtain ⟨walk₁, tr₁, adj₁, fr₁, is₁⟩ := t₁
  obtain ⟨walk₂, tr₂, adj₂, fr₂, is₂⟩ := t₂
  have hg : (⟨_, walk₁⟩ : Σ v : HexVertex, hexGraph.Walk paperStart v) = ⟨_, walk₂⟩ :=
    congrArg (fun x : Σ n, SAW paperStart n =>
      (⟨x.2.w, x.2.p.1⟩ : Σ v : HexVertex, hexGraph.Walk paperStart v)) hsaw
  have hwalk : walk₁ = walk₂ := by simpa using hg
  subst hwalk
  rfl

/-! ## The partial sums of the escape terms are bounded by `2 x_c Z(x_c)` -/

/-- **The escape defects of the finite strips have bounded partial sums.**
Each escape configuration determines its width, so the widths contribute
disjoint families of self-avoiding walks; the factor `2` accounts for the two
possible escape mid-edges at the endpoint. -/
theorem escape_partial_sum_le (T N : ℕ)
    (hZ : Summable (fun n => (saw_count n : ℝ) * xc ^ n)) :
    ∑ L ∈ Finset.range N,
        (∑ p ∈ (bdryPairs T (L + 1)).filter (IsEPair T), bdryTerm T (L + 1) p).re
      ≤ 2 * xc * ∑' n, (saw_count n : ℝ) * xc ^ n := by
  classical
  have hxc : (0:ℝ) ≤ xc := xc_pos.le
  have step1 : ∑ L ∈ Finset.range N,
      (∑ p ∈ (bdryPairs T (L + 1)).filter (IsEPair T), bdryTerm T (L + 1) p).re
      ≤ ∑ L ∈ Finset.range N, ∑ c : EscConfig T (L + 1), xc ^ (c.len + 1) :=
    Finset.sum_le_sum fun L _ => escape_term_re_le T (L + 1)
  have step2 : ∑ L ∈ Finset.range N, ∑ c : EscConfig T (L + 1), xc ^ (c.len + 1)
      = ∑ x : Σ L : Fin N, EscConfig T ((L : ℕ) + 1), xc ^ (x.2.len + 1) := by
    rw [Fintype.sum_sigma]
    exact (Fin.sum_univ_eq_sum_range
      (fun L => ∑ c : EscConfig T (L + 1), xc ^ (c.len + 1)) N).symm
  have key : ∀ b : Bool,
      ∑ x ∈ (Finset.univ : Finset (Σ L : Fin N, EscConfig T ((L : ℕ) + 1))).filter
        (fun x => x.2.side = b), xc ^ x.2.len ≤ ∑' n, (saw_count n : ℝ) * xc ^ n := by
    intro b
    refine saw_family_sum_le_Z (ι := Σ L : Fin N, EscConfig T ((L : ℕ) + 1)) _
      (fun x => x.2.len) (fun x => ⟨x.2.len, x.2.saw⟩) ?_ (fun _ _ => rfl) hZ
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx hy
    have hside : x.2.side = y.2.side := by rw [hx, hy]
    obtain ⟨hL, hc⟩ := escConfig_eq_of_saw_eq x.2 y.2 hxy hside
    exact Sigma.ext (Fin.ext (by omega)) hc
  have hsplit : ∑ x : Σ L : Fin N, EscConfig T ((L : ℕ) + 1), xc ^ x.2.len
      ≤ 2 * ∑' n, (saw_count n : ℝ) * xc ^ n := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Σ L : Fin N, EscConfig T ((L : ℕ) + 1)))
      (fun x => x.2.side = true) (fun x => xc ^ x.2.len)
    have hneg : (Finset.univ : Finset (Σ L : Fin N, EscConfig T ((L : ℕ) + 1))).filter
        (fun x => ¬ x.2.side = true)
        = (Finset.univ : Finset (Σ L : Fin N, EscConfig T ((L : ℕ) + 1))).filter
          (fun x => x.2.side = false) := by
      apply Finset.filter_congr
      intro x _
      simp
    rw [hneg] at hpart
    have h1 := key true
    have h2 := key false
    linarith [hpart]
  have hmul : ∑ x : Σ L : Fin N, EscConfig T ((L : ℕ) + 1), xc ^ (x.2.len + 1)
      = xc * ∑ x : Σ L : Fin N, EscConfig T ((L : ℕ) + 1), xc ^ x.2.len := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
  have hfinal : xc * ∑ x : Σ L : Fin N, EscConfig T ((L : ℕ) + 1), xc ^ x.2.len
      ≤ xc * (2 * ∑' n, (saw_count n : ℝ) * xc ^ n) :=
    mul_le_mul_of_nonneg_left hsplit hxc
  rw [step2, hmul] at step1
  linarith

end
