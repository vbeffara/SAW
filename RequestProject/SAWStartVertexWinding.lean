/-
# The pinned windings at `paperStart`

This file proves the two geometric inputs of `RequestProject.SAWStartVertex`:

* `paperStart_inner_winding_one_aux`  (`γ.winding = -4π/3`), and
* `paperStart_inner_winding_two_aux`  (`γ.winding =  4π/3`),

for a configuration `γ : FreshTrail T L (hexNeighbors3 paperStart i) paperStart`
with `i = 1, 2`.

The ingredients are

* `paperStart_loop_decomp` (`RequestProject.SAWStartVertexLoop`): the closed hex
  trail `paperStart :: nex :: Mt ++ [paperStart]` underlying `γ`;
* `hex_loop_turning_at_paperStart`
  (`RequestProject.SAWStartVertexOrientation`): its signed total turning, the
  sign being that of the corner turn at `paperStart`;
* the identification of the first step `nex` with the *other* inner neighbour
  of `paperStart` (`hexOrigin` is outside the strip and the edge to `nᵢ` is the
  fresh one).
-/

import RequestProject.Imports
import RequestProject.SAWStartVertexLoop

open Real Complex

noncomputable section

set_option maxHeartbeats 1600000

/-! ## The embeddings of the three neighbours of `paperStart` -/

lemma correctHexEmbed_hexOrigin : correctHexEmbed hexOrigin = 0 := by
  simp [correctHexEmbed, hexOrigin, Complex.ext_iff]

lemma embed_paperStart_nbr_one :
    correctHexEmbed (hexNeighbors3 paperStart 1)
      = ⟨3 / 2, -(Real.sqrt 3 / 2)⟩ := by
  show correctHexEmbed ((-1, 0, false) : HexVertex) = _
  simp [correctHexEmbed, Complex.ext_iff]
  ring

lemma embed_paperStart_nbr_two :
    correctHexEmbed (hexNeighbors3 paperStart 2)
      = ⟨3 / 2, Real.sqrt 3 / 2⟩ := by
  show correctHexEmbed ((0, -1, false) : HexVertex) = _
  simp [correctHexEmbed]

/-- The two inner directions at `paperStart` sum to `1`. -/
lemma paperStart_dir_sum :
    (correctHexEmbed (hexNeighbors3 paperStart 1) - 1)
      + (correctHexEmbed (hexNeighbors3 paperStart 2) - 1) = 1 := by
  rw [embed_paperStart_nbr_one, embed_paperStart_nbr_two]
  simp [Complex.ext_iff]
  norm_num

/-! ## Identifying the first step of the loop -/

/-- A vertex of the strip adjacent to `paperStart` and different from
`hexNeighbors3 paperStart i` (`i ≠ 0`) is the remaining inner neighbour. -/
lemma paperStart_first_step (T L : ℕ) (i : Fin 3) (nex : HexVertex)
    (hadj : hexGraph.Adj paperStart nex) (hstrip : PaperFinStrip T L nex)
    (hne : nex ≠ hexNeighbors3 paperStart i) :
    ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i ∧ nex = hexNeighbors3 paperStart j := by
  rcases hexNeighbors3_complete paperStart nex hadj with h | h | h
  · subst h; exact absurd hstrip.1 (hexOrigin_not_in_strip T)
  · exact ⟨1, by decide, fun hcon => hne (by rw [h, hcon]), h⟩
  · exact ⟨2, by decide, fun hcon => hne (by rw [h, hcon]), h⟩

/-! ## The winding of a configuration returning to `paperStart` -/

/-- **The winding of a configuration returning to `paperStart`.**  The
configuration arrives along the mid-edge `(nᵢ, paperStart)`; its loop leaves
`paperStart` along the other inner neighbour `nⱼ`, and its total turning is
`±2π` with the sign of the corner turn at `paperStart`. -/
lemma paperStart_inner_winding_core (T L : ℕ) (i : Fin 3) (hi : i ≠ 0)
    (γ : FreshTrail T L (hexNeighbors3 paperStart i) paperStart) :
    ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i ∧
      γ.winding = Complex.arg (correctHexEmbed (hexNeighbors3 paperStart j) - 1)
        + (2 * Real.pi *
            (if 0 < HexArea.cross (1 - correctHexEmbed (hexNeighbors3 paperStart i))
                     (correctHexEmbed (hexNeighbors3 paperStart j) - 1) then 1 else -1)
          - Complex.arg ((correctHexEmbed (hexNeighbors3 paperStart j) - 1) /
              (1 - correctHexEmbed (hexNeighbors3 paperStart i)))) := by
  have hne : hexNeighbors3 paperStart i ≠ paperStart := (hexNeighbors3_adj paperStart i).ne'
  obtain ⟨nex, Mt, hsupp, hM1, hlast, htrail, hnodup, hadj1, hnexne⟩ :=
    paperStart_loop_decomp γ hne
  have hstripAll : ∀ w ∈ paperStart :: nex :: Mt, PaperFinStrip T L w := by
    intro w hw
    exact γ.in_strip w (by rw [hsupp]; exact hw)
  obtain ⟨j, hj0, hji, hnexj⟩ := paperStart_first_step T L i nex hadj1
    (hstripAll nex (by simp)) hnexne
  subst hnexj
  refine ⟨j, hj0, hji, ?_⟩
  have hu : correctHexEmbed paperStart = 1 := correctHexEmbed_paperStart
  have hsum : (correctHexEmbed (hexNeighbors3 paperStart i) - 1)
      + (correctHexEmbed (hexNeighbors3 paperStart j) - 1) = 1 := by
    have h12 := paperStart_dir_sum
    fin_cases i <;> fin_cases j <;> simp_all; linear_combination h12
  have hadjk : hexGraph.Adj (hexNeighbors3 paperStart i) paperStart :=
    (hexNeighbors3_adj paperStart i).symm
  have hturn := hex_loop_turning_at_paperStart T L (hexNeighbors3 paperStart j)
    (hexNeighbors3 paperStart i) Mt hM1 hlast htrail hnodup hstripAll hadj1 hadjk hsum
  rw [hu] at hturn
  have hfull : γ.fullSupport
      = paperStart :: ((hexNeighbors3 paperStart j :: Mt) ++ [paperStart]) := by
    rw [FreshTrail.fullSupport, hsupp]
    rfl
  have hhead : hexHeadTurn hexOrigin γ.fullSupport
      = Complex.arg (correctHexEmbed (hexNeighbors3 paperStart j) - 1) := by
    rw [hfull]
    show Complex.arg ((correctHexEmbed (hexNeighbors3 paperStart j)
        - correctHexEmbed paperStart) / (correctHexEmbed paperStart
        - correctHexEmbed hexOrigin)) = _
    rw [hu, correctHexEmbed_hexOrigin]
    norm_num
  rw [γ.winding_eq, hhead, FreshTrail.rawWinding, hfull]
  have hw2 : hexWalkWinding (paperStart :: ((hexNeighbors3 paperStart j :: Mt)
      ++ [paperStart]))
      = 2 * Real.pi *
          (if 0 < HexArea.cross (1 - correctHexEmbed (hexNeighbors3 paperStart i))
                   (correctHexEmbed (hexNeighbors3 paperStart j) - 1) then 1 else -1)
        - Complex.arg ((correctHexEmbed (hexNeighbors3 paperStart j) - 1) /
            (1 - correctHexEmbed (hexNeighbors3 paperStart i))) := by
    linarith [hturn]
  rw [hw2]

/-! ## The explicit angles at `paperStart` -/

lemma arg_half_sqrt3 : Complex.arg (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) = Real.pi / 3 := by
  have h : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ)
      = Complex.cos ((Real.pi / 3 : ℝ)) + Complex.sin ((Real.pi / 3 : ℝ)) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    simp [Complex.ext_iff]
  rw [h]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma arg_half_neg_sqrt3 :
    Complex.arg (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) = -(Real.pi / 3) := by
  have h : (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)
      = Complex.cos ((-(Real.pi / 3) : ℝ)) + Complex.sin ((-(Real.pi / 3) : ℝ)) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    simp [Complex.ext_iff]
  rw [h]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma sq_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

lemma dir_one_eq : correctHexEmbed (hexNeighbors3 paperStart 1) - 1
    = (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) := by
  rw [embed_paperStart_nbr_one]
  simp [Complex.ext_iff]
  norm_num

lemma dir_two_eq : correctHexEmbed (hexNeighbors3 paperStart 2) - 1
    = (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) := by
  rw [embed_paperStart_nbr_two]
  simp [Complex.ext_iff]
  norm_num

lemma codir_one_eq : 1 - correctHexEmbed (hexNeighbors3 paperStart 1)
    = (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : ℂ) := by
  rw [embed_paperStart_nbr_one]
  simp [Complex.ext_iff]
  norm_num

lemma codir_two_eq : 1 - correctHexEmbed (hexNeighbors3 paperStart 2)
    = (⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ : ℂ) := by
  rw [embed_paperStart_nbr_two]
  simp [Complex.ext_iff]
  norm_num

/-- The corner turn at `paperStart` is negative when the loop leaves along `n₂`
and returns along `n₁`. -/
lemma cross_corner_one : HexArea.cross (1 - correctHexEmbed (hexNeighbors3 paperStart 1))
    (correctHexEmbed (hexNeighbors3 paperStart 2) - 1) = -(Real.sqrt 3 / 2) := by
  rw [codir_one_eq, dir_two_eq]
  simp [HexArea.cross]
  nlinarith [sq_sqrt_three]

/-- The corner turn at `paperStart` is positive when the loop leaves along `n₁`
and returns along `n₂`. -/
lemma cross_corner_two : HexArea.cross (1 - correctHexEmbed (hexNeighbors3 paperStart 2))
    (correctHexEmbed (hexNeighbors3 paperStart 1) - 1) = Real.sqrt 3 / 2 := by
  rw [codir_two_eq, dir_one_eq]
  simp [HexArea.cross]
  nlinarith [sq_sqrt_three]

lemma quot_corner_one :
    (correctHexEmbed (hexNeighbors3 paperStart 2) - 1) /
      (1 - correctHexEmbed (hexNeighbors3 paperStart 1))
    = (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) := by
  rw [codir_one_eq, dir_two_eq]
  have hden : (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : ℂ) ≠ 0 := by
    intro h
    have : (-(1 / 2) : ℝ) = 0 := congrArg Complex.re h
    norm_num at this
  rw [div_eq_iff hden]
  simp [Complex.ext_iff]
  constructor <;> nlinarith [sq_sqrt_three]

lemma quot_corner_two :
    (correctHexEmbed (hexNeighbors3 paperStart 1) - 1) /
      (1 - correctHexEmbed (hexNeighbors3 paperStart 2))
    = (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) := by
  rw [codir_two_eq, dir_one_eq]
  have hden : (⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ : ℂ) ≠ 0 := by
    intro h
    have : (-(1 / 2) : ℝ) = 0 := congrArg Complex.re h
    norm_num at this
  rw [div_eq_iff hden]
  simp [Complex.ext_iff]
  constructor <;> nlinarith [sq_sqrt_three]

/-- **Geometric input.**  A configuration at the mid-edge `(n₁, paperStart)`
turns by `-4π/3`. -/
lemma paperStart_inner_winding_one_aux (T L : ℕ)
    (γ : FreshTrail T L (hexNeighbors3 paperStart 1) paperStart) :
    γ.winding = -(4 * Real.pi / 3) := by
  obtain ⟨j, hj0, hji, hw⟩ := paperStart_inner_winding_core T L 1 (by decide) γ
  have hj : j = 2 := by fin_cases j <;> simp_all
  subst hj
  rw [hw, cross_corner_one, quot_corner_one, dir_two_eq, arg_half_sqrt3,
    arg_half_neg_sqrt3]
  have hneg : ¬ (0 : ℝ) < -(Real.sqrt 3 / 2) := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [if_neg hneg]
  ring

/-- **Geometric input.**  A configuration at the mid-edge `(n₂, paperStart)`
turns by `4π/3`. -/
lemma paperStart_inner_winding_two_aux (T L : ℕ)
    (γ : FreshTrail T L (hexNeighbors3 paperStart 2) paperStart) :
    γ.winding = 4 * Real.pi / 3 := by
  obtain ⟨j, hj0, hji, hw⟩ := paperStart_inner_winding_core T L 2 (by decide) γ
  have hj : j = 1 := by fin_cases j <;> simp_all
  subst hj
  rw [hw, cross_corner_two, quot_corner_two, dir_one_eq, arg_half_neg_sqrt3,
    arg_half_sqrt3]
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [if_pos hpos]
  ring

end
