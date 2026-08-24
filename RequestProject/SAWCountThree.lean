import RequestProject.SAWCountSmall

/-!
# `c_3 = 12`

A further sanity check on the counting sequence `saw_count` of the main
theorem: there are exactly twelve three-step self-avoiding walks from the
origin of the honeycomb lattice.  This matches `c_n = 3 · 2^{n-1}`, which holds
for `1 ≤ n ≤ 5` because the honeycomb lattice has girth 6.
-/

open SimpleGraph

namespace SAWCountSmall

/-- The three-step self-avoiding walk `v → u₁ → u₂ → u₃`.  Since the lattice is
    bipartite, the only coincidences to exclude are `u₂ = v` and `u₃ = u₁`. -/
def sawOfAdj3 {v u₁ u₂ u₃ : HexVertex} (h₁ : hexGraph.Adj v u₁)
    (h₂ : hexGraph.Adj u₁ u₂) (h₃ : hexGraph.Adj u₂ u₃)
    (hne₂ : u₂ ≠ v) (hne₃ : u₃ ≠ u₁) : SAW v 3 :=
  ⟨u₃, ⟨Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil)), by
      have b₁ := hexGraph_bip h₁
      have b₂ := hexGraph_bip h₂
      have b₃ := hexGraph_bip h₃
      have hvu₃ : v ≠ u₃ := by
        intro h
        rw [h] at b₁
        revert b₁ b₂ b₃
        generalize u₁.2.2 = a
        generalize u₂.2.2 = b
        generalize u₃.2.2 = c
        decide +revert
      simp [SimpleGraph.Walk.isPath_def, h₁.ne, h₂.ne, h₃.ne, Ne.symm hne₂,
        hvu₃, Ne.symm hne₃]⟩, by simp⟩

/-- Every three-step self-avoiding walk is of the form `sawOfAdj3`. -/
lemma saw_three_eq {v : HexVertex} (s : SAW v 3) :
    ∃ (u₁ u₂ u₃ : HexVertex) (h₁ : hexGraph.Adj v u₁) (h₂ : hexGraph.Adj u₁ u₂)
      (h₃ : hexGraph.Adj u₂ u₃) (hne₂ : u₂ ≠ v) (hne₃ : u₃ ≠ u₁),
      s = sawOfAdj3 h₁ h₂ h₃ hne₂ hne₃ := by
  obtain ⟨w, ⟨p, hp⟩, hl⟩ := s
  cases p with
  | nil => simp at hl
  | cons h₁ q =>
    cases q with
    | nil => simp [SimpleGraph.Walk.length_cons] at hl
    | cons h₂ q' =>
      cases q' with
      | nil => simp [SimpleGraph.Walk.length_cons] at hl
      | cons h₃ q'' =>
        cases q'' with
        | nil =>
          have hnd := hp.support_nodup
          simp [SimpleGraph.Walk.support_cons] at hnd
          exact ⟨_, _, _, h₁, h₂, h₃, by tauto, by tauto, rfl⟩
        | cons h₄ q''' => simp [SimpleGraph.Walk.length_cons] at hl

/-! ### The twelve three-step walks out of the origin -/

lemma adj_a1 : hexGraph.Adj ((-1 : ℤ), (0 : ℤ), false) (-1, 0, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_a2 : hexGraph.Adj ((-1 : ℤ), (0 : ℤ), false) (-1, 1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_b1 : hexGraph.Adj ((0 : ℤ), (-1 : ℤ), false) (0, -1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_b2 : hexGraph.Adj ((0 : ℤ), (-1 : ℤ), false) (1, -1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_c1 : hexGraph.Adj ((1 : ℤ), (0 : ℤ), false) (2, 0, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_c2 : hexGraph.Adj ((1 : ℤ), (0 : ℤ), false) (1, 1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_d1 : hexGraph.Adj ((1 : ℤ), (-1 : ℤ), false) (1, -1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_d2 : hexGraph.Adj ((1 : ℤ), (-1 : ℤ), false) (2, -1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_e1 : hexGraph.Adj ((0 : ℤ), (1 : ℤ), false) (1, 1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_e2 : hexGraph.Adj ((0 : ℤ), (1 : ℤ), false) (0, 2, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_f1 : hexGraph.Adj ((-1 : ℤ), (1 : ℤ), false) (-1, 1, true) := by
  rw [hex_adj_false_iff]; norm_num
lemma adj_f2 : hexGraph.Adj ((-1 : ℤ), (1 : ℤ), false) (-1, 2, true) := by
  rw [hex_adj_false_iff]; norm_num

lemma ne_a1 : ((-1 : ℤ), (0 : ℤ), true) ≠ ((0 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_a2 : ((-1 : ℤ), (1 : ℤ), true) ≠ ((0 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_b1 : ((0 : ℤ), (-1 : ℤ), true) ≠ ((0 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_b2 : ((1 : ℤ), (-1 : ℤ), true) ≠ ((0 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_c1 : ((2 : ℤ), (0 : ℤ), true) ≠ ((1 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_c2 : ((1 : ℤ), (1 : ℤ), true) ≠ ((1 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_d1 : ((1 : ℤ), (-1 : ℤ), true) ≠ ((1 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_d2 : ((2 : ℤ), (-1 : ℤ), true) ≠ ((1 : ℤ), (0 : ℤ), true) := by norm_num
lemma ne_e1 : ((1 : ℤ), (1 : ℤ), true) ≠ ((0 : ℤ), (1 : ℤ), true) := by norm_num
lemma ne_e2 : ((0 : ℤ), (2 : ℤ), true) ≠ ((0 : ℤ), (1 : ℤ), true) := by norm_num
lemma ne_f1 : ((-1 : ℤ), (1 : ℤ), true) ≠ ((0 : ℤ), (1 : ℤ), true) := by norm_num
lemma ne_f2 : ((-1 : ℤ), (2 : ℤ), true) ≠ ((0 : ℤ), (1 : ℤ), true) := by norm_num

/-- The twelve three-step self-avoiding walks from the origin. -/
def saw3List : Fin 12 → SAW hexOrigin 3 :=
  ![sawOfAdj3 adjO_0 adjA adj_a1 neA ne_a1, sawOfAdj3 adjO_0 adjA adj_a2 neA ne_a2,
    sawOfAdj3 adjO_0 adjB adj_b1 neB ne_b1, sawOfAdj3 adjO_0 adjB adj_b2 neB ne_b2,
    sawOfAdj3 adjO_1 adjC adj_c1 neC ne_c1, sawOfAdj3 adjO_1 adjC adj_c2 neC ne_c2,
    sawOfAdj3 adjO_1 adjD adj_d1 neD ne_d1, sawOfAdj3 adjO_1 adjD adj_d2 neD ne_d2,
    sawOfAdj3 adjO_2 adjE adj_e1 neE ne_e1, sawOfAdj3 adjO_2 adjE adj_e2 neE ne_e2,
    sawOfAdj3 adjO_2 adjF adj_f1 neF ne_f1, sawOfAdj3 adjO_2 adjF adj_f2 neF ne_f2]

end SAWCountSmall

open SAWCountSmall in
/-- `c_3 = 12`. -/
lemma saw_count_three : saw_count 3 = 12 := by
  have hb : Function.Bijective saw3List := by
    constructor
    · intro a b hab
      have hs := congrArg (fun s : SAW hexOrigin 3 => s.p.1.support) hab
      fin_cases a <;> fin_cases b <;>
        simp_all [saw3List, sawOfAdj3, hexOrigin, SimpleGraph.Walk.support_cons]
    · intro s
      obtain ⟨u₁, u₂, u₃, h₁, h₂, h₃, hne₂, hne₃, rfl⟩ := saw_three_eq s
      have hu : u₁ = (0, 0, true) ∨ u₁ = (1, 0, true) ∨ u₁ = (0, 1, true) :=
        hex_adj_false_iff.mp h₁
      rcases hu with rfl | rfl | rfl
      · rcases adj_true_iff.mp h₂ with rfl | rfl | rfl
        · exact absurd rfl hne₂
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact absurd rfl hne₃
          · exact ⟨1, rfl⟩
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact absurd rfl hne₃
      · rcases adj_true_iff.mp h₂ with rfl | rfl | rfl
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact absurd rfl hne₃
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
        · exact absurd rfl hne₂
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact ⟨6, rfl⟩
          · exact ⟨7, rfl⟩
          · exact absurd rfl hne₃
      · rcases adj_true_iff.mp h₂ with rfl | rfl | rfl
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact absurd rfl hne₃
          · exact ⟨8, rfl⟩
          · exact ⟨9, rfl⟩
        · rcases hex_adj_false_iff.mp h₃ with rfl | rfl | rfl
          · exact ⟨10, rfl⟩
          · exact absurd rfl hne₃
          · exact ⟨11, rfl⟩
        · exact absurd rfl hne₂
  simpa [saw_count] using (Fintype.card_of_bijective hb).symm
