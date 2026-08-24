import RequestProject.SAWWalkHelpers

/-!
# Small values of the self-avoiding walk counting sequence

Sanity / non-vacuity checks for the objects the main theorem speaks about:
`saw_count n = Fintype.card (SAW hexOrigin n)` really counts the self-avoiding
walks of length `n` on `hexGraph` starting at the origin.  We compute

* `saw_count 0 = 1`  (only the empty walk),
* `saw_count 2 = 6`  (three first steps, two continuations each — the third
  continuation would backtrack onto the origin, so self-avoidance is genuinely
  being enforced).

`saw_count 1 = 3` is already proved in `SAWBridge.lean` (three neighbours of a
vertex of the honeycomb lattice), and is not repeated here.

These agree with `c_n = 3 · 2^{n-1}` for `1 ≤ n ≤ 5`, the values forced by the
girth 6 of the honeycomb lattice.
-/

open SimpleGraph

namespace SAWCountSmall

/-- Neighbours of `FALSE(x,y)`: `TRUE(x,y)`, `TRUE(x+1,y)`, `TRUE(x,y+1)`.
    (The `TRUE`-side counterpart is `adj_true_iff` in `SAWWalkHelpers`.) -/
lemma hex_adj_false_iff {x y : ℤ} {w : HexVertex} :
    hexGraph.Adj (x, y, false) w ↔
      w = (x, y, true) ∨ w = (x + 1, y, true) ∨ w = (x, y + 1, true) := by
  rcases w with ⟨a, b, c⟩
  cases c
  · simp [hexGraph, Prod.ext_iff]
  · simp [hexGraph, Prod.ext_iff]
    omega

/-- The two-step self-avoiding walk `v → u → w` attached to a pair of edges
    with `w ≠ v`. -/
def sawOfAdj2 {v u w : HexVertex} (h : hexGraph.Adj v u) (h' : hexGraph.Adj u w)
    (hne : w ≠ v) : SAW v 2 :=
  ⟨w, ⟨Walk.cons h (Walk.cons h' Walk.nil), by
      simp [SimpleGraph.Walk.isPath_def, h.ne, h'.ne, Ne.symm hne]⟩, by simp⟩

/-- Every two-step self-avoiding walk is of the form `sawOfAdj2`. -/
lemma saw_two_eq {v : HexVertex} (s : SAW v 2) :
    ∃ (u w : HexVertex) (h : hexGraph.Adj v u) (h' : hexGraph.Adj u w) (hne : w ≠ v),
      s = sawOfAdj2 h h' hne := by
  obtain ⟨w, ⟨p, hp⟩, hl⟩ := s
  cases p with
  | nil => simp at hl
  | cons h q =>
    cases q with
    | nil => simp [SimpleGraph.Walk.length_cons] at hl
    | cons h' q' =>
      cases q' with
      | nil =>
        have hne : w ≠ v := by
          have := hp.support_nodup
          simp [SimpleGraph.Walk.support_cons] at this
          tauto
        exact ⟨_, _, h, h', hne, rfl⟩
      | cons h'' q'' => simp [SimpleGraph.Walk.length_cons] at hl

/-! ### The three edges out of the origin and their continuations -/

lemma adjO_0 : hexGraph.Adj hexOrigin (0, 0, true) := by
  show hexGraph.Adj ((0 : ℤ), (0 : ℤ), false) _
  rw [hex_adj_false_iff]; simp

lemma adjO_1 : hexGraph.Adj hexOrigin (1, 0, true) := by
  show hexGraph.Adj ((0 : ℤ), (0 : ℤ), false) _
  rw [hex_adj_false_iff]; norm_num

lemma adjO_2 : hexGraph.Adj hexOrigin (0, 1, true) := by
  show hexGraph.Adj ((0 : ℤ), (0 : ℤ), false) _
  rw [hex_adj_false_iff]; norm_num

lemma adjA : hexGraph.Adj ((0 : ℤ), (0 : ℤ), true) (-1, 0, false) := by
  rw [adj_true_iff]; norm_num

lemma adjB : hexGraph.Adj ((0 : ℤ), (0 : ℤ), true) (0, -1, false) := by
  rw [adj_true_iff]; norm_num

lemma adjC : hexGraph.Adj ((1 : ℤ), (0 : ℤ), true) (1, 0, false) := by
  rw [adj_true_iff]; norm_num

lemma adjD : hexGraph.Adj ((1 : ℤ), (0 : ℤ), true) (1, -1, false) := by
  rw [adj_true_iff]; norm_num

lemma adjE : hexGraph.Adj ((0 : ℤ), (1 : ℤ), true) (0, 1, false) := by
  rw [adj_true_iff]; norm_num

lemma adjF : hexGraph.Adj ((0 : ℤ), (1 : ℤ), true) (-1, 1, false) := by
  rw [adj_true_iff]; norm_num

lemma neA : ((-1 : ℤ), (0 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]
lemma neB : ((0 : ℤ), (-1 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]
lemma neC : ((1 : ℤ), (0 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]
lemma neD : ((1 : ℤ), (-1 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]
lemma neE : ((0 : ℤ), (1 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]
lemma neF : ((-1 : ℤ), (1 : ℤ), false) ≠ hexOrigin := by simp [hexOrigin]

end SAWCountSmall

open SAWCountSmall in
/-- `c_0 = 1`: the only zero-step self-avoiding walk is the empty one. -/
lemma saw_count_zero : saw_count 0 = 1 := by
  rw [saw_count, Fintype.card_eq_one_iff]
  refine ⟨⟨hexOrigin, ⟨Walk.nil, Walk.IsPath.nil⟩, rfl⟩, ?_⟩
  rintro ⟨w, ⟨p, hp⟩, hl⟩
  cases p with
  | nil => rfl
  | cons h q => simp [SimpleGraph.Walk.length_cons] at hl

open SAWCountSmall in
/-- `c_2 = 6`: three first steps, each with two non-backtracking continuations. -/
lemma saw_count_two : saw_count 2 = 6 := by
  have hb : Function.Bijective
      (![sawOfAdj2 adjO_0 adjA neA, sawOfAdj2 adjO_0 adjB neB,
         sawOfAdj2 adjO_1 adjC neC, sawOfAdj2 adjO_1 adjD neD,
         sawOfAdj2 adjO_2 adjE neE, sawOfAdj2 adjO_2 adjF neF] :
        Fin 6 → SAW hexOrigin 2) := by
    constructor
    · intro a b hab
      have := congrArg SAW.w hab
      fin_cases a <;> fin_cases b <;> simp_all [sawOfAdj2]
    · intro s
      obtain ⟨u, w, h, h', hne, rfl⟩ := saw_two_eq s
      have hu : u = (0, 0, true) ∨ u = (1, 0, true) ∨ u = (0, 1, true) :=
        hex_adj_false_iff.mp h
      rcases hu with rfl | rfl | rfl
      · rcases adj_true_iff.mp h' with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rcases adj_true_iff.mp h' with rfl | rfl | rfl
        · exact ⟨2, rfl⟩
        · exact absurd rfl hne
        · exact ⟨3, rfl⟩
      · rcases adj_true_iff.mp h' with rfl | rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact absurd rfl hne
  simpa [saw_count] using (Fintype.card_of_bijective hb).symm
