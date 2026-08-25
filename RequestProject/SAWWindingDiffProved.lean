/-
# The discrete turning-number theorem for closed hex trails, proved

`SAWWindingDiff.lean` sits upstream of the Umlaufsatz development, so the
turning-number theorem for simple closed hex trails could only be *stated*
there.  It is proved here, from `hex_closed_trail_turning_number`
(`SAWUmlaufGaussBonnet.lean`), which says that for a simple closed hex trail

  `hexWalkWinding L + arg (d_first / d_last) = ± 2π`.

Two small mismatches are dealt with below:

* the hypothesis here is `L.tail.Nodup`, which is stronger than the
  `L.tail.dropLast.Nodup` required there (a `dropLast` is a sublist);
* the length hypothesis here is `3 ≤ L.length`; the length-3 case is vacuous,
  since a closed list `[a, b, a]` repeats the edge `s(a,b)` and so is not a
  trail.
-/

import RequestProject.Imports
import RequestProject.SAWUmlaufGaussBonnet

open Real Complex ComplexConjugate Filter Topology

noncomputable section

/-- **The discrete turning-number theorem for hex lattice trails.**
    For a simple closed trail `[v₀, v₁, …, v₀]` on the honeycomb lattice, the
    total turning at the interior vertices equals `±2π` minus the closing turn.
    This is the statement left open as `hex_simple_closed_trail_winding` in
    `SAWWindingDiff.lean`. -/
lemma hex_simple_closed_trail_winding (L : List HexVertex)
    (hL : 3 ≤ L.length)
    (h_trail : HexTrailList L)
    (h_closed : L.head? = L.getLast?)
    (h_simple : L.tail.Nodup) :
    hexWalkWinding L = 2 * Real.pi - Complex.arg
      ((correctHexEmbed (L.get ⟨1, by omega⟩) - correctHexEmbed (L.get ⟨0, by omega⟩)) /
       (correctHexEmbed (L.get ⟨0, by omega⟩) - correctHexEmbed (L.get ⟨L.length - 2, by omega⟩)))
    ∨
    hexWalkWinding L = -(2 * Real.pi) - Complex.arg
      ((correctHexEmbed (L.get ⟨1, by omega⟩) - correctHexEmbed (L.get ⟨0, by omega⟩)) /
       (correctHexEmbed (L.get ⟨0, by omega⟩) -
         correctHexEmbed (L.get ⟨L.length - 2, by omega⟩))) := by
  rcases eq_or_lt_of_le hL with h3 | h4
  · -- `L.length = 3`: a closed list `[a, b, a]` is not a trail.
    exfalso
    match L, h3.symm with
    | [a, b, c], _ =>
      have hac : a = c := by
        simpa using h_closed
      subst hac
      exact h_trail.2.2.1 (Sym2.eq_swap)
  · have hL4 : 4 ≤ L.length := h4
    have hs : L.tail.dropLast.Nodup :=
      h_simple.sublist (List.dropLast_sublist _)
    rcases hex_closed_trail_turning_number L hL4 h_trail h_closed hs with h | h
    · left; linarith
    · right; linarith

end
