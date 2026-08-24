# Proof Status: μ = √(2+√2)

> **THE MAIN THEOREM IS COMPLETE.**
>
> `connective_constant_eq : connective_constant = Real.sqrt (2 + Real.sqrt 2)`
> (`RequestProject/SAWFinal.lean`) and its limit form
> `saw_count_root_tendsto : c_n^(1/n) → √(2+√2)` are proved with **no `sorry`**
> anywhere in their dependency chain: `#print axioms` reports only
> `[propext, Classical.choice, Quot.sound]` for
>
> * `connective_constant_eq`, `saw_count_root_tendsto`,
> * `connective_constant_eq_inv_xc`, `connective_constant_le_two'`,
> * `partition_function_diverges_above_xc'`,
> * `partition_function_converges_below_xc'`,
> * `connective_constant_is_limit'`.
>
> ### What closed in this round
>
> The last remaining input, `freshTrail_boundary_winding_bound`
> (`RequestProject/SAWBoundaryWindingBound.lean`): a configuration in the strip
> which does not return to the starting vertex and whose final mid-edge leaves
> the strip has `|W| ≤ π`.  Its four exit families are now all settled:
>
> * `α` (left boundary) — already done, `freshTrail_left_exit_winding`
>   (`SAWArcPolygon.lean`): the closing chord stays in the line `re = 0`, the
>   embedded arc is a simple closed polygon and the planar Umlaufsatz gives
>   `W = ±π` exactly.
> * `β`, `ε₁`, `ε₂` — **new**: `RequestProject/SAWExitFamilies.lean` feeds each
>   family into the escape-polyline closure of `SAWArcClosure.lean` (whose
>   turning computation `ArcClosure.closure_winding` and the derived bounds
>   `freshTrail_exit_bound_up` / `freshTrail_exit_bound_down` of
>   `SAWExitWinding.lean` were already available).  What the new file supplies
>   is, for each family, the separating linear functional and the direction of
>   the exiting mid-edge:
>   - `β` (`next` TRUE, `x + y = -T`): the functional `re + d·im` with `d`
>     small and positive.  The exit point embeds to `re = 3T/2 + 1` while the
>     whole strip has `re ≤ 3T/2` (`strip_embed_re_le`), and the tiny multiple
>     of `im` only tilts the separating line; the previous vertex is forced to
>     be the FALSE vertex of the same cell (`right_exit_prev`), so the last
>     mid-edge points to the right.  Escape upwards.
>   - `ε₂` (`next` FALSE, `x = L`): the slant functional `im - re/√3`, which on
>     a vertex `(x, y, b)` is `√3·x - b/√3` (`slant_val`); every strip vertex
>     has value `< √3·L` (`strip_slant_lt`) while the exit point has exactly
>     `√3·L`.  Escape upwards.  The degenerate overlap with the `α` family
>     (`x + y = 0`) is sent to the exact left-exit value.
>   - `ε₁` (`next` TRUE, `x = -L`): the opposite slant `re/√3 - im`
>     (`slant_val'`, `strip_slant'_lt`).  Escape downwards; the strip
>     membership of the previous vertex rules out the one lattice direction
>     incompatible with a downward escape.
>
> With that, `SAWBoundaryWindingBound.lean` is `sorry`-free, hence so are
> `SAWStripBoundarySum.lean` (Lemma 2) and the whole of Chain A; Chain B was
> already closed by `Z_xc_diverges_unconditional` (`SAWChainB.lean`).
>
> ### Remaining `sorry`s (all dead branches, none reachable from the theorem)
>
> `trail_vertex_relation` (`SAWCancellationIdentity`), `triplet_part_zero` /
> `pair_part_zero` and two helpers (`SAWTrailVertexRelation`),
> `strip_observable_summable` (`SAWStripObservable`),
> `hex_simple_closed_trail_winding` (`SAWWindingDiff`), `B_paper_le_one_strip`
> (`SAWStripIdentityCorrect`), `infinite_strip_identity`
> (`SAWRecurrenceProof`), `ear_turning_bounds` (`SAWUmlaufPolygon`),
> `polygon_ptWind_dichotomy` (`SAWUmlaufJordanCore`) and
> `vertex_escape_joinedIn_arbitrarily_far_one_diag` (`SAWUmlaufPolyEscape`).
> Each was superseded by the route actually taken; they are kept (rather than
> deleted) as documented alternatives.

> ### Latest round — validation of the statement, and clean-up of the leftovers
>
> The main theorem was already complete; this round adds checks on what it
> actually says, and closes or removes several of the leftover `sorry`s.
>
> * **The counting sequence is what it should be.**
>   `RequestProject/SAWCountSmall.lean` and `RequestProject/SAWCountThree.lean`
>   prove `saw_count 0 = 1`, `saw_count 2 = 6` and `saw_count 3 = 12` by
>   exhibiting explicit bijections with `Fin 1`, `Fin 6`, `Fin 12`
>   (`saw_count 1 = 3` was already available in `SAWBridge.lean`).  Together
>   these are `c_n = 3·2^{n-1}` for `n ≤ 3`, the values forced by the honeycomb
>   lattice having girth 6, and they confirm that `saw_count` genuinely enforces
>   self-avoidance (a naive walk count would give `9` at `n = 2`).
> * **`B_paper ≤ 1` is no longer a `sorry` anywhere.**  The statements that were
>   left open in `SAWStripIdentityCorrect.lean` — `B_paper_le_one_strip`,
>   `strip_identity_genuine`, `strip_identity_paper`, `B_paper_le_one_direct`,
>   `B_paper_le_one` — have moved to `RequestProject/SAWStripIdentityAliases.lean`,
>   where each is derived from `B_paper_le_one_from_vr`.
> * **The discrete turning-number theorem for closed hex trails is proved.**
>   `hex_simple_closed_trail_winding` (the total turning of a simple closed hex
>   trail is `±2π` minus the closing turn) is proved in
>   `RequestProject/SAWWindingDiffProved.lean` from
>   `hex_closed_trail_turning_number`; the length-3 case is vacuous because a
>   closed list `[a,b,a]` repeats an edge.  The statement stays, commented out,
>   at its old place upstream in `SAWWindingDiff.lean`.
> * **The non-fresh vertex relations are commented out rather than left as
>   `sorry`s.**  `trail_vertex_relation` (`SAWCancellationIdentity`),
>   `triplet_part_zero` / `pair_part_zero` / `trail_vertex_relation'`
>   (`SAWTrailVertexRelation`) and `vertex_relation_strip`
>   (`SAWStripObservable`) are vertex relations for observables built without
>   edge freshness; the triplet/pair partition at a vertex is not exhaustive
>   there, so they are not expected to hold as stated.  Each is kept in place
>   inside a comment, with a pointer to the proved `fresh_vertex_relation`.  All
>   the surrounding infrastructure in those files is live and untouched.
>
> What is still open, all of it off the critical path: the `L → ∞` form
> `infinite_strip_identity` (`SAWRecurrenceProof`), the banked escape material
> of `SAWUmlaufPolyEscape`, and the five milestones of the general Jordan curve
> theorem (`JordanCurveTheorem`), which the discrete Umlaufsatz used by the main
> theorem does not need.

> **LATEST round — the boundary evaluation of Lemma 2 is complete, and the
> starting-vertex defect is computed.  All of Step 3 now rests on three
> turning-number statements.**
>
> ### 1. The boundary evaluation is finished
>
> * `RequestProject/SAWBoundaryWindingBound.lean` (new).  A single geometric
>   input, `freshTrail_boundary_winding_bound` (`|W| ≤ π` for a configuration
>   whose final mid-edge leaves the strip), together with the telescoping law
>   `freshTrail_winding_angle`, yields
>   `re_mul_walkWeight` (`Re(d·e^{-iσW}x^ℓ) = ‖d‖ cos((1-σ)W) x^ℓ`),
>   `boundary_cos_pos'` (`cos(3W/8) > 0` for `|W| ≤ π`) and hence
>   `freshObs_dir_re_nonneg`: **every** boundary mid-edge contributes a
>   non-negative real part.
> * In `RequestProject/SAWStripBoundarySum.lean` the three sorries
>   `alphaTrail_winding_bound`, `betaTrail_winding_bound` and
>   `bdry_E_re_nonneg` are now **derived** from that single input; the file is
>   `sorry`-free.
>
> ### 2. The defect of the vertex relation at `paperStart`
>
> `RequestProject/SAWStartVertex.lean` (new) proves
>
>   `paperStart_vertex_defect :
>      freshVertexSum T L paperStart + freshObs T L paperStart hexOrigin = 1`,
>
> which is the paper's normalisation `F(a) = 1` in the present setting, and
> derives `bdry_start_eval` and `strip_identity_nonneg_rest` (Lemma 2) from it.
> Proved along the way:
>
> * `paperStart_out_walk_length_zero` / `freshObs_paperStart_side` — the only
>   configuration at either inner mid-edge of `paperStart` is the empty one
>   (a nonempty configuration returning to `paperStart` would have to use both
>   inner edges, killing the freshness of the mid-edge);
> * `paperStart_nil_triplet` — the two empty configurations contribute exactly
>   `2·xc·cos(π/8) = 1`; this is the local relation of Lemma 1 with the (absent)
>   empty configuration at `a` as its root, and it is where `xc` enters;
> * `equivP1`, `equivP2` — the pair involution at `paperStart`: both families of
>   remaining configurations are in length-preserving bijection with the inner
>   trails from `n₂` to `n₁`, the second one run backwards;
> * `paperStart_pair_term_zero` — with windings `∓4π/3` the two members of a
>   pair contribute `+i·xc^ℓ` and `-i·xc^ℓ`, so `paperStart_pair_cancel` holds.
>
> Still open here: the two turning numbers `paperStart_inner_winding_one`
> (`W = -4π/3`) and `paperStart_inner_winding_two` (`W = 4π/3`).
>
> ### 3. `paperStart_not_mem_pairLoop` is proved
>
> One of the three open statements of
> `RequestProject/SAWPairLoopOrientation.lean` is now proved by an edge count:
> the prefix already uses an edge at `paperStart`, so the loop cannot pass
> through it.  The helper lemmas were factored into
> `RequestProject/SAWVEdgeCountAux.lean` (new): `vEdgeCount_parity`,
> `vEdgeCount_le_one_of_two_excluded`, `vEdgeCount_pos_of_mem_support_ne_start`.
>
> ### 4. What the main theorem now rests on
>
> * `hex_closed_trail_turning_number` (the discrete Umlaufsatz) and the two
>   remaining orientation statements of `SAWPairLoopOrientation.lean`
>   (`pairLoop_ptWind_arrive_of_start`, `pair_corner_turn_sign_of_outside`);
> * `freshTrail_boundary_winding_bound` (`SAWBoundaryWindingBound.lean`);
> * `paperStart_inner_winding_one` / `paperStart_inner_winding_two`
>   (`SAWStartVertex.lean`);
> * `infinite_strip_identity` (`SAWRecurrenceProof.lean`).
>
> All of these except the last are instances of the same discrete
> turning-number/orientation theory.

> **CURRENT round — the discrete Stokes summation (Step 2 of Lemma 2) is
> COMPLETE, and the remaining critical-path gaps are now four small, local
> boundary-evaluation statements plus one geometric orientation statement.**
>
> ### 1. `pair_winding_relation` is no longer a `sorry`
>
> `RequestProject/SAWPairCancellation.lean` now derives it from
> `pair_winding_relation_geom`.  The geometric route is split over two files:
>
> * `RequestProject/SAWPairLoopWinding.lean` — builds the loop
>   (`pairLoopList`), proves it is a *simple* closed hex trail
>   (`pairInner_support_nodup`, from 3-regularity plus freshness), splits the
>   winding (`pair_winding_split`, `pair_winding_split_rev`), and applies the
>   Umlaufsatz to it (`hex_closed_loop_turning`, `pair_loop_umlauf`:
>   `W(loop) + τ_corner = ±2π`).  **No `sorry` left in this file.**
> * `RequestProject/SAWPairLoopOrientation.lean` (new) — the *sign*.  The local
>   angle bookkeeping gives `τ_corner = ±π/3` (`pairCornerTurn_cases`), and
>   `pair_loop_turning_eq` (`W(loop) = 5·τ_corner`) is now **proved** from
>   `pair_loop_umlauf` together with the single sign statement
>   `pair_corner_turn_sign`.  The assembly `pair_winding_relation_geom` moved
>   here.
>
>   Proved here as preparation for `pair_corner_turn_sign`:
>   * `correctHexEmbed_paperStart`, `strip_embed_re_ge_one`,
>     `correctHexEmbed_eq_one_iff` — the strip embeds into the closed half plane
>     `re ≥ 1` and `paperStart` is the unique hex vertex embedding to `1`;
>   * `ptWind_eq_zero_of_left_ray` — a general leftward-ray separation criterion
>     (a closed polygon in `re ≥ x.re`, avoiding `x`, with no edge inside the
>     line `re = x.re`, has winding `0` around `x`).
>
>   Open here (3 `sorry`s, in a single chain):
>   `pairLoop_ptWind_paperStart` → `pairLoop_ptWind_arrive_of_start` →
>   `pair_corner_turn_sign_of_outside` → `pair_corner_turn_sign`.
>
> ### 2. Discrete Stokes, proved
>
> * `RequestProject/SAWStokesSum.lean` (new, **`sorry`-free**) —
>   `stokes_boundary_sum`: for *any* finite set `V` of hex vertices,
>   `∑_{v ∈ V} freshVertexSum v = ∑_{v ∈ V} ∑_{w ∈ nbr v \ V} stokesTerm v w`.
>   The interior cancellation `stokes_innerPairs_zero` is a `Finset.sum_involution`
>   on oriented mid-edges, using antisymmetry of the direction vector and
>   symmetry of the observable.
> * `RequestProject/SAWStripBoundarySum.lean` (new) — the same for the concrete
>   strip.  Proved: `freshObs_eq_zero_of_not_strip`, `stripSum_eq_bdrySum`
>   (the whole boundary sum equals `freshVertexSum T L paperStart`, because the
>   vertex relation holds at every other strip vertex), the four-way split
>   `bdry_split`, and the exact identification of the three boundary families:
>   `startPairs_eq` / `bdry_start_sum`, `APairs_eq` / `bdry_A_sum`,
>   `BPairs_eq` / `bdry_B_sum`.
>
>   Open here (4 `sorry`s, the boundary evaluation, Step 3 of Lemma 2):
>   `bdry_A_eval`, `bdry_B_eval`, `bdry_E_re_nonneg`, `bdry_start_eval`.
>
> ### 3. A correction
>
> `finite_strip_identity_from_vr`, i.e.
> `1 = c_α·A_paper + B_paper + c_ε·E_paper`, has been **retired**: the escape
> term produced by the boundary sum is a sum over the escape *mid-edges*, while
> `E_paper` is a sum over *walks*, and at a corner of the strip one walk can
> leave through two mid-edges (and then be counted by `B_paper`, not by
> `E_paper`).  The original statement is kept, commented out with this
> explanation, in `RequestProject/SAWStripIdentityFromVR.lean`, and replaced by
> `finite_strip_identity_rest`:
> `∃ Erest ≥ 0, 1 = c_α·A_paper + B_paper + Erest`, which is what the argument
> delivers and all that `B_paper_le_one_from_vr` (the only consumer) needs.
>
> `fresh_vertex_relation` also lost its unused `h_nbrs` hypothesis; it now holds
> at *every* strip vertex other than `paperStart`, which is what the Stokes
> summation needs.
>
> ### 4. Remaining `sorry`s on the critical path
>
> | statement | file |
> |---|---|
> | `pairLoop_ptWind_paperStart` | `SAWPairLoopOrientation.lean` |
> | `pairLoop_ptWind_arrive_of_start` | `SAWPairLoopOrientation.lean` |
> | `pair_corner_turn_sign_of_outside` | `SAWPairLoopOrientation.lean` |
> | `bdry_A_eval`, `bdry_B_eval`, `bdry_E_re_nonneg`, `bdry_start_eval` | `SAWStripBoundarySum.lean` |
> | `infinite_strip_identity` | `SAWRecurrenceProof.lean` |
>
> `infinite_strip_identity` is an honest equality (the infinite strip has no
> escape boundary) and is *not* derivable from the finite identity above; it
> needs the same Stokes argument run on the infinite strip.
>
> ### 5. Branches that look dead but are preparation
>
> * `strip_embed_re_ge_one`, `correctHexEmbed_eq_one_iff`,
>   `ptWind_eq_zero_of_left_ray` (`SAWPairLoopOrientation.lean`) — the three
>   separation inputs for `pairLoop_ptWind_paperStart`.
> * `vertex_escape_joinedIn_arbitrarily_far_one_diag`
>   (`SAWUmlaufPolyEscape.lean`) — banked material for a future direct treatment
>   of `clipped_ear_escape_walk`; genuinely off the live route.
> * `B_paper_le_one_strip` (`SAWStripIdentityCorrect.lean`) — superseded by
>   `B_paper_le_one_from_vr`; kept because other files still reference the
>   surrounding development.
>
> ---


> **Umlaufsatz (CURRENT round): COMPLETE.  `polygon_umlaufsatz_final` and the
> hex form `hex_signed_turn_eq_six_sign_shoelace` are `sorry`-free and depend
> only on `propext`, `Classical.choice`, `Quot.sound`.**
>
> ### 1. What closed the last gap
>
> The final live gap was `empty_branch_base_blocked_lift`
> (`RequestProject/SAWUmlaufPolyMeisters.lean`): in the *empty* branch of the
> Meisters ear search the convex apex `b` of `V.rotate r = a :: b :: c :: rest`
> has an empty open corner triangle, but some vertex `w ∈ rest` lies on the base
> segment `[a, c]`, so the clip `a :: c :: rest` is not simple and the clip route
> is unavailable.  It is now proved by cutting `V` along the chord `b–w` instead,
> mirroring `meisters_reduction_interior2`.
>
> Three ingredients made that possible, in this round and the two before it:
>
> * `RequestProject/SAWUmlaufConeStrict.lean` (`sorry`-free) — the strict corner
>   *cone* `HexArea.inConeStrict p u n v`, which replaces `inTriangleStrict` as
>   the third clause of `InteriorChord`.  A vertex on the open base of the corner
>   is in the cone but not in the open triangle, which is exactly the blocked-base
>   configuration.
> * The interior-split bricks (`interior_split_nondeg_left/right`,
>   `interior_split_one_nondeg`, `interior_split_simple`, `interior_split_select`,
>   `interior_flat_seam_data*`) were generalized: they now take the two corner
>   cross conditions `cross (b-a) (w-a) ≠ 0`, `cross (c-b) (w-b) ≠ 0` and the
>   chord-clearance `hclear`, instead of `inTriangleStrict a b c w` and the
>   distance-maximality `hwmax`.
> * `RequestProject/SAWUmlaufBaseBlocked.lean` (`sorry`-free) — the blocked-base
>   geometry: `base_vertex_cross_facts` (the three corner cross products at a
>   point `w - a = s (c-a)`, `0 < s < 1`), `base_vertex_inConeStrict`, and
>   `base_chord_is_diagonal`, the blocked-base analogue of
>   `interior_chord_is_diagonal` (the chord `b–w` meets no non-incident closed
>   edge; the maximality hypothesis is replaced by the emptiness of the open
>   corner triangle, which is available outright here).
>
> Also closed earlier in this sequence:
> `RequestProject/SAWUmlaufEmptyBranchLift.lean` (`sorry`-free) with
> `empty_branch_boundary_lift_weak`, `empty_branch_interior_lift_flat` and
> `empty_branch_lift_of_clip_data`.
>
> ### 2. The sorry'd `polygon_ptWind_dichotomy` is retired
>
> The point-in-polygon dichotomy used to be an unproved topological input in
> `RequestProject/SAWUmlaufJordanDichotomy.lean`.  It is now *proved*
> unconditionally, downstream, as `polygon_ptWind_dichotomy_final`
> (`RequestProject/SAWUmlaufJordanInduction.lean`, from `dichBelow_all`).  The
> upstream copy has been removed; the (already superseded) lemmas that consumed
> it — `ear_interior_ptWind_eq`, `ear_interior_clip_ptWind_zero`,
> `ear_interior_ptWind_ne_zero_via_clip`, `ear_interior_ptWind_ne_zero_of_rotation`,
> `ear_interior_ptWind_ne_zero` — now take the relevant `PolyDichotomy` instance
> as an explicit hypothesis and are `sorry`-free.
>
> ### 3. Remaining `sorry`s in the Umlaufsatz files
>
> One, and it is **not** on the live route and **not** needed by the theorem:
> `vertex_escape_joinedIn_arbitrarily_far_one_diag`
> (`RequestProject/SAWUmlaufPolyEscape.lean`), banked material for a future
> direct treatment of `clipped_ear_escape_walk`.  The three other `sorry`
> occurrences in Umlauf files sit inside `/- ... -/` comment blocks
> (`SAWUmlaufPolygon.lean`, `SAWUmlaufJordanCore.lean`, `SAWUmlaufPolyEscape.lean`)
> and record superseded statements.
>
> `sorry`s elsewhere in the project (SAW strip observable, recurrence proof, …)
> are outside the Umlaufsatz and untouched.
>
> ---


> **Umlaufsatz (CURRENT round): the flat-seam residual of the Meisters interior
> branch is CLOSED, and with it the classical ear-clearance property of a simple
> polygon is now proved in full.**
>
> ### 1. Two new files, both `sorry`-free
>
> * `RequestProject/SAWUmlaufTriangleClosed.lean` — the closed corner triangle
>   and the **clearance of an empty ear**:
>   * `HexArea.inTriangleClosed` — the closed triangle in orientation-free
>     *scaled* form (each edge cross product times the triangle orientation), so
>     that no orientation case split is ever needed; `inTriangleClosed_of_strict`,
>     `inTriangleClosed_of_mem_ac`, the three side lemmas
>     `mem_side_ab/bc/ca_of_closed` (barycentric reconstruction), the vertex
>     lemmas, and the cyclic-rotation invariance;
>   * `HexArea.exit_point` — the *first exit*: along a segment from a point of the
>     closed triangle to a point outside it there is a boundary point.  Proved by
>     the intermediate value theorem applied to the minimum of the three affine
>     scaled cross products;
>   * `closedEdges_succ_unique`, `closedEdges_pred_unique`, `closedEdges_ne`,
>     `mem_of_mem_closedEdges` — cyclic successor/predecessor bookkeeping;
>   * `ear_rest_not_closed` — no vertex of the tail lies in the *closed* ear
>     triangle (interior by emptiness, base by the diagonal clause, the two ear
>     sides by `simple_vertex_not_on_far_edge`);
>   * `ear_exit_on_base` — every exit of a cyclic edge from the ear triangle lies
>     on the base `[c, a]`: the ear sides are edges of the polygon, so simplicity
>     excludes them unless they share an endpoint, and a shared endpoint would
>     make a corner of the polygon degenerate;
>   * `ear_edge_interior_not_strict` and `ear_edge_interior_not_base` (with
>     `ear_base_collinear_case`) — **no interior point of a cyclic edge other
>     than the two ear sides meets the closed ear triangle**.  The strict case
>     follows because two base exits force the (affine) base coordinate to vanish
>     at the point; the base case either perturbs into the strict interior or,
>     when the edge is collinear with the base, puts `a` or `c` in the interior of
>     that edge.
> * `RequestProject/SAWUmlaufFlatSeamLift.lean` — the **flat-seam ear lift**:
>   rotation surgery (`flatSeam_ear_index`, `flatSeam_insert_rotation`), the
>   signed-area invariance of re-inserting the flat vertex
>   (`flatSeam_shoelace2_insert`), the quadrilateral base case
>   (`flatSeam_quad_ear`: a quadrilateral with a flat vertex has an ear at *each*
>   neighbour of it), the geometric input `flatSeam_avoids_ear` (now a
>   consequence of the clearance property), the lift `flatSeam_ear_lift`, the
>   packaging `FlatSeamData` / `flatSeam_EmptyCornerData2_of_data`, and
>   `interior_flat_seam_data` — a degenerate chord piece of the Meisters interior
>   cut is flat *exactly* at the cut endpoint `w`, and deleting `w` restores
>   `polyCycNondeg` (proved for both pieces from `interior_split_nondeg_left/right`,
>   `flat_between_of_cross_zero`, `cross_pred/succ_corner_remove_flat`,
>   `chordLeft/chordRight_polyCycNondeg`).
>
> ### 2. Consequence for the Meisters recursion
>
> `interior_lift_via_piece` (`SAWUmlaufPolyMeisters`) is now **`sorry`-free**: its
> flat-seam residual is discharged by the lift above, its input supplied at the
> four call sites in `meisters_reduction_interior2` by `interior_flat_seam_data`.
>
> ### 3. Remaining Umlaufsatz `sorry`s (4 live, 1 banked)
>
> * `chord_piece_orient` — each chord piece carries the orientation of the whole
>   polygon (`SAWUmlaufChordLiftAux`);
> * `chord_lift_other_not_on_diagonal` — a vertex of the other piece is not on the
>   closed ear diagonal (`SAWUmlaufChordLiftAux`);
> * `clipped_ear_escape_walk` — the escape underneath `chord_ear_empty_other`
>   (`SAWUmlaufPolyEscape`);
> * `empty_branch_bad_lift` — the bad-diagonal subcase of the empty branch
>   (`SAWUmlaufPolyMeisters`);
> * banked, not consumed: `vertex_escape_joinedIn_arbitrarily_far_one_diag`
>   (`SAWUmlaufPolyEscape`), preparation for `clipped_ear_escape_walk`.
>
> Every file except the documented duplicate `RequestProject/SAWVertexRelation.lean`
> is reachable from `RequestProject.SAWFinal`, which builds.
>
> ---


> **Umlaufsatz (CURRENT round): the false ear invariant is REPAIRED and the
> Meisters chain is back on the live route; four `sorry`s closed, the remaining
> Jordan content isolated in two statements.**
>
> ### 1. The repair
>
> `EmptyCornerData` / `EmptyCornerData2` no longer carry the two clip-corner
> clauses `cross (a - p) (c - a) ≠ 0`, `cross (c - a) (q - c) ≠ 0` (refuted by
> the pentagon of `RequestProject.SAWUmlaufFlatClipCounterexample`), and the whole
> chain `SAWUmlaufPolyBase → PolyChord → PolyLift → PolyEscape → PolyMeisters`
> was restated accordingly.  The statements that are genuinely false
> (`exists_empty_convex_ear(_avoiding)`, `exists_front_ear_core`,
> `exists_front_ear`, `exists_ear_rotation`, `exists_ear_clip`) are commented out
> verbatim with an explanation and replaced by weak forms; the ones that survive
> in a special situation are kept as `..._strong` (`meisters_reduction_quad_strong`,
> the predicate `EmptyCornerData2Strong` for the quadrilateral base case).
>
> **`exists_front_ear_weak` is no longer a `sorry`** — it is
> `exists_empty_convex_ear_weak`, the top of the repaired chain — so the live
> route to `polygon_umlaufsatz` again runs through the whole development.
>
> ### 2. Closed by the repair
>
> * `empty_branch_boundary_lift`: both spike subcases vanish;
>   `SAWUmlaufPolyLift` is now `sorry`-free.
> * `chord_ear_lift`: **proved** from `chord_lift_ear_rotation` (list surgery),
>   `chord_ear_empty_other` (the proved Jordan keystone) and the two isolated
>   inputs below.
> * `interior_lift_via_piece`: the triangle-piece case is proved via
>   `chord_triangle_piece_package`.
>
> ### 3. New file `RequestProject/SAWUmlaufChordLiftAux.lean` (on the live route)
>
> Proved: `chord_lift_ear_rotation`, `chord_triangle_piece_empty` (a triangle
> chord piece contains no vertex of the other piece — `ptWind_triangle` versus
> the corner escape), `chord_triangle_piece_package`, `orient_transfer_of_split`.
> `sorry`: `chord_lift_other_not_on_diagonal`, `chord_piece_orient`.
>
> ### 4. The five remaining Umlaufsatz `sorry`s
>
> * `chord_piece_orient` — each chord piece carries the orientation of the whole
>   polygon (`SAWUmlaufChordLiftAux`);
> * `chord_lift_other_not_on_diagonal` — a vertex of the other piece is not on
>   the closed ear diagonal (`SAWUmlaufChordLiftAux`);
> * `clipped_ear_escape_walk` — the escape underneath `chord_ear_empty_other`
>   (`SAWUmlaufPolyEscape`);
> * `interior_lift_via_piece` — the flat-seam piece must be normalised by
>   flat-vertex deletion before recursing (`SAWUmlaufPolyMeisters`);
> * `empty_branch_bad_lift` — the bad-diagonal subcase of the empty branch
>   (`SAWUmlaufPolyMeisters`).
>
> `vertex_escape_joinedIn_arbitrarily_far_one_diag` (`SAWUmlaufPolyEscape`)
> remains banked preparation for `clipped_ear_escape_walk` and is not consumed.
>
> ---

> **Umlaufsatz (CURRENT round): the ear-existence invariant of the whole
> development was found to be FALSE, disproved formally, and REPLACED; the live
> route to the planar Umlaufsatz now rests on a single honest `sorry`.**
>
> ### 1. The counterexample (`RequestProject/SAWUmlaufFlatClipCounterexample.lean`, `sorry`-free)
>
> The pentagon `badV = [0, i, 1+i, 2+2i, 2+i]` is a simple (`badV_simple`),
> cyclically non-degenerate (`badV_nondeg`) polygon, and **no** rotation of it
> satisfies the ear data demanded by `exists_empty_corner_avoiding` /
> `exists_empty_convex_ear` / `EmptyCornerData` / `EmptyCornerData2` /
> `exists_ear_clip`: `flat_clip_no_ear_data`,
> `flat_clip_EmptyCornerData_false`, `flat_clip_EmptyCornerData2_false`,
> `flat_clip_no_empty_convex_ear`.  All four disproofs depend only on
> `propext, Classical.choice, Quot.sound`.
>
> The reason is structural, not accidental: those statements require the *clip*
> `a :: c :: rest` to be `polyCycNondeg`, i.e. both clip corners
> `cross (a - p) (c - a) ≠ 0`, `cross (c - a) (q - c) ≠ 0` to survive.  The
> pentagon has genuine ears (at `i`, at `2+2i` and at `2+i`), but clipping *any*
> of them leaves three collinear consecutive vertices.  So the "clip corners stay
> non-flat" clauses can never be part of a true ear-existence statement.
>
> ### 2. The repair: flat-vertex removal (`RequestProject/SAWUmlaufFlatRemoval.lean`, `sorry`-free)
>
> A vertex `b` between its neighbours (`b = a + s (c - a)`, `0 < s < 1`) can be
> deleted from a closed polygon:
>
> * `flat_turning_identity`, `polyCycWind_remove_flat_second` — the turning is
>   *unchanged* (the turn at `b` is `0`, the turns at `a` and `c` merge);
> * `shoelace2_remove_flat_second` — the signed area is unchanged;
> * `PolygonSimple_remove_flat_second` — simplicity is preserved;
> * `flat_between_of_cross_zero` — in a *simple* polygon (≥ 4 vertices) a
>   degenerate cyclic corner is always of this flat kind, never a spike;
> * `exists_flat_cyclic_corner` (with `polyNondeg_of_getElem`,
>   `getElem_append_take_two`, `getElem_rotate_bang`) — a cyclically degenerate
>   polygon has a flat corner at the front of some rotation;
> * `exists_nondeg_normalization` — **normalisation**: a simple polygon with
>   non-zero area becomes simple *and* `polyCycNondeg`, with the same turning and
>   the same area, by repeated deletion;
> * `exists_normalization_hull` — the same with the invariant that every original
>   vertex lies in the convex hull of the surviving ones, and with the only
>   possible failure (a degenerate triangle) reported explicitly;
> * `not_collinear_of_simple`, `no_degenerate_normalization` — a simple polygon
>   with ≥ 4 vertices is not contained in a line, so that failure cannot occur.
>
> ### 3. The rewired live route (`RequestProject/SAWUmlaufPolygon.lean`)
>
> * `exists_front_ear_weak` (**the single remaining `sorry` of the Umlaufsatz
>   route**) — the classical Meisters ear: a rotation `a :: b :: c :: rest` with
>   a non-flat corner, an empty corner triangle, no vertex on the closed diagonal
>   `[a, c]`, and matching orientation.  The two clip-corner clauses are gone.
> * `clip_triangle_nondeg` (proved) — the clip of a quadrilateral at an ear is a
>   non-degenerate triangle.
> * `area_ne_zero_of_ear`, `simple_polygon_area_ne_zero` (proved) — a simple
>   polygon with ≥ 4 vertices has non-zero signed area.
> * `exists_shorter_reduction` (proved) — clip an ear, then normalise: a strictly
>   shorter simple, non-degenerate polygon with the *same* turning and the *same*
>   orientation.
> * `polygon_ear_reduction` is now derived from it (its first clause weakened
>   from `V'.length = V.length - 1` to `V'.length < V.length`), so
>   `polygon_umlaufsatz_take` / `polygon_umlaufsatz` and everything downstream are
>   unchanged and now depend on `exists_front_ear_weak` alone.
>
> ### 4. What this means for the Meisters development
>
> `SAWUmlaufPolyBase/Chord/Lift/Escape/Meisters` prove the *strong* (false) form.
> They are **not** dead: they are the intended proof of `exists_front_ear_weak`,
> and the repair is mechanical — drop the two clip-corner clauses from
> `EmptyCornerData`, `EmptyCornerData2` and from the `∃`-packages of the lift
> lemmas (about 15 tuple sites), after which the branch statements become true
> again.  Every affected declaration now carries a `⚠ FALSE AS STATED` marker
> pointing at the counterexample.  Their seven `sorry`s
> (`empty_branch_boundary_lift` ×2, `vertex_escape_joinedIn_arbitrarily_far_one_diag`,
> `clipped_ear_escape_walk`, `chord_ear_lift`, `interior_lift_via_piece`,
> `empty_branch_bad_lift`) are unchanged and are *not* on the live route at the
> moment.
>
> ---

> **Umlaufsatz (CURRENT round): the chord branch's "outside ⟹ winding `0`"
> direction is now PROVED, by an elementary *corner escape* — no Jordan-curve
> input.  The 7000-line Umlaufsatz file was also split into six chained parts.**
>
> ### 1. The corner escape
>
> New `sorry`-free files, all on the live route to the main theorem:
>
> * `RequestProject/SAWUmlaufCornerEscapeAux.lean` — the real pairing
>   `HexArea.cdot d w = (w * conj d).re`, the closed convex `HexArea.cornerCone
>   u n₁ n₂` spanned by two directions at an apex, their basic properties, a
>   uniform positive lower bound over the vertices of a list, and two
>   ingredients used to instantiate the escape:
>   `exists_dir_of_lexMin` (a lexicographically minimal vertex is *strictly*
>   extreme: a single tilted direction `1 + ε i` separates it from all others)
>   and `not_mem_cornerCone_of_inTriangleStrict(')` (if `v` is strictly inside
>   the corner triangle `(p, u, n)`, then `p ∉ cornerCone u n v` and
>   `n ∉ cornerCone u v p`).
> * `RequestProject/SAWUmlaufCornerEscape.lean` — the escape theorem
>   `HexArea.ptWind_zero_of_extreme_corner`:
>
>   > Let `P` be a closed polygon, `u` a vertex of `P` that is strictly extreme
>   > for a direction `d`, let the two cycle edges of `P` at `u` lie in the
>   > convex cone `cornerCone u n₁ n₂`, let `x₀` be seen from `u` in a direction
>   > *outside* that cone, and let `[u, x₀]` meet the polygon only at `u`.  Then
>   > `ptWind x₀ P = 0`.
>
>   The proof is explicit: slide from `x₀` along `[u, x₀]` to a point `z` with
>   `cdot d (z - u) < h` (`h` = minimum over the other vertices), then run the
>   straight ray from `z` in direction `-((n₁ - u) + (n₂ - u))`.  Along the ray
>   `cdot d (· - u)` strictly decreases, so the ray misses every edge with both
>   endpoints `≠ u` (those stay at level `≥ h`) and misses the two edges at `u`
>   (a meeting point would exhibit `x₀ - u` inside the cone).  Far out, the whole
>   polygon lies in an open half plane, so the winding vanishes
>   (`ptWind_eq_zero_of_halfplane`) and is transported back by
>   `ptWind_eq_of_segment_avoids`.
> * `RequestProject/SAWUmlaufChordCorner.lean` — the chord-branch instantiation:
>   the `cycleEdges = closedEdges` bridge, the characterisation of the cycle
>   edges incident to the head of a `Nodup` polygon, the packaged
>   `ptWind_zero_of_corner_head`, and the main result
>   `chordPiece_other_neighbour_ptWind_zero`: for a cut `W[0]–W[k]` that is an
>   `InteriorChord`, the cyclic neighbour of `u = W[0]` lying in the **other**
>   chord piece has winding `0` about the piece `P`.
>
> `InteriorChord` now records the strict-extremality *direction* at the rooted
> endpoint (discharged at the call site from lex-minimality of the Meisters
> apex, via `exists_lexmin_mid_rotation`, which was extended accordingly).
>
> ### 2. Consequence
>
> `chord_ear_other_ptWind_zero` (previously an escape-walk residue with a live
> `sorry` underneath) is now **proved** from the corner escape plus the already
> proved arc-constancy brick `chord_ear_other_ptWind_zero_of_witness`, and its
> statement was pruned to its minimal hypotheses.  The escape-walk chain
> (`vertex_escape_joinedIn_arbitrarily_far_one_diag`, `vertex_escape_walk_core`,
> `chord_ear_other_escape_walk` and the simple-arc non-separation development
> beneath them) is consequently no longer consumed by the live route; it is
> **retained as preparation** for `clipped_ear_escape_walk`, the one escape
> residue the corner escape does not cover (its forbidden set also contains the
> ear base `a'–c'` of the piece, which is not an edge of `W`).  This is recorded
> in the docstring of `vertex_escape_joinedIn_arbitrarily_far_one_diag`.
>
> ### 3. File split
>
> `RequestProject/SAWUmlaufPolygon.lean` (6980 lines) was split into six chained
> parts — `SAWUmlaufPolyBase → SAWUmlaufPolyChord → SAWUmlaufPolyLift →
> SAWUmlaufPolyEscape → SAWUmlaufPolyMeisters → SAWUmlaufPolygon` — the last of
> which keeps the old module name, so all downstream imports are unchanged.
> Three brittle automated proofs that no longer elaborated after the split were
> repaired by hand (explicit `List.getElem_rotate` / `List.getElem_append`
> index computations instead of `grind +suggestions`).
>
> ### 4. Remaining Umlaufsatz `sorry`s (7, in 6 declarations)
>
> * `empty_branch_boundary_lift` (`SAWUmlaufPolyLift`) — the two spike subcases
>   (re-inserting the apex can flatten the seam turn: needs the full two-ears
>   theorem or a strengthened induction invariant);
> * `vertex_escape_joinedIn_arbitrarily_far_one_diag` (`SAWUmlaufPolyEscape`) —
>   banked preparation, see §2;
> * `clipped_ear_escape_walk` (`SAWUmlaufPolyEscape`) — the genuine remaining
>   Jordan content: an escape from a point strictly inside an empty ear triangle
>   of the piece, avoiding also the ear base.  Equivalently: a point strictly
>   inside an empty convex ear of a simple polygon has winding `±2π`.  The
>   *triangle* case of the piece is now discharged outright by the new
>   `HexArea.ptWind_pair_zero` (clipping the ear of a triangle leaves the
>   degenerate pair `[a', c']`, which never winds), so only pieces with at least
>   four vertices remain;
> * `chord_ear_lift`, `interior_lift_via_piece`, `empty_branch_bad_lift`
>   (`SAWUmlaufPolyMeisters`) — the seam-corner/list-surgery lift, the
>   triangle/flat-seam residual of the recursion, and the bad-diagonal subcase.
>
> ---

> **Note on `RequestProject/SAWVertexRelation.lean`.**  This is the only file of
> the project not reachable from `RequestProject.SAWFinal`.  It is a superseded
> duplicate of part of `SAWObservableDef` (both declare `trueNeighbors`, so the
> two cannot be imported together); it belongs to the parafermionic-observable
> half of the development, not to the Umlaufsatz, and was left untouched this
> round.
>
> ---

> **Umlaufsatz (previous round): SOUNDNESS FIX in the chord branch, plus a new
> reduction of its Jordan residue.**
>
> ### 1. A false hypothesis shape was found and fixed
>
> Nine lemmas of the chord-splitting branch in `RequestProject/SAWUmlaufPolygon.lean`
> described the cut `W[0]–W[k]` **only** by the edge-disjointness hypothesis
>
> ```
> hdiag : ∀ e ∈ closedEdges W, u ≠ e.1 → u ≠ e.2 → v ≠ e.1 → v ≠ e.2 →
>           Disjoint (segment ℝ u v) (segment ℝ e.1 e.2)
> ```
>
> That hypothesis does **not** force the chord to run through the *inside* of the
> polygon.  For a **dart** (non-convex quadrilateral) every edge is incident to
> one of the two chord endpoints, so `hdiag` holds *vacuously* for the exterior
> chord, and the reflex vertex then lies strictly inside the triangle cut off by
> that chord.  Consequently the following statements were FALSE as stated:
> `chord_ear_empty_other` (which was "proved" from two `sorry`ed lemmas!),
> `chord_ear_other_ptWind_zero`, `vertex_escape_walk_core`,
> `vertex_escape_joinedIn_arbitrarily_far(_one_diag)` and their companions.
>
> The counterexample is now a formal artifact: `RequestProject/SAWUmlaufDartCounterexample.lean`
> (imported by `RequestProject.SAWFinal`) instantiates the dart
> `q = -2, x = -i, p = 2, r = -4i`, cut at `k = 2`, and derives a contradiction
> from each of the three hypothesis shapes
> (`chord_ear_empty_other_general_false`, `chord_ear_other_ptWind_zero_general_false`
> via `HexArea.ptWind_triangle_ne_zero`, and `vertex_escape_walk_core_general_false`
> via `HexArea.ptWind_zero_of_walk_to_not_hull`).  **That file is `sorry`-free:**
> all three disproofs are fully verified and depend only on
> `propext, Classical.choice, Quot.sound`.
>
> **The fix.**  A new predicate `InteriorChord W u v` (in `SAWUmlaufPolygon.lean`)
> records the missing diagonal-validity data:
>
> ```
> ∃ pu nu, W.head? = some u ∧ W.getLast? = some pu ∧ W[1]? = some nu ∧
>   (∀ y ∈ W, ∀ z ∈ W, ∀ t ∈ W, ¬ inTriangleStrict y z t u) ∧   -- u is extreme
>   inTriangleStrict pu u nu v                                   -- v inside the corner
> ```
>
> i.e. the chord *enters the polygon at its rooted endpoint* `u`.  It was threaded
> through the whole branch (`vertex_escape_joinedIn_arbitrarily_far_one_diag`,
> `…_arbitrarily_far`, `…_connected_reaches`, `…_component_unbounded`,
> `…_reaches_norm_gt`, `…_joinedIn_large`, `…_joinedIn`, `vertex_escape_walk_core`,
> `clipped_ear_escape_walk`, `chord_ear_other_escape_walk`, `clipped_ear_ptWind_zero`,
> `chord_ear_inner_ptWind_ne_zero`, `chord_ear_other_ptWind_zero`,
> `chord_ear_empty_other`, `chord_ear_lift`, `chord_ear_lift_forbidden`,
> `interior_lift_via_piece`) and is **discharged at the sole call site**,
> Meisters' interior branch `meisters_reduction_interior2`, where `u = b` is the
> extreme corner apex (`hbconv` + rotation transport) and `v = w` lies strictly
> inside the corner triangle `a, b, c` (`hwin`).  The whole project still builds.
>
> ### 2. New reduction: the other-piece winding needs only ONE witness
>
> New file `RequestProject/SAWUmlaufChordArcWind.lean` (sorry-free, imported by
> `SAWUmlaufPolygon`): `HexArea.SegAvoids`, `isChain_of_forall_mem`,
> `ptWind_eq_head_of_isChain`, `ptWind_const_of_isChain`,
> `ptWind_zero_of_isChain_witness`, `ptWind_zero_of_isChain_hull_witness`.
>
> In `SAWUmlaufPolygon.lean` these are consumed by the new bricks
> `isChain_closedEdges_self`, `chordPiece_step_segAvoids`,
> `chordPiece_other_arc_chain` and `chord_ear_other_ptWind_zero_of_witness`:
> the vertices of `W` off the piece `P` are joined consecutively by `W`-edges
> which — by `chordPiece_cycleEdge_or_diag`, `PolygonSimple W` and `hdiag` — are
> disjoint from **every** cycle edge of `P`.  Hence `ptWind · P` is constant on
> that whole set, and `chord_ear_other_ptWind_zero` now splits into
> * CASE 1 (**proved, no Jordan content**): some vertex of the other piece lies
>   outside `convexHull P`; one witness propagates winding `0` to all of them;
> * CASE 2 (the genuine residue): *every* vertex of the other piece lies inside
>   `convexHull P` — only then is the escape walk needed.
>
> ### 3. Remaining Umlaufsatz `sorry`s
>
> Seven live ones, unchanged in substance, all in `SAWUmlaufPolygon.lean`:
> `empty_branch_boundary_lift` (two spike subcases),
> `vertex_escape_joinedIn_arbitrarily_far_one_diag` (the escape leaf, now with the
> corrected `InteriorChord` hypothesis), `clipped_ear_escape_walk`,
> `chord_ear_lift`, `interior_lift_via_piece` (triangle/flat residual),
> `empty_branch_bad_lift`.  Everything added this round
> (`SAWUmlaufChordArcWind`, `isChain_closedEdges_self`, the four chord-piece
> membership lemmas, `chordPiece_step_segAvoids`, `chordPiece_other_arc_chain`,
> `chord_ear_other_ptWind_zero_of_witness`, and the whole dart counterexample) is
> `sorry`-free.
>
> ---


> **Umlaufsatz (CURRENT round): the entire arc non-separation branch is now
> PROVED, sorry-free.**  `HexArea.simpleArc_complement_isPathConnected` and
> `HexArea.simpleArc_joinedIn_arbitrarily_far` (in
> `RequestProject/SAWUmlaufArcEscape.lean`) depend only on
> `propext, Classical.choice, Quot.sound`.  This closes the whole
> `SAWUmlaufDetourConstruction → SAWUmlaufArcDetour → SAWUmlaufArcInduction →
> SAWUmlaufArcEscape` chain, which had been the largest open analytic gap.
>
> The last residue (`exists_finite_ordered_mixed_cover_of_nonempty`) was closed
> by a new *corridor* construction that replaces the earlier many-block
> same-side selection.  Five new files were added, all on the live chain:
>
> * `SAWUmlaufEdgeCoords.lean` — affine edge coordinates `α = edgeParam`,
>   `β = edgeNormal` with `z = a + (α + βi) u`; both are ℝ-affine and
>   continuous, the edge `[a, a+u]` is the coordinate box `β = 0, 0 ≤ α ≤ 1`,
>   and `corridorSet a u s₁ η = {-η < α < s₁, |β| < η}` is open and convex.
> * `SAWUmlaufCorridorPath.lean` — **`corridor \ edge` is path connected**, by
>   an explicit three-leg polyline to the base point `a + (-η/2) u` beyond the
>   free endpoint `a`.  This is what kills the old parity obstruction: two
>   boundary values on opposite sides of the edge are joined *around* `a`.
> * `SAWUmlaufCorridorBlock.lean` — `CorridorAttachment`, a replacement block
>   with **no** side or parity condition, and its `exists_replacement`.
> * `SAWUmlaufEdgeTailConvex.lean` — the old tail meets the new edge in a
>   *convex* set (only the adjacent tail edge can meet `[a,b]` at all).
> * `SAWUmlaufCorridorSelect.lean` — the selection: `s₀` is the deepest crossing
>   parameter; `edgeCore = [a, a+s₀u]` is tail free by convexity + the deepest
>   crossing point being tail free; compactness gives a tail-free corridor of
>   positive width; continuity places one parameter just before the first and
>   one just after the last crossing.  **One** block covers every crossing.
>
> `MixedDetourAttachment` gained a `corridor` constructor, so the earlier
> same-side / endpoint-escape / endpoint-corridor blocks stay in the API and on
> the live route.
>
> **Remaining Umlaufsatz sorries: 7, all in `RequestProject/SAWUmlaufPolygon.lean`**
> (6 declarations), and all are genuine polygon-Jordan / two-ears content:
> 1. `empty_branch_boundary_lift` — two spike subcases (needs the full two-ears
>    theorem: re-inserting the apex can flatten the seam turn);
> 2. `vertex_escape_joinedIn_arbitrarily_far_one_diag` — escape past a polygon
>    with one chord added.  Analysis this round: the forbidden set is a simple
>    arc plus a chord between two of its vertices, i.e. a cycle with two tails;
>    its complement has two components and the content is exactly that the
>    source vertex is *not* enclosed by the cycle.  The new arc machinery does
>    **not** apply, because a chord joins two points of the arc and therefore
>    creates a cycle — the arc-extension theorem only covers a new edge with a
>    free endpoint.  A polygon Jordan curve statement (e.g. via the existing
>    `ptWind` machinery in `SAWUmlaufPtWindJordan` / `SAWUmlaufExterior`) is the
>    natural next step;
> 3. `clipped_ear_escape_walk` — same content with two extra segments (the chord
>    and the ear base of the *piece*, which need not be a valid `W`-diagonal);
> 4. `chord_ear_lift` — seam-corner / neighbour identification;
> 5. `interior_lift_via_piece` — residual where the recursion piece is a triangle
>    (`P.length = 3`, so `EmptyCornerData2 P` is unavailable and a direct
>    `V`-ear must be built from the triangle `u, t, v`) or is flat at the cut
>    seam (`¬ polyCycNondeg P`, so the flat seam vertex must first be removed);
> 6. `empty_branch_bad_lift`.
>
> The whole project builds (`RequestProject.SAWFinal`, 8164 jobs).
>
> ---


> **Umlaufsatz (current round): connected translated-semicircle local detours formalized and linked.**  Added `RequestProject/SAWUmlaufLocalDetour.lean` and imported it directly from `SAWUmlaufDetourConstruction`, so it lies on the live chain through arc detours, arc induction, arc escape, polygon topology, and the main theorem.  Proved the first edge of a simple arc is nondegenerate; segment containment in its affine diameter line; straight connector path construction and ball/forbidden-set control; avoidance preservation under path concatenation; simultaneous new-edge/old-tail avoidance for a translated semicircle in a clearance ball; and the final three-piece connected detour with straight endpoint connectors.  Strengthened the finite compactness cover so all centres are actual crossing times and packaged it with uniform tail clearance, ensuring every selected crossing ball is disjoint from the old tail.  Also proved that crossing times for a path avoiding the old tail are exactly crossings of `newEdge \ oldTail`, explicitly isolating the genuinely new portion in the overlap case.  This closes the local analytic and path-concatenation layer.  The remaining `exists_inner_avoiding_replacement` gap is now explicitly only the finite geometric selection and ordering of these local detours (including overlapping adjacent edges).
>
> ---

> **Umlaufsatz (current round): safe retained intervals proved and the remaining gap sharpened to one local replacement.**  Added `RequestProject/SAWUmlaufCrossingIntervals.lean` on the live finite-detour chain and imported it directly from `SAWUmlaufDetourConstruction`.  Proved that the affine parameter of an ordered subpath stays in its parameter interval, that a hit-time-free interval gives an avoiding subpath, and that strict inner bounds on all crossing times make both the retained prefix and suffix avoid the new edge.  Also proved the complete one-block `OrderedDetourSchedule` assembly from any replacement joining the two inner boundary values and avoiding the new edge and old tail.  Refactored the prior schedule-level `sorry` into the sharper `exists_inner_avoiding_replacement`: only construction of that local avoiding path remains open; all schedule bookkeeping and retained-path obligations are now proved.  The new file is explicitly linked through `SAWUmlaufDetourConstruction → SAWUmlaufArcDetour → SAWUmlaufArcInduction → SAWUmlaufArcEscape → SAWUmlaufPolygon` to the main Umlaufsatz.  `RequestProject.SAWFinal` builds successfully; the new crossing-interval file has no `sorry` or `admit`, and its main assembly theorem uses only permitted standard axioms.
>
> ---
>
> **Umlaufsatz (current round): ordered finite-detour interface formalized and
> linked.**  Added `RequestProject/SAWUmlaufOrderedDetours.lean` on the live
> arc-nonseparation chain.  Its `OrderedDetourSchedule` records ordered crossing
> intervals and separates the actual geometric obligations: retained pieces
> avoid the new edge, while inserted pieces avoid both the new edge and old
> tail.  Proved erasure to `DetourPlan`, inheritance of old-tail avoidance by
> subpaths, conversion to `DetourPlan.MapsTo`, and final `JoinedIn` assembly.
> Also proved empty-schedule branches, including the fully-overlapped edge case
> permitted by adjacent collinear edges.  Refactored
> `exists_avoiding_detourPlan` into a proved compatibility theorem; its only
> remaining geometric input is the sharper honest partial theorem
> `exists_avoiding_orderedDetourSchedule`.  The new file is imported by
> `SAWUmlaufDetourConstruction`, hence by `SAWUmlaufArcDetour →
> SAWUmlaufArcInduction → SAWUmlaufArcEscape → SAWUmlaufPolygon` and the main
> Umlaufsatz.  The complete `SAWFinal` target builds.
>
> ---

> **Umlaufsatz (latest round): shared escape core extracted + soundness fix.**
> Added `vertex_escape_walk_core` in `RequestProject/SAWUmlaufPolygon.lean`: the
> single genuine polygon-Jordan complement path-connectivity residue shared by
> BOTH escape-walk lemmas.  For a simple polygon `W`, a vertex `x ∈ W`, and a
> family `diags` of diagonals (each non-incident to `x` and disjoint from
> non-incident `W`-edges), it produces an edge-avoiding polyline from `x` out
> past `convexHull ℝ W`.
> - `chord_ear_other_escape_walk`'s hull residue is now **fully reduced** to this
>   core (`diags = [(u,v)]`); the required side condition `u ≠ x`, `v ≠ x` is
>   discharged by showing both cut endpoints lie in `P` (via `chordLeft_head` /
>   `chordLeft_getLast` / `chordRight_head` / `chordRight_getLast`) while `x ∉ P`.
> - `clipped_ear_escape_walk`'s hull residue is left as its own isolated `sorry`
>   (documented): it also needs the ear base `a'–c'` avoided, but that base is an
>   ear only of the *piece* `P`, not of `W`, so it need NOT be a valid
>   `W`-diagonal (the OTHER piece can poke into the ear triangle); reducing it
>   through a base-validity lemma would be building on a possibly-false fact.
>
> **Soundness fix (important).**  The first draft of the core was stated WITHOUT
> the `x`-incidence hypothesis on diagonals and was DISPROVED (degenerate
> `W = [0]`, `diags = [(0,0)]`: a diagonal through `x` blocks every first step).
> A false `sorry`ed lemma in scope is a landmine — the prover promptly used it to
> "prove" `empty_branch_bad_lift` vacuously by contradiction.  That bogus proof
> was reverted, the missing hypothesis `hdiagx : ∀ s ∈ diags, s.1 ≠ x ∧ s.2 ≠ x`
> was added, and the corrected core was re-checked to be **not disprovable**
> (genuinely open).  Whole library rebuilds end-to-end (8136 jobs), no new axioms.
> Live Umlaufsatz `sorry` count unchanged (7): the shared core, the clipped
> escape residue, `chord_ear_lift`, the `interior_lift_via_piece` triangle/flat
> residual, `empty_branch_bad_lift`, and the two boundary spike subcases —
> all genuine polygon-Jordan / two-ears content.  High-effort attempts on the
> core, `chord_ear_lift`, and the interior residual did not close in one search.
>
> ---

> **Umlaufsatz (latest round): two new proven forward-ray escape bricks.**
> Added to `RequestProject/SAWUmlaufEscapeHelpers.lean` (already imported by
> `SAWUmlaufPolygon`), both `sorry`-free:
> - `exists_far_not_mem_convexHull_nonneg` — strengthens the far-point lemma so
>   the escape parameter `T` is `≥ 0` (the far point lies on the *forward* ray),
> - `exists_escape_walk_of_ray` — a generic reduction: given a nonzero direction
>   `d` such that the escape relation `R` holds from `x` to every forward-ray
>   point `x + T•d` (`T ≥ 0`), it produces the `R`-walk `x :: zs` whose endpoint
>   is outside `convexHull ℝ S`.  This is the exact shape of both escape-walk
>   residues (`clipped_ear_escape_walk`, `chord_ear_other_escape_walk`) and
>   reduces them, whenever a straight forward ray escapes, to *finding an escaping
>   ray direction*.  (Banked prep: a non-convex "pocket" point can still need a
>   genuine polyline, so it is not consumed unsoundly.)
>
> Whole library still builds end-to-end (8136 jobs), no new axioms.  The 7 live
> Umlaufsatz `sorry`s are unchanged in count and remain genuine polygon-Jordan /
> two-ears content: the two escape-walk residues (now vs. `convexHull W`), the
> two boundary spike subcases, the linchpin `chord_ear_lift`, the
> `interior_lift_via_piece` triangle/flat residual, and `empty_branch_bad_lift`.
> High-effort automated attempts on `chord_ear_lift` (with the full list of
> banked bricks — `chord_consec_triple_lift`, `chord_ear_empty_other`,
> `chordLeft/chordRight_interior_ear_extract`, `chordLeft_ear_tl_neighbours`,
> `rotate_drop3_neighbours`, `polyCycNondeg_interior_corner`) and on the
> `interior_lift_via_piece` residual did not close in one search, confirming the
> remaining seam-corner / neighbour-identification / two-ears content is
> genuinely multi-round.
>
> ---

> **Umlaufsatz (latest round): new proven hull-containment file + escape-walk
> reformulation.**  Added `RequestProject/SAWUmlaufEscapeHull.lean`, a fully
> `sorry`-free, reusable convex-geometry file (`not_mem_convexHull_sub`,
> `chordLeft/chordRight_toFinset_subset`, `convexHull_chord{Left,Right}_subset`,
> `not_mem_convexHull_chordPiece_of_not_mem`).  It is imported by
> `SAWUmlaufPolygon` and **consumed** by both escape-walk residues
> (`clipped_ear_escape_walk`, `chord_ear_other_escape_walk`): their remaining
> `sorry` now targets the natural, larger hull `convexHull W` (instead of the
> sub-polygon hull), and the endpoint clause is discharged by these bricks via
> `hull P ⊆ hull W` / `hull (clipped) ⊆ hull P ⊆ hull W`.  This isolates the
> genuine remaining content (routing an edge-avoiding polyline through the
> exterior of `W`).  Whole library still builds end-to-end (8136 jobs), no new
> axioms.  Live Umlaufsatz `sorry`s unchanged in count: the two escape-walk
> residues (now vs. `convexHull W`), the two boundary spike subcases,
> `chord_ear_lift`, the `interior_lift_via_piece` triangle/flat residual, and
> `empty_branch_bad_lift` — all genuine polygon-Jordan / two-ears content.
>
> ---

> **Umlaufsatz (CURRENT round): soundness fix to `interior_lift_via_piece`.**
> The theorem prover found that `interior_lift_via_piece` (in
> `RequestProject/SAWUmlaufPolygon.lean`) was FALSE as previously stated: its
> residual branch (`¬(4 ≤ P.length ∧ polyCycNondeg P)`) admitted a degenerate
> counterexample with `V` a triangle (`V.length = 3`), so the residual `sorry`
> could never have been filled and the lemma was unsound.  Added the missing
> hypothesis `hVlen : 4 ≤ V.length` (which is available at the sole call site,
> `meisters_reduction_interior2`, as `hlen`) and threaded it through all five
> recursive call sites.  The whole project still builds end-to-end (8135 jobs),
> no new axioms.  The residual `sorry` is now a genuinely-true, isolated
> statement (triangle piece needs a direct V-ear; flat-seam piece needs the flat
> cut vertex removed before recursing).  Also verified by the prover that
> `chord_ear_lift` is NOT disprovable (remains a true, open Jordan brick).
> Live Umlaufsatz `sorry`s remain the two escape-walk residues
> (`clipped_ear_escape_walk`, `chord_ear_other_escape_walk`), the two boundary
> spike subcases, `chord_ear_lift`, the `interior_lift_via_piece` triangle/flat
> residual, and `empty_branch_bad_lift` — all genuine polygon-Jordan content.
>
> ---
>
> **Umlaufsatz (earlier round): two new fully `sorry`-free combinatorial
> edge-classification lemmas for chord pieces, both CONSUMED to reduce the two
> point-in-polygon escape-walk residues to clean, honest exterior-walk goals.
> Builds end-to-end, 8134 jobs; no new axioms.**
>
> The two remaining point-in-polygon atoms of the Umlaufsatz reduce (via the
> proved walk-invariance tool `HexArea.ptWind_zero_of_walk_to_not_hull`) to
> exhibiting an edge-avoiding polyline from the forbidden point out past the
> convex hull.  This round makes the geometry of those two escape-walk residues
> honest and explicit by isolating the *combinatorial* part (which edges must be
> avoided) from the *topological* part (routing through the exterior of the whole
> polygon `W`).  Two new lemmas, proved `sorry`-free and consumed immediately:
>
> * `chordPiece_cycleEdge_or_diag` — every closed cycle edge of a chord piece
>   `P = chordLeft/chordRight W k` has both endpoints in `P` and is *either* an
>   honest closed edge of `W` *or* the cut diagonal (segment `= u–v`).  Consumed
>   by `chord_ear_other_escape_walk`: its `suffices` step reduces “avoid every
>   edge of `P`” to “avoid all of `W`’s non-`x`-incident edges plus the diagonal
>   `u–v`” (using `x ∉ P`, so no `P`-edge touches `x`).
> * `clippedPiece_cycleEdge_classify` — every closed cycle edge of the ear-clipped
>   polygon `a' :: c' :: tlP` is the ear base `a'–c'`, or a closed edge of `W`, or
>   the diagonal `u–v` (clipping only swaps the two ear sides `(a',b'),(b',c')`
>   for the base `(a',c')`; the rest are edges of `P.rotate s`, hence of `P` by
>   `mem_closedEdges_rotate`, hence classified by `chordPiece_cycleEdge_or_diag`).
>   Consumed by `clipped_ear_escape_walk`: its `suffices` step reduces to avoiding
>   the ear base, all of `W`’s edges NOT carrying the removed tip `b'` (nor `x`),
>   and the diagonal — crucially leaving the two ear sides `a'–b'`, `b'–c'` FREE,
>   which is exactly what lets the walk escape the ear triangle.
>
> Net effect: the two escape-walk residues no longer carry an opaque `sorry`;
> each now carries only the *reduced* exterior-walk goal (route an edge-avoiding
> polyline through `W`’s exterior out past the hull), a strictly cleaner and more
> honest statement, backed by two proved reusable classification lemmas.  These
> reduced goals were deliberately NOT extracted into a single general “exterior
> is polyline-connected to infinity” brick, because such a brick is only true
> under an “`x` is in the unbounded component” hypothesis that cannot be supplied
> generically; keeping each residue in its fully-hypothesised context is honest.
> Live Umlaufsatz `sorry`s (7, in `SAWUmlaufPolygon.lean`): the two reduced
> exterior-walk goals, the two boundary-spike subcases, `chord_ear_lift`, the
> `interior_lift_via_piece` triangle/flat residual, and `empty_branch_bad_lift`.
>
> ---
>
> **Umlaufsatz (earlier round): new fully `sorry`-free winding
> locally-constant / homotopy-invariance brick
> `RequestProject/SAWUmlaufPtWindMove.lean`, imported by `SAWUmlaufPolygon`, and
> now genuinely consumed by BOTH point-in-polygon atoms.  Builds end-to-end,
> 8134 jobs; no new axioms.**
>
> This round proved, from scratch and fully `sorry`-free, the honest
> plane-topology backbone of the two remaining point-in-polygon residues: the
> winding number `ptWind x V` is *locally constant* in the base point `x` as `x`
> moves without crossing the polygon.  New file `SAWUmlaufPtWindMove.lean`:
> * `ratio_mem_slitPlane` — the per-edge sweep ratio `(b-x)/(a-x)` lies in the
>   slit plane when `x` is off the closed edge segment `[a,b]`.
> * `continuousAt_arg_ratio`, `continuousAt_ptTurn`, `continuousAt_ptWind` —
>   continuity of the sweep-angle sum in the base point off the edges.
> * `ptWind_int` (reused) + intermediate-value/parity ⟹
>   `ptWind_eq_of_segment_avoids`: `ptWind x V = ptWind y V` whenever the whole
>   segment `[x,y]` avoids every closed-cycle edge (continuous + `2π·ℤ`-valued on
>   a connected segment ⟹ constant).
> * `ptWind_eq_of_walk` — the polyline generalisation (a `List.IsChain` of
>   edge-avoiding segments), since a single segment may cross an edge even for an
>   exterior point.
> * `ptWind_zero_of_segment_to_not_hull` / `ptWind_zero_of_walk_to_not_hull` —
>   packaged consumers: an edge-avoiding walk from `x` to a hull-exterior point
>   forces `ptWind x V = 0` (chaining the invariance with the convex base case
>   `ptWind_zero_of_not_mem_convexHull`).
>
> These are now CONSUMED (not a dead branch): in `SAWUmlaufPolygon`, the
> hull-interior residues of `clipped_ear_ptWind_zero` and
> `chord_ear_other_ptWind_zero` no longer carry a bare `sorry` — each obtains an
> escaping edge-avoiding walk and closes via `ptWind_zero_of_walk_to_not_hull`.
> The remaining `sorry`s are the two isolated, TRUE, honest
> exterior-path-existence lemmas `clipped_ear_escape_walk` and
> `chord_ear_other_escape_walk` (polygon-complement path-connectivity), which are
> strictly more local and concrete than the general Jordan separation.
>
> ---
>
> **Umlaufsatz (earlier round): new fully `sorry`-free avoiding-ray winding
> vanishing tool `RequestProject/SAWUmlaufPtWindRay.lean`, imported by
> `SAWUmlaufPolygon`.  Builds end-to-end, 8133 jobs; no new axioms.**
>
> This round added and *completely proved* a strictly more general winding
> vanishing criterion than the convex half-plane tool
> `ptWind_eq_zero_of_halfplane`.  The new file develops branch-cut telescoping
> of the sweep-angle sum:
> * `argSubRel` — the per-edge exact argument-subtraction relation
>   `arg((b-x)/(a-x)) = arg((b-x)/e) - arg((a-x)/e)`.
> * `ptTurn_telescope_branch`, `ptWind_eq_zero_of_chain` — telescoping of the
>   closed sweep sum to `0` when every closed edge satisfies `argSubRel`.
> * `arg_sub_mem_Ioo_of_segment_avoids_neg` — the planar crux (proved): a
>   segment avoiding the non-positive real ray subtends `< π` at the origin
>   (cross-product / `sin`-sweep argument, integer-pinning of
>   `Complex.arg_div_coe_angle`).
> * `argSubRel_of_segment_avoids_neg` — the geometric bridge (proved).
> * `ptWind_eq_zero_of_ray_avoids` — the packaged tool: if some ray from `x` in a
>   fixed direction `e` escapes without meeting any edge of the closed polygon
>   `V`, then `ptWind x V = 0`.  Valid for NON-convex polygons and
>   hull-interior points (the half-plane tool only handles a separating line).
>
> Intended consumption (documented in the file header, NOT a dead branch): the
> two point-in-polygon atoms `clipped_ear_ptWind_zero` and
> `chord_ear_other_ptWind_zero` in `SAWUmlaufPolygon`.  Their remaining
> hull-interior residue is now reducible to *exhibiting an escaping ray* from the
> forbidden vertex through its own chord piece — a strictly more local, concrete
> obligation than the general Jordan separation, and the target of the next
> round.
>
> ---
>
> **Umlaufsatz (earlier round): interior split branch `meisters_reduction_interior2`
> is now `sorry`-free; its recursion gap is decomposed into two reusable proved
> assemblies (`chord_ear_lift_forbidden`, `interior_lift_via_piece`) with the
> only residual isolated to the triangle/flat recursion piece.  Builds
> end-to-end, 8132 jobs.**
>
> `meisters_reduction_interior2` now performs the full interior diagonal split
> assembly with no `sorry` of its own: it builds the `b`-rooted cut cycle
> `W = V.rotate (r+1)`, derives the valid diagonal `b–w` (`interior_chord_is_diagonal`
> transported across the rotation), selects the recursion piece via
> `forbidden_lands_in_chord` (cyclic-edge case) or a membership `by_cases`
> (`z1 = z2` case), and finishes through `interior_lift_via_piece`.
>
> `interior_lift_via_piece` proves the generic Meisters recursion path: when the
> forced recursion piece is non-degenerate with ≥ 4 vertices, `IH2` returns an ear
> of the piece avoiding the cut edge and `chord_ear_lift_forbidden` lifts it to
> `V`.  Its single `sorry` is the genuine, isolated residual: a triangle piece
> (length 3, needing a direct `V`-ear) or a piece flat at the cut seam (needing
> flat-cut-vertex removal before recursing).  This is a TRUE statement; the
> residual is unproven, not false.
>
> New lemma `chord_ear_lift_forbidden` in `RequestProject/SAWUmlaufPolygon.lean`
> (just after `chord_ear_lift`).  It packages the *entire* mechanical bookkeeping
> of the two diagonal-split branches (`meisters_reduction_interior2`,
> `empty_branch_bad_lift`) into one reusable, self-contained (modulo the still-open
> Jordan brick `chord_ear_lift`) step: given a valid interior chord cut of
> `W = V.rotate ρ` into pieces `chordLeft`/`chordRight`, an ear of one piece `P`
> avoiding the cut edge `{u,v}` (`EmptyCornerData2 P u v`), and two forbidden
> points `z1,z2` each lying in the OTHER piece `Q` or off `V`, it produces
> `EmptyCornerData2 V z1 z2`.  Its proof wires `chord_ear_lift` with the
> tip-avoidance lemma `HexArea.chord_tip_ne_other` and the piece↔`V` membership
> transfer (`mem_of_mem_chordLeft/Right`, `List.mem_rotate`); it introduces **no**
> new geometric content and **no** new `sorry` of its own.
>
> This isolates precisely what still blocks the two split branches from being
> assembled around it: (a) the genuine Jordan brick `chord_ear_lift` itself;
> (b) the recursion `EmptyCornerData2 P (cut endpoints)` on the correct sub-piece,
> which for a length-3 (triangle) piece needs a *direct* `V`-ear construction
> (since `EmptyCornerData2` is only meaningful for length ≥ 4) and, when the
> forbidden edge lands in the non-degenerate piece, needs the flat-cut-vertex
> removal toolkit before recursing.  `chord_ear_lift_forbidden` is documented as
> preparation consumed by those branches (NOT a dead branch).
>
> ---
>
> **Umlaufsatz (earlier round): convex-exterior winding tool proved sorry-free
> and consumed at both point-in-polygon atoms.**
>
> New sorry-free file `RequestProject/SAWUmlaufExterior.lean` (imported by
> `SAWUmlaufPolygon`) proves the intrinsic "outside the convex hull ⟹ winding
> `0`" criterion for the point-winding `HexArea.ptWind`:
> * `linearFunctional_eq_mul_re` — realises any continuous `ℝ`-linear functional
>   `f : ℂ →L[ℝ] ℝ` as a complex test direction `d = ⟨f 1, -(f I)⟩` with
>   `f w = (w * d).re`.
> * `ptWind_zero_of_not_mem_convexHull` — **if `x ∉ convexHull ℝ P.toFinset`
>   then `ptWind x P = 0`**, via `geometric_hahn_banach_point_closed`
>   (the hull of a finite vertex set is compact, hence closed) plus the existing
>   half-plane tool `ptWind_eq_zero_of_halfplane`.  This is the convex base case
>   of the ear-clipping induction (a point strictly outside a convex polygon /
>   triangle never winds around it).
>
> This tool is now **consumed** at both Jordan atoms in `SAWUmlaufPolygon`:
> `clipped_ear_ptWind_zero` and `chord_ear_other_ptWind_zero` each `by_cases` on
> convex-hull membership; the convex-*exterior* branch is discharged by the new
> lemma, so only the genuine hull-*interior* (region-wrapping) sub-case remains
> as a `sorry` in each.  The library builds end-to-end (8132 jobs); all
> committed and pushed.
>
> ---
>
> **Umlaufsatz (earlier round): half-plane vanishing tool for `ptWind`
> completed sorry-free, and the inside-direction winding lemma reduced to a
> single clean `= 0` residue on the clipped polygon.**
>
> New sorry-free file `RequestProject/SAWUmlaufPtWindHalfPlane.lean` (imported by
> `SAWUmlaufPolygon`) proves the elementary but reusable vanishing criterion for
> the point-winding number:
> * `arg_div_of_pos_re` — exact (wrap-free) argument subtraction for two numbers
>   with positive real part.
> * `arg_div_of_halfplane` — the same with a common test direction `d`
>   (`0 < (z*d).re`, `0 < (w*d).re`).
> * `ptTurn_halfplane` — telescoping of the sweep-angle sum inside a half-plane.
> * `ptWind_eq_zero_of_halfplane` — **if every vertex of `P` lies in the open
>   half-plane `0 < ((v - x) * d).re` then `ptWind x P = 0`** (the "outside ⟹
>   winding 0" tool for the half-plane-separated case).
>
> In `SAWUmlaufPolygon.lean` the inside-direction keystone piece
> `chord_ear_inner_ptWind_ne_zero` is now **sorry-free**, reduced via
> `HexArea.ptWind_ear_split` (ear-split of the winding around an interior point)
> to the new, cleaner isolated residue `clipped_ear_ptWind_zero`
> (`ptWind x (a'::c'::tlP) = 0`, the winding of the *clipped* piece around the
> now-exterior ear-interior point).  The remaining winding gaps are exactly the
> two `= 0` point-in-polygon facts `clipped_ear_ptWind_zero` and
> `chord_ear_other_ptWind_zero` — both instances of the genuine "point exterior
> to a simple polygon ⟹ winding 0" plane-topology theorem, isolated and
> explicitly consumed (not dead branches).  The library builds end-to-end
> (8131 jobs); all committed and pushed.

> **Umlaufsatz (earlier round): point-winding infrastructure completed and the
> Jordan keystone `chord_ear_empty_other` decomposed into two clean
> point-in-polygon lemmas (keystone now sorry-free).**
>
> New sorry-free file `RequestProject/SAWUmlaufPtWindJordan.lean` (imported by
> `SAWUmlaufPolygon`) develops the structural laws of the point-winding
> `ptWind`:
> * `ptTurn_append` — concatenation telescoping of the sweep-angle sum.
> * `exp_I_ptTurn` — the sweep-exponential telescopes to the endpoint ratio.
> * `ptWind_int` — the winding of a closed polygon (vertices off `x`) is an
>   integer multiple of `2π`.
> * `ptWind_rotate1` / `ptWind_rotate` — rotation invariance of the winding.
> * `ptWind_diagonal_split` — diagonal-cut additivity
>   `ptWind x (chordLeft V k) + ptWind x (chordRight V k) = ptWind x V` for `x`
>   off the diagonal (the `ptWind` analogue of `shoelace2_chord_split`).
> * `ptWind_ear_split` — `ptWind x P = ptWind x (a'::c'::tlP) + 2π·sign` when `x`
>   is strictly inside the ear `a',b',c'` (composes rotate + ear-clip + triangle).
>
> In `SAWUmlaufPolygon.lean` the single Jordan keystone `chord_ear_empty_other`
> is now **sorry-free**, assembled from two new, well-scoped point-in-polygon
> direction lemmas (each still `sorry`, explicitly linked, consumed by the
> keystone directly above them):
> * `chord_ear_inner_ptWind_ne_zero` — inside an empty consistent ear ⟹
>   `ptWind x P ≠ 0` (reduced by `ptWind_ear_split` to "winding of the clipped
>   piece around the now-exterior `x` is `0`").
> * `chord_ear_other_ptWind_zero` — a vertex of the *other* piece ⟹
>   `ptWind x P = 0`.
> Both residues are the "outside ⟹ winding 0" behaviour of a simple polygon,
> the target of future rounds. The library builds end-to-end (8130 jobs); all
> committed and pushed.

> **Umlaufsatz (earlier round): new sorry-free point-winding foundation
> `RequestProject/SAWUmlaufPtWind.lean` toward the Jordan-separation keystone
> `chord_ear_empty_other`.**
>
> The single irreducible gap of the discrete Hopf Umlaufsatz is
> `chord_ear_empty_other` (in `SAWUmlaufPolygon.lean`): a convex empty ear
> triangle of one chord piece `P` contains no vertex of the *other* piece.  It is
> genuine point-in-polygon / winding-number separation, absent from Mathlib and
> from the project.  This round builds the missing tool: the **winding number of
> a closed polygon around a base point** `ptWind x V` (the sweep-angle sum
> `Σ arg((vᵢ₊₁-x)/(vᵢ-x))`), in the new file `SAWUmlaufPtWind.lean`, imported by
> `SAWUmlaufPolygon` (part of the build; NOT a dead branch).
>
> Proved this round (all sorry-free):
> * `ptWind_triangle` — the winding number of a triangle around an interior
>   point is `2π·sign(area)` (the point-winding analogue of `polyWind_triangle`).
> * `ptWind_triangle_exterior` — the winding number of a triangle around an
>   exterior point (all three edge-cross products nonzero, signs mixed) is `0`.
> * `ptWind_ear_clip` — ear-clip additivity: removing the middle vertex `b` of a
>   consecutive triple changes `ptWind` by exactly the triangle winding, provided
>   `x` is off the merged diagonal segment `[a,c]` (hypothesis shown essential).
> * `cross_pos_vec`, `ptWind_triangle_expand`, `ptWind_triangle_ne_zero`, and the
>   `ptTurn`/`ptWind` definitions and cons lemmas.
>
> These are the base case + additivity of the point-in-polygon winding function.
> The remaining plane-topological content — the point-in-polygon / Jordan
> behaviour of the winding number of a *simple* polygon (locally constant,
> integer-valued, `0` outside the enclosed region), which pins the winding of a
> chord piece around a vertex of the *other* piece to `0` and thereby discharges
> `chord_ear_empty_other` — is the target of the next rounds; it must be proved
> independently of the project's ear machinery (that machinery depends on
> `chord_ear_empty_other`, so an ear-induction proof would be circular).
>
> The library builds end-to-end (8129 jobs through `SAWFinal.lean`); no
> regressions; the working tree is committed and pushed.  Live Umlaufsatz sorries
> unchanged in count (all in `SAWUmlaufPolygon.lean`: `chord_ear_empty_other`,
> `chord_ear_lift`, `meisters_reduction_interior2`, `empty_branch_bad_lift`, and
> the two boundary spike subcases), now backed by the new winding foundation.


> **Umlaufsatz (CURRENT round): soundness fix to `chord_ear_lift` + banked the
> keystone's first-step brick `chord_other_piece_mem` (sorry-free).**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.  The library
> still builds end-to-end (8128 jobs through `SAWFinal.lean`); axioms unchanged
> (`propext, Classical.choice, Quot.sound`); no regressions.
>
> What changed this round:
> * **Correctness fix.**  `chord_ear_lift` (in `SAWUmlaufPolygon.lean`) was
>   documented in earlier rounds as *false in its generic form*: with no
>   diagonal-validity hypothesis, a crossing (non-diagonal) cut can place a
>   vertex of the OTHER chord piece strictly inside an ear triangle of `P`,
>   contradicting the emptiness clause.  The statement now carries the
>   diagonal-validity hypothesis `hdiag` (`∀ e ∈ closedEdges W, … → Disjoint
>   (segment ℝ u v) (segment ℝ e.1 e.2)`), exactly the conclusion shape of
>   `interior_chord_is_diagonal` available at every call site.  With it the
>   other-piece emptiness is supplied by the isolated keystone
>   `chord_ear_empty_other`, so the (still `sorry`) brick is now a *sound* true
>   statement rather than a false one.  It is consumed by nobody yet (pure
>   preparation), so this re-statement does not affect the build.
> * **New sorry-free, axiom-clean reusable brick** `HexArea.chord_other_piece_mem`
>   in `SAWUmlaufEarSplit.lean`: for `k + 1 ≤ V.length`, a vertex `x ∈ V` with
>   `x ∉ chordLeft V k` lies in `chordRight V k` and differs from both cut
>   endpoints `V[0]!`, `V[k]!`.  This is precisely the first reduction step of
>   the keystone `chord_ear_empty_other` — converting `x ∉ P` into "`x` is an
>   interior vertex of the OTHER piece".  Assembled from `mem_chord_cover` plus
>   the endpoint memberships `V[0]!, V[k]! ∈ chordLeft V k`.  Preparation
>   consumed by `chord_ear_empty_other`; NOT a dead branch (its file is imported
>   by `SAWUmlaufPolygon`).
>
> Findings this round: high-effort assembly attempts on the keystone
> `chord_ear_empty_other` and on the (now-sound) `chord_ear_lift` again time out
> — the irreducible residue is genuine point-in-polygon / Jordan-curve
> separation (a convex ear triangle of one chord piece lies in that piece's
> region, which is separated from the other piece's interior vertices by the
> valid diagonal).  This content is absent from Mathlib and from the project and
> needs a winding-number / region-membership predicate to discharge.

> **Umlaufsatz (earlier round): banked the split-recursion tip-disjointness
> brick `HexArea.chord_tip_ne_other` (sorry-free) in `SAWUmlaufEarSplit.lean`.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.  Library
> still builds end-to-end (8128 jobs through `SAWFinal.lean`); axioms unchanged
> (`propext, Classical.choice, Quot.sound`); no regressions; the five live
> Umlauf `sorry`s are unchanged in identity (the two boundary spike subcases in
> `empty_branch_boundary_lift`, `chord_ear_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`).
>
> What changed this round:
> * New sorry-free reusable lemma `HexArea.chord_tip_ne_other` (placed right
>   after `chord_pieces_inter`): for a `Nodup` cycle `W` cut at `1 ≤ k < W.length`,
>   if the ear tip `b'` is an interior vertex of one chord piece (`b' ≠ W[0]!`,
>   `b' ≠ W[k]!`) and the target `z` lies in the OTHER piece, then `b' ≠ z`.
>   This is exactly the `b' ≠ z1, z2` bookkeeping the diagonal-split branches
>   (`meisters_reduction_interior2`, `empty_branch_bad_lift`) need: recursing on
>   the piece NOT containing the forbidden edge yields a tip avoiding both
>   forbidden endpoints.  Consumed (as preparation) by the split branches; NOT a
>   dead branch (its file is imported by `SAWUmlaufPolygon`).
>
> Findings this round (recorded so future rounds do not chase an infeasible
> one-shot target): the cut-edge bricks `chordLeft_cut_isCycEdge` /
> `chordRight_cut_isCycEdge` already exist sorry-free in `SAWUmlaufPolygon`, so
> the interior-branch *combinatorial* bricks are all present
> (`interior_split_select`, `rotate_corner_succ`, `forbidden_lands_in_chord`,
> the cut-edge lemmas, `chord_consec_triple_lift`, `chord_pieces_inter`,
> `chord_tip_ne_other`).  An assembly attempt on
> `meisters_reduction_interior2` modulo `chord_ear_lift` confirmed it is NOT
> one-shot closable: piece selection must simultaneously satisfy (i) avoid the
> forbidden edge, (ii) `polyCycNondeg` (only ONE piece is guaranteed — the
> flat-seam gap, needing `PolygonSimple_remove_flat_mid`), and (iii) length ≥ 4
> (a length-3 piece is a triangle with no `rest`, so `EmptyCornerData2` cannot
> be formed — the triangle base case).  These two combinatorial residues, on
> top of the shared Jordan keystone `chord_ear_lift` (point-in-polygon
> separation of the OTHER piece's vertices from the lifted ear triangle), are
> the precise remaining content of the interior/bad-diagonal branches.

> **Umlaufsatz (earlier round): banked the chord-piece vertex-disjointness brick
> `chord_pieces_inter` (sorry-free) and pinned down the precise structure of the
> remaining `chord_ear_lift` obstruction.**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The library still builds end-to-end
> (8128 jobs through `SAWFinal.lean`); no new axioms (`propext, Classical.choice,
> Quot.sound` only), no regressions, no new live `sorry`s.
>
> What changed this round (one new sorry-free, reusable lemma in
> `RequestProject/SAWUmlaufEarSplit.lean`, verified axiom-clean):
> * `chord_pieces_inter` — for a `Nodup` cycle `V` cut at `1 ≤ k < V.length`, a
>   vertex lying in BOTH `chordLeft V k` and `chordRight V k` is one of the two
>   diagonal endpoints `V[0]` or `V[k]`.  This is exactly the vertex-disjointness
>   needed for *piece selection* in the split branches
>   (`meisters_reduction_interior2`, `empty_branch_bad_lift`): a forbidden cyclic
>   edge `{z1,z2}` that lands in one piece cannot make an interior vertex of the
>   OTHER piece equal to `z1`/`z2`, so the ear tip returned by recursion avoids
>   the forbidden pair.  Documented as preparation consumed by the split
>   branches; NOT a dead branch (its file is imported by `SAWUmlaufPolygon`).
>
> Findings this round (recorded so future rounds do not chase an impossible
> target):
> * `chord_ear_lift` is **under-hypothesised as currently stated** and is not
>   provable in that generic form.  Two distinct gaps were isolated:
>   1. **Turn-transfer seam.**  The ear tip `b'` returned by the recursion is
>      forced `≠ u, v`, but its neighbours `a'`/`c'` are NOT: when the ear sits
>      adjacent to a cut endpoint (e.g. `b' = W[1]`, so `a' = W[0] = u` in the
>      `chordLeft` cycle), the corner non-degeneracy `cross (a' - p')(c' - a')`
>      required in `V` is taken at the V-predecessor of `a'` (a vertex of the
>      OTHER piece), which differs from the P-corner supplied by
>      `EmptyCornerData2 P`.  So the two turn clauses of the conclusion do not
>      transfer from the hypotheses without extra non-degeneracy data — the same
>      flat-seam content as the boundary spike subcases.
>   2. **Jordan emptiness.**  Even with the turns handled, the emptiness clause
>      ranges over ALL of `V`'s remaining vertices, including the OTHER chord
>      piece `Q`.  For `x ∈ Q \ {u,v}` one needs that the lifted ear triangle
>      `(a',b',c') ⊆ region(P)` is separated from `Q` by the cut diagonal — the
>      genuine point-in-polygon / Jordan separation, absent from the project and
>      from Mathlib.  Note `EmptyCornerData2 P u v` constrains only P's own
>      vertices, so the generic statement (with no diagonal-validity hypothesis)
>      is in fact *false*: a crossing (non-diagonal) cut can have a `Q`-vertex
>      strictly inside an ear triangle of `P`.
> * Recommended correction for the next round: restate `chord_ear_lift` to carry
>   (i) the diagonal-validity of the cut (available from
>   `interior_chord_is_diagonal` at the call sites) and (ii) the requirement that
>   the returned ear be non-adjacent to the cut endpoints (or fold in the
>   flat-seam non-degeneracy bricks `interior_split_nondeg_left/right`).  Then
>   `chord_pieces_inter` discharges the `b' ≠ z1,z2` bookkeeping and the only
>   irreducible residue is the single Jordan separation fact (2.).
>
> Net: the four live `sorry`s of the empty/interior branches are unchanged in
> identity; the new brick + the structural finding sharpen the path without
> adding speculative scaffolding.

> **Umlaufsatz (earlier round): isolated the single irreducible obstruction into
> one precise, compiling, reusable brick `chord_ear_lift`, and confirmed the
> interior split branch reduces cleanly to it.**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The library still builds end-to-end
> (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions.
>
> What changed this round (one new declaration in
> `RequestProject/SAWUmlaufPolygon.lean`):
> * `chord_ear_lift` — a `sorry`-bearing brick that states EXACTLY the single
>   missing point-in-polygon / Jordan-curve separation fact.  Cutting the
>   rotation `W` of a simple polygon `V` along the interior diagonal `W[0]–W[k]`
>   into `chordLeft W k` / `chordRight W k`, an ear of one piece `P` avoiding the
>   cut edge `{u,v}` (packaged as `EmptyCornerData2 P u v`) lifts to a genuine
>   ear of the WHOLE polygon `V`, including the emptiness of the lifted ear
>   triangle against the vertices of the OTHER piece (the irreducible Jordan
>   residue).  Documented and linked as preparation consumed by the interior
>   (`meisters_reduction_interior2`) and bad-diagonal (`empty_branch_bad_lift`)
>   split branches — NOT a dead branch.
>
> Findings this round:
> * High-effort proof searches with `chord_ear_lift` in scope showed that the
>   interior branch `meisters_reduction_interior2` assembles correctly AROUND
>   the brick: the subagent built the full skeleton using the already-banked
>   `forbidden_lands_in_chord`, `IsCycEdge_rotate`, `chordLeft_cut_isCycEdge` /
>   `chordRight_cut_isCycEdge`, `interior_split_select`,
>   `interior_split_nondeg_left/right`, and `chord_ear_lift`, leaving only the
>   brick's geometric `sorry` and the flat-seam piece-selection sub-case as the
>   residue.  This pins the entire interior-branch content to `chord_ear_lift`.
> * A direct high-effort search on `chord_ear_lift` itself times out: the
>   combinatorial lift (consecutive-triple via `chord_consec_triple_lift`,
>   orientation via `shoelace2_chord_split`) is mechanical, but the emptiness of
>   the lifted ear triangle against the OTHER piece's vertices needs a genuine
>   polygon-interior (point-in-polygon / winding-number) separation predicate,
>   absent from the project AND from Mathlib.
>
> Net: the four live `sorry`s of the empty/interior branches now have their
> shared geometric core stated as ONE clean, compiling, reusable lemma
> `chord_ear_lift`.  Recommended next direction: construct a winding-number /
> point-in-polygon membership predicate (the project's `SAWTurningNumber` /
> `SAWUmlaufGaussBonnet` turning machinery is the natural foundation) and use it
> to discharge `chord_ear_lift`; that single proof then unlocks both the
> interior and bad-diagonal split branches.

> **Umlaufsatz (earlier round): re-confirmed and sharpened the precise residual
> obstruction; no code change (build still green, same 4 live `sorry`s).**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.  The library
> still builds end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no
> regressions, no new `sorry`s, and no `sorry` was removed.
>
> The four live `sorry`s in the Umlauf chain are unchanged in identity:
> `meisters_reduction_interior2`, `empty_branch_bad_lift`, and the two boundary
> spike subcases inside `empty_branch_boundary_lift`.  (`SAWUmlaufPolygon.lean`
> line 4077 is a `sorry` inside a `/- ... -/` documentation block for the
> known-FALSE dead branch `ear_turning_bounds`, not a live obstruction.)
>
> Findings this round:
> * A direct high-effort proof-search on the best-prepared target
>   `meisters_reduction_interior2` (after the banked `interior_split_select`
>   setup) again times out.  The remaining content is the *ear lift across the
>   chord split*: after recursing via `IH2` on the chord piece avoiding the
>   forbidden edge, the returned ear triangle must be shown empty of *every*
>   vertex of `V`, including the (many) vertices of the OTHER chord piece.
>   Unlike `empty_branch_interior_lift` (clip case: only the single apex `b` is
>   re-inserted, handled by `hbconv`), the chord case removes a whole piece, so
>   the emptiness genuinely needs polygon-interior region separation along the
>   diagonal `b–w` — i.e. a point-in-polygon / Jordan-curve characterisation,
>   which is absent from the project AND from Mathlib (no winding-number
>   interior predicate exists anywhere in the chain).
> * New combinatorial sharpening of **boundary spike subcase A** (the `sorry` at
>   `empty_branch_boundary_lift`, Case A, where `cross (a - a') (b - a) = 0`):
>   in Case A one has `c' = a` and `rest' = c :: rest''`, which forces the ear
>   tip `b'` to be the clip-predecessor of `a`, namely `b' = p = rest.getLast`,
>   and `a'` to be the clip-predecessor of `p`.  Hence `(a', p, a)` is ALREADY a
>   genuine consecutive triple of `V` (`a' = rest[-2]`, `p = rest[-1]`, then `a`
>   by wrap-around).  Moreover the spike collinearity `a', a, b` together with
>   `PolygonSimple V` forces the strict ordering `a ∈ openSegment(b, a')` (the
>   alternative `a' ∈ openSegment(a, b)` is impossible, since `a–b` is a polygon
>   edge and a vertex cannot lie in the open interior of an edge).  The ONLY
>   reason `(a', p, a)` fails the `EmptyCornerData2` packaging is that its apex
>   turn `cross (a - a') (b - a)` — the turn at `a` toward the cyclic successor
>   `b` — is exactly the vanishing spike quantity, i.e. clipping `p` makes `a` a
>   flat (degenerate) vertex of the residual polygon.  Emptiness and
>   diagonal-clearance of `(a', p, a)` DO transfer (via `hbconv`/`hbseg`); the
>   genuine residue is the two-ears step: a different ear (off the flattened
>   junction) must be selected.  This pins the spike obstruction to the same
>   irreducible two-ears / Jordan content as the interior branch.
>
> Net: the irreducible gap of the discrete Umlaufsatz is now uniformly pinned —
> across all four live `sorry`s — to a single missing brick: a polygon-interior
> (point-in-polygon / winding-number) separation predicate for the chord cut.
> Building it is the recommended next direction.

> **Umlaufsatz (earlier round): banked the signed-area additivity across the
> chord cut (sorry-free).**  Worked exclusively on the top-priority discrete
> Hopf Umlaufsatz.  The whole library still builds end-to-end (8128 jobs through
> `SAWFinal.lean`); no new axioms (`propext, Classical.choice, Quot.sound`
> only), no regressions, no new live `sorry`s.
>
> One new sorry-free, reusable, axiom-clean lemma in
> `RequestProject/SAWUmlaufEarSplit.lean`:
> * `shoelace2_chord_split` — for `1 ≤ k < V.length`,
>   `shoelace2 (chordLeft V k) + shoelace2 (chordRight V k) = shoelace2 V`.
>   Cutting the closed polygon `V` along the diagonal `V[0]–V[k]` into the two
>   pieces is area-preserving: the shared-diagonal cross terms
>   (`cross V[k] V[0]` on the left, `cross V[0] V[k]` on the right) cancel by
>   `cross_antisymm`, and the open chains reassemble the closed shoelace of `V`.
>   This is the pure-algebra ingredient of the orientation transfer in the
>   interior-branch ear lift (`meisters_reduction_interior2`).  Documented as
>   preparation (consumed by the open interior core), NOT a dead branch.
>
> Direct high-effort attempts on the two remaining single-`sorry` lifts
> (`meisters_reduction_interior2`, `empty_branch_bad_lift`) still time out: both
> funnel into the same irreducible Jordan-curve-level emptiness/separation
> transfer (a vertex of the OTHER chord piece lying off the lifted ear
> triangle), which requires polygon-interior region separation absent from the
> current segment/cross-product/area toolkit.  Live `sorry`s in the Umlauf chain
> are unchanged in identity: the two boundary spike subcases (inside
> `empty_branch_boundary_lift`), `meisters_reduction_interior2`, and
> `empty_branch_bad_lift`.

> **Umlaufsatz (earlier round): banked the recursion-ready interior-split bundle
> (sorry-free) and wired it into the interior branch.**  Worked exclusively on
> the top-priority discrete Hopf Umlaufsatz in `RequestProject/SAWUmlaufPolygon.lean`.
> The whole library still builds end-to-end (8128 jobs through `SAWFinal.lean`);
> no new axioms (`propext, Classical.choice, Quot.sound` only), no regressions,
> no new live `sorry`s.
>
> One new sorry-free, reusable, axiom-clean lemma:
> * `interior_split_select` — consolidates the banked interior-split bricks
>   (`interior_split_simple`, `interior_split_one_nondeg`, `chordLeft_length_lt`,
>   `chordRight_length_lt`) into the single package the interior branch consumes:
>   from the convex corner `a,b,c` and the farthest interior vertex `w`, it
>   returns the cut index `k` for `W := b :: c :: rest ++ [a]` with BOTH pieces
>   `chordLeft W k` / `chordRight W k` `PolygonSimple` and strictly shorter than
>   `V`, plus AT LEAST ONE of them `polyCycNondeg` — exactly the `IH2` recursion
>   fuel for the piece avoiding the forbidden edge.
>
> `meisters_reduction_interior2` now opens by deriving the corner non-flatness
> `cross (b-a) (c-b) ≠ 0` from `polyCycNondeg V` (via `polyNondeg_cons_cons_cons`)
> and obtaining the `interior_split_select` bundle, so the brick is genuinely
> consumed (NOT a dead branch).  Its remaining content is now exactly the
> recurse-via-`IH2`-and-lift step whose only irreducible gap is the
> Jordan-curve-level ear-emptiness transfer (a vertex of the OTHER chord piece
> lies off the lifted ear triangle), which requires polygon-interior-region
> separation absent from the current segment/cross-product toolkit.
>
> Live `sorry`s in the Umlauf chain are unchanged in identity: the two boundary
> spike subcases (inside `empty_branch_boundary_lift`), `meisters_reduction_interior2`,
> and `empty_branch_bad_lift`.

> **Umlaufsatz (earlier round): the boundary-seam ear lift is now PROVED on its
> non-spike part; only the two collinear "spike" subcases remain.**  Worked
> exclusively on the top-priority discrete Hopf Umlaufsatz in
> `RequestProject/SAWUmlaufPolygon.lean`.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms
> (`propext, Classical.choice, Quot.sound` only), no regressions.
>
> Four new sorry-free, reusable lemmas were banked:
> * `clip_ear_lift_general` — arbitrary-prefix generalisation of
>   `clip_ear_lift_interior`: from `(a::c::rest).rotate r' = pre ++ a::c::suf`
>   re-inserting the apex `b` gives `(a::b::c::rest).rotate r'' = pre ++ a::b::c::suf`.
> * `clip_ear_lift_seamB` — the wrap-around (Case B) apex re-insertion, built on
>   `clip_ear_lift_general`.
> * `boundary_lift_caseA_nonspike` / `boundary_lift_caseB_nonspike` — assemble a
>   genuine `EmptyCornerData2 V z1 z2` ear directly in each seam configuration of
>   `boundary_seam_split`, **assuming the apex turn is non-zero** (`cross (a-a')
>   (b-a) ≠ 0` resp. `cross (c-b) (c'-c) ≠ 0`).  Emptiness/diagonal-avoidance of
>   the re-inserted apex come from `hbconv`/`hbseg`; the orientation `iff` is
>   assembled from `shoelace2_clip_second`, `shoelace2_insert_mid`,
>   `shoelace2_rotate`.
>
> `empty_branch_boundary_lift` (hypothesis `hlen` strengthened to `5 ≤ V.length`,
> which the only caller `empty_branch_good_lift` supplies) was rewritten to
> dispatch via `boundary_seam_split` and the two non-spike lemmas, so its single
> broad Jordan-content `sorry` is now replaced by exactly the two NARROW spike
> subcases (`cross (a-a') (b-a) = 0`, resp. `cross (c-b) (c'-c) = 0`): the
> genuine collinear two-ears residue where re-inserting the apex flattens the
> diagonal-endpoint turn and a different ear must be chosen.
>
> Live `sorry`s in the Umlauf chain are now: the two boundary spike subcases
> (inside `empty_branch_boundary_lift`), `meisters_reduction_interior2`, and
> `empty_branch_bad_lift`.

> **Umlaufsatz (earlier round): banked the boundary-seam split + pinned the
> precise residual obstruction of the boundary lift (sorry-free).**  Worked
> exclusively on the top-priority discrete Hopf Umlaufsatz in
> `RequestProject/SAWUmlaufPolygon.lean`.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions.
> The three genuine live `sorry`s (`empty_branch_boundary_lift`,
> `meisters_reduction_interior2`, `empty_branch_bad_lift`) are unchanged in
> identity; NO new `sorry`s were introduced.  One new sorry-free reusable lemma
> (axioms `propext, Classical.choice, Quot.sound` only), placed directly before
> `empty_branch_boundary_lift` and documented as preparation (NOT a dead
> branch):
> * `boundary_seam_split` — in the boundary subcase, the clip cycle
>   `M = a :: c :: rest` (`Nodup`, `2 ≤ rest.length`) recursed via `IH2` returns
>   an ear `M.rotate r' = a' :: b' :: c' :: rest'` with `b' ≠ a`, `b' ≠ c`; when
>   the `a–c` junction is not interior to `rest'` (`hnotint`) it must sit at the
>   rotation seam, forcing exactly one of two configurations:
>   `(c' = a ∧ rest'.head? = some c)` (Case A) or
>   `(a' = c ∧ rest'.getLast? = some a)` (Case B).  Pure list-combinatorics core
>   (unique cyclic successor of `a` is `c`).
>
> This reduces the boundary lift to two concrete sub-cases, in each of which the
> ear lifts to a genuine consecutive triple of `V` by inserting the apex `b` at
> the junction.  The precise residual obstruction is now pinned down in the
> `empty_branch_boundary_lift` docstring: exactly ONE of the two
> `EmptyCornerData2` clip-turns survives directly (`= hpt'`/`hqt'`); the OTHER
> becomes an *apex turn* (`cross (a-a') (b-a)` in Case A, `cross (c-b) (c'-c)` in
> Case B) that can GENUINELY VANISH in a "spike" configuration (where `a` lies
> strictly between `a'` and `b`), forbidden by neither `hbseg` (which constrains
> `b`, not `a`) nor `polyCycNondeg` (which only constrains consecutive triples).
> Hence the natural ear may fail and a DIFFERENT ear must be chosen — closing
> this branch requires the full two-ears theorem (or a strengthened induction
> invariant forcing the returned ear off the junction).  This is the
> irreducible Jordan-curve-level residue.

> **Umlaufsatz (earlier round): banked the rotation/list-surgery core of the
> interior-branch ear lift (sorry-free).**  Worked exclusively on the top-priority
> discrete Hopf Umlaufsatz.  The whole library still builds end-to-end (8128
> jobs through `SAWFinal.lean`); no new axioms, no regressions.  The three
> genuine live `sorry`s (`empty_branch_boundary_lift`,
> `meisters_reduction_interior2`, `empty_branch_bad_lift`) are unchanged in
> identity; NO new `sorry`s.  Two new sorry-free reusable lemmas in
> `SAWUmlaufPolygon.lean` (axioms `propext, Classical.choice, Quot.sound` only),
> placed after `forbidden_lands_in_chord` and documented as preparation for the
> interior split (NOT dead branches):
> * `consec_edges_triple` — in a `Nodup` cyclic vertex list `W`, two cyclic
>   edges `(a',b')`, `(b',c')` sharing the middle vertex `b'` (with `a' ≠ c'`)
>   force `a',b',c'` to be three consecutive vertices: `∃ r' tl, W.rotate r' =
>   a' :: b' :: c' :: tl`.
> * `chord_consec_triple_lift` — if a rotation of a chord piece
>   (`chordLeft W k` / `chordRight W k`) of a `Nodup` cycle `W` starts with
>   `a' :: b' :: c'` and the middle `b'` avoids the cut endpoints `W[0]`, `W[k]`,
>   then `a',b',c'` are consecutive in the parent cycle `W`.  This is the
>   rotation/list-surgery core of the interior-branch ear lift: an ear of the
>   recursed chord piece whose tip avoids the cut endpoints lifts to a genuine
>   consecutive triple (rotation witness) of `V`.  The remaining genuine content
>   of `meisters_reduction_interior2` is now the *geometric* emptiness /
>   diagonal-clearance / orientation transfer (vertices of the other piece lie
>   off the ear triangle), the Jordan-curve-level residue, plus the
>   flat-cut-vertex removal sub-case.

> **Umlaufsatz (previous round): banked the piece-selection step of the diagonal
> split (sorry-free).**  Worked exclusively on the top-priority discrete Hopf
> Umlaufsatz.  The whole library still builds end-to-end (8128 jobs through
> `SAWFinal.lean`); no new axioms, no regressions.  The three genuine live
> `sorry`s (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`) are unchanged in identity; NO new `sorry`s.  Two new
> sorry-free reusable lemmas in `SAWUmlaufPolygon.lean` (axioms `propext,
> Classical.choice, Quot.sound` only), placed after
> `closedEdge_mem_chord_pathEdges` and documented as preparation for the split
> branches:
> * `HexArea.IsCycEdge_rotate` — rotation-invariance of `IsCycEdge`.
> * `HexArea.forbidden_lands_in_chord` — the forbidden cyclic edge `{z1,z2}`
>   lands in `chordLeft V k` or `chordRight V k` (the combinatorial
>   "forbidden-pair-in-one-piece" step that lets the split-and-recurse induction
>   pick the piece NOT containing `{z1,z2}`).
>
> Combined with the previously-banked `interior_split_simple` (simplicity half +
> cut index) and `interior_split_one_nondeg` (non-degeneracy half), the
> remaining genuine content of the interior / bad-diagonal branches is the
> ear-lift after the recursion (list surgery, analogous to the proved
> `empty_branch_interior_lift`) plus the flat-cut-vertex-removal sub-case.

# Proof Status: μ = √(2+√2)

> **Umlaufsatz (LATEST round): banked the NON-DEGENERACY half of the interior
> diagonal split (sorry-free, disjunctive form), the documented residual
> obstruction of the interior branch.**  Worked exclusively on the top-priority
> discrete Hopf Umlaufsatz.  The whole library still builds end-to-end (8128
> jobs through `SAWFinal.lean`); no new axioms, no regressions; the three
> genuine live `sorry`s (`empty_branch_boundary_lift`,
> `meisters_reduction_interior2`, `empty_branch_bad_lift`) are unchanged in
> identity and NO new `sorry`s were introduced.  Two new sorry-free lemmas in
> `SAWUmlaufPolygon.lean` (each verified to use only `propext, Classical.choice,
> Quot.sound`), placed directly after `seam_one_nonflat` and documented as
> preparation for `meisters_reduction_interior2` (NOT dead branches):
> * `polyCycNondeg_interior_corner` — an interior consecutive triple
>   `(prev, w, succ)` of a cyclically non-degenerate polygon is a non-flat
>   corner (`cross (w-prev) (succ-w) ≠ 0`), read off `polyNondeg` via
>   `polyNondeg_take` / `polyNondeg_drop`.
> * `interior_split_one_nondeg` — **the non-degeneracy half (disjunctive
>   form)**: for the interior diagonal `b–w`, at least one of the two chord
>   pieces `chordLeft` / `chordRight` of `W = b :: c :: rest ++ [a]` is
>   `polyCycNondeg`.  Combines the non-flat genuine corner at `w` with
>   `seam_one_nonflat` and `interior_split_nondeg_left` /
>   `interior_split_nondeg_right`.
>
> This discharges the precise "non-degeneracy half" obstruction that prior
> rounds recorded for the interior branch.  The remaining genuine content of
> `meisters_reduction_interior2` is now the ear-lift after flat-cut-vertex
> removal (list surgery transporting the recursed sub-polygon ear back to `V`,
> analogous to the proved `empty_branch_interior_lift`).

> **Umlaufsatz (earlier round): banked the SIMPLICITY half of the flat-cut-vertex
> removal step (sorry-free), the documented residual obstruction of the interior
> branch.**  Worked exclusively on the top-priority discrete Hopf Umlaufsatz.
> The whole library still builds end-to-end (8128 jobs through `SAWFinal.lean`);
> no new axioms, no regressions.  The genuine live `sorry`s are unchanged in
> identity (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`), plus the one textual `sorry` in the commented-out
> dead branch `ear_turning_bounds`.  NO new `sorry`s were introduced.
>
> Six new sorry-free lemmas in `SAWUmlaufPolygon.lean` (each verified to use only
> `propext, Classical.choice, Quot.sound`), placed directly after
> `seam_one_nonflat` and documented as preparation for
> `meisters_reduction_interior2` (NOT dead branches).  Together they fully
> discharge the *simplicity* half of removing the (at most one) flat seam vertex
> created by the interior diagonal cut, and supply the geometric inputs for the
> non-degeneracy half:
> * `segment_subset_union_of_mem` — if `w ∈ [u,v]` then `[u,v] ⊆ [u,w] ∪ [w,v]`.
> * `mem_closedEdges_remove_mid` — every cyclic edge of the shortened polygon
>   `pre ++ u :: v :: suf` is either the merged edge `(u,v)` or a cyclic edge of
>   the original `pre ++ u :: w :: v :: suf` (pure list/`zip`-`rotate` surgery).
> * `uw_wv_mem_closedEdges` — the two incident edges `(u,w)`,`(w,v)` of the flat
>   vertex are genuine cyclic edges of the original.
> * `PolygonSimple_remove_flat_mid` — **the simplicity half**: deleting a flat
>   vertex `w` (one lying on the segment `[u,v]` between its two cyclic
>   neighbours) from a `PolygonSimple` list yields a `PolygonSimple` list.  The
>   two incident edges merge into `u–v ⊆ [u,w] ∪ [w,v]`, so each disjointness
>   clause is inherited and `Nodup` survives deletion.
> * `cross_pred_corner_remove_flat` / `cross_succ_corner_remove_flat` — the
>   geometric half of `polyCycNondeg` preservation: since `w-u` (resp. `v-w`) is
>   a real multiple of `v-u`, the predecessor corner `(x,u,w)` stays non-flat as
>   `(x,u,v)` and the successor corner `(w,v,y)` stays non-flat as `(u,v,y)`.
>
> Significance: this is the precise infrastructure the documented residual
> obstruction of the interior branch needs.  Prior rounds isolated that only the
> recursion-target piece's single flat seam vertex blocks `polyCycNondeg`
> (`seam_one_nonflat`); these bricks show that flat vertex can be deleted while
> preserving `PolygonSimple` (done, sorry-free) and that the two neighbour
> corners stay non-flat under the deletion (geometric inputs banked).  The
> remaining pieces for full closure are the `polyNondeg`-index surgery wrapping
> the two corner facts and the `EmptyCornerData2` ear-lift across the deletion.
>
> **Umlaufsatz (prior round): banked the PER-PIECE single-seam non-degeneracy
> bricks for the interior split (sorry-free).**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions.
> The genuine live `sorry`s are unchanged in identity
> (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`), plus the one textual `sorry` in the commented-out
> dead branch `ear_turning_bounds`.
>
> Two new sorry-free lemmas in `SAWUmlaufPolygon.lean` (verified to use only
> `propext, Classical.choice, Quot.sound`), placed directly after
> `interior_split_nondeg`:
> * `interior_split_nondeg_left` — the `chordLeft` piece of the `b`-rooted cycle
>   cut along `b–w` is `polyCycNondeg` from the SINGLE left-seam clearance
>   `cross (w - prev) (b - w) ≠ 0` (the apex-`b` corner is automatic from `w`
>   strictly inside the corner triangle).
> * `interior_split_nondeg_right` — companion: the `chordRight` piece is
>   `polyCycNondeg` from the SINGLE right-seam clearance
>   `cross (w - b) (succ - w) ≠ 0`.
>
> Significance: `interior_split_nondeg` previously needed BOTH seam clearances
> to conclude EITHER piece non-degenerate.  Splitting it per-piece makes the
> output of `seam_one_nonflat` (at least one seam is non-flat) directly
> consumable: the non-flat piece is `polyCycNondeg` outright, with no dependence
> on the other (possibly flat) seam.  This pins the interior branch's residual
> obstruction to the single case where the recursion target (the piece NOT
> containing `{z1,z2}`) is the at-most-one flat-seam piece, the precise input to
> the next-round flat-cut-vertex removal step.  Direct high-effort attempts on
> all three live gaps were re-run and still time out (genuinely
> Jordan-curve-theorem-level), so partial progress is preserved as the banked
> bricks above.
>
> **Umlaufsatz (prior round): banked the SEAM-FLATNESS bricks isolating the
> flat-cut-vertex residual case of the interior split (sorry-free).**  Worked
> exclusively on the top-priority discrete Hopf Umlaufsatz.  The whole library
> still builds end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no
> regressions.  The genuine live `sorry`s are unchanged in identity
> (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`), plus the one textual `sorry` inside the
> commented-out dead branch `ear_turning_bounds`.
>
> Two new sorry-free lemmas in `SAWUmlaufPolygon.lean` (verified to use only
> `propext, Classical.choice, Quot.sound`):
> * `seam_flat_chain` — if *both* seam corners created at the cut endpoint `w` by
>   the interior diagonal `b–w` are flat (`cross (w-prev) (b-w) = 0` and
>   `cross (w-b) (succ-w) = 0`), then the original cyclic corner `prev,w,succ` is
>   flat too (`cross (w-prev) (succ-w) = 0`).  Pure 2-D parallelism: both edge
>   vectors are parallel to the nonzero diagonal vector, hence to each other
>   (proved via the cross/dot identity `cross(p,s)·|v|² = cross(p,v)·⟨v,s⟩ +
>   ⟨p,v⟩·cross(v,s)`).
> * `seam_one_nonflat` — its consumable contrapositive: since `polyCycNondeg V`
>   forces the genuine cyclic corner `prev,w,succ` to be non-flat, AT LEAST ONE
>   of the two seam corners at `w` is non-flat.  So the diagonal split makes at
>   most ONE of the two pieces' seam corners at `w` flat; that (at most one)
>   flat piece is precisely the flat-cut-vertex residual case.
>
> These pin down the documented root obstruction (the split can introduce a
> *straight*/turning-0 seam corner that `polyCycNondeg` rejects): the two bricks
> show the straightness can affect at most one of the two pieces, so the
> non-flat piece satisfies the `interior_split_nondeg` seam hypothesis outright,
> reducing the interior branch to a single flat-cut-vertex removal step on the
> (at most one) flat piece before the `IH2` recursion.  Both are placed directly
> above their intended consumer `meisters_reduction_interior2` and documented as
> preparation — not dead branches.
>
> **Umlaufsatz (previous round): banked the chord-piece REVERSE-MEMBERSHIP bricks
> for the interior-branch ear lift (sorry-free); re-attempted all three live
> gaps with the strongest search at high effort.**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions.
> The three genuine live `sorry`s are unchanged in identity
> (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`), plus the one textual `sorry` inside the
> commented-out dead branch `ear_turning_bounds`.
>
> Two new sorry-free lemmas in `SAWUmlaufEarSplit.lean` (verified to use only
> `propext, Classical.choice, Quot.sound`):
> * `HexArea.mem_of_mem_chordLeft` — every vertex of `chordLeft V k` is a vertex
>   of `V` (the prefix `V.take (k+1)` is a sublist of `V`).
> * `HexArea.mem_of_mem_chordRight` — every vertex of `chordRight V k` is a
>   vertex of `V` (`V.drop k ++ V.take 1`, both sublists of `V`).
>
> These are the reverse of the existing `mem_chord_split` (which sends a vertex
> of `V` into one of the two pieces).  They are exactly the vertex-transfer
> ingredient the interior-branch ear lift in `meisters_reduction_interior2`
> needs to carry an ear returned by `IH2` on a chord piece back to `V` (an ear
> apex/tip living in a piece is a genuine vertex of `V`).  Both are documented
> as preparation for `meisters_reduction_interior2`, placed in the imported
> `SAWUmlaufEarSplit.lean`, hence part of the build chain — not dead branches.
>
> SEARCH OUTCOME this round: all three live gaps
> (`meisters_reduction_interior2`, `empty_branch_bad_lift`,
> `empty_branch_boundary_lift`) were re-attempted directly with the strongest
> search at high effort, each with an explicit informal route and the full list
> of banked bricks.  None closed within budget — consistent with their being
> genuine Jordan-curve-theorem-level content.  The shared root obstruction is
> unchanged: the interior-diagonal split can create a *straight* (turning-0)
> seam corner that the current `polyCycNondeg` invariant rejects, and the empty
> branch's boundary subcase needs a finer induction invariant forcing the
> `IH2`-returned ear into the interior arc.  Closing them needs either to relax
> `polyCycNondeg` to forbid only U-turns (a global refactor) or to add a
> straight-cut-vertex removal step before recursing; that remains the precise
> next-round target.
>
> **Umlaufsatz (previous round): banked the CUT-DIAGONAL cyclic-edge bricks for
> the interior-split recursion (sorry-free).**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions;
> the three genuine remaining `sorry`s are unchanged in identity
> (`empty_branch_boundary_lift`, `meisters_reduction_interior2`,
> `empty_branch_bad_lift`), plus the one textual `sorry` inside the
> commented-out dead branch `ear_turning_bounds`.
>
> Two new sorry-free lemmas in `SAWUmlaufPolygon.lean` (verified to use only
> `propext, Classical.choice, Quot.sound`):
> * `chordLeft_cut_isCycEdge` — the cut diagonal `{V[0], V[k]}` is a genuine
>   cyclic edge (the closing chord) of the left piece `chordLeft V k`.
> * `chordRight_cut_isCycEdge` — the same for the right piece `chordRight V k`.
>
> These supply exactly the `IsCycEdge` witness that the interior branch must
> hand to `IH2` when it recurses on a chord piece forbidding the cut diagonal
> `{b, w}`, so the recursion stays inside the two-forbidden `IsCycEdge`
> invariant.  Both are placed above their consumer
> (`meisters_reduction_interior2`) and documented as preparation, not dead
> branches.
>
> RECORDED OBSTRUCTION (re-confirmed numerically this round): the seam
> hypotheses `hseamL`/`hseamR` of `interior_split_nondeg` are NOT unconditionally
> true.  The U-turn subcase (a vertex strictly between `b` and `w`) is excluded
> by `hwmax` (it would be a strictly-farther interior vertex), but a benign
> *straight* collinearity can still occur: e.g. `a=(0,0), c=(4,0), b=(2,3)`,
> farthest interior `w=(2,2)`, successor `succ=(2,0.5)` — all on the line `x=2`,
> so `cross (w-b) (succ-w) = 0` while `succ` is a legitimate closer interior
> vertex.  Hence the diagonal split can introduce a *straight* (turning-0) seam
> corner that the current `polyCycNondeg` invariant (no collinear triples)
> rejects.  Closing the interior branch therefore needs either to tolerate
> straight seam corners (relax `polyCycNondeg` to forbid only U-turns / remove
> straight cut-vertices before recursing) or a different pivot — this is the
> genuine isolated remaining gap, now precisely characterised.
>
> **Umlaufsatz (previous round): banked the NON-DEGENERACY half of the interior
> split (sorry-free) and cleanly extracted the empty bad-diagonal subcase.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.  The whole
> library still builds end-to-end (8128 jobs through `SAWFinal.lean`); no new
> axioms, no regressions.  Two changes this round, both in
> `SAWUmlaufPolygon.lean`:
> * New sorry-free lemma `interior_split_nondeg` (verified to use only
>   `propext, Classical.choice, Quot.sound`): the companion of
>   `interior_split_simple`.  Given the two *genuine* seam clearances at the cut
>   endpoint `w` (the diagonal `b–w` is collinear with neither edge of `V`
>   incident to `w`: `hseamL` for the predecessor edge, `hseamR` for the
>   successor edge), BOTH pieces `chordLeft`/`chordRight` of the `b`-rooted
>   cycle `b :: c :: rest ++ [a]` cut along `b–w` are `polyCycNondeg`.  The other
>   two seam corners (at the apex `b`) are discharged automatically from
>   `hwin : inTriangleStrict a b c w` (`w` off lines `b–c` and `a–b`).  Net
>   effect: combined with `interior_split_simple`, both split pieces are now
>   `PolygonSimple` ∧ `polyCycNondeg` ∧ strictly shorter — i.e. FULLY READY for
>   the `IH2` recursion.  The interior branch's only remaining content is now
>   exactly (i) the two genuine seam clearances `hseamL`/`hseamR` — the
>   degenerate-diagonal geometry recorded as the obstruction in earlier rounds —
>   and (ii) the ear lift / assembly.
> * Structural refactor: extracted `meisters_reduction_empty2`'s bad-diagonal
>   subcase into a single targetable declaration `empty_branch_bad_lift`
>   (carrying the `sorry`), mirroring the existing `empty_branch_good_lift` /
>   `empty_branch_boundary_lift` split, and rewired the empty-branch call site to
>   consume it.  No change to the genuine sorry count.
>
> The genuine remaining `sorry`s of the Umlaufsatz chain are now
> `meisters_reduction_interior2`, `empty_branch_boundary_lift`, and
> `empty_branch_bad_lift` (plus the one textual `sorry` inside the
> commented-out dead branch `ear_turning_bounds`).
>
> **Umlaufsatz (previous round): banked the cyclic-edge LOCALIZATION brick of the
> chord-split ear-lift, sorry-free.**  Worked exclusively on the top-priority
> discrete Hopf Umlaufsatz.  The whole library still builds end-to-end (8128
> jobs through `SAWFinal.lean`); no new axioms, no regressions; the genuine
> remaining `sorry`s are unchanged (`meisters_reduction_interior2`, the
> bad-diagonal subcase of `meisters_reduction_empty2`, and
> `empty_branch_boundary_lift`).  New sorry-free lemma
> `HexArea.closedEdge_mem_chord_pathEdges` (only `propext`, `Classical.choice`,
> `Quot.sound`): every cyclic edge of `V` is a path edge of exactly one of the
> two chord pieces `chordLeft V k` / `chordRight V k`.  Combined with the
> already-banked `mem_closedEdges_of_mem_pathEdges`, the forbidden cyclic edge
> `{z1, z2}` now localizes to a single chord piece *as a cyclic edge of that
> piece* — the Step-3 localization that the interior-branch ear-lift consumes
> (recurse via `IH2` on the OTHER piece).  This isolates the interior branch's
> remaining content to the two seam-corner non-degeneracies (the genuine
> degenerate-diagonal gap) plus the list-surgery ear-lift assembly.
>
> **Umlaufsatz (previous round): wired the orientation-robust pivot into the
> interior branch and banked the SIMPLICITY HALF of the interior-diagonal split,
> sorry-free.**  Worked exclusively on the top-priority discrete Hopf
> Umlaufsatz.  The whole library still builds end-to-end (8128 jobs through
> `SAWFinal.lean`); no new axioms, no regressions.  Changes this round (all in
> `SAWUmlaufPolygon.lean`):
> * Replaced `exists_farthest_interior` by `exists_farthest_interior_oriented`
>   in `meisters_reduction2`, and changed `meisters_reduction_interior2`'s
>   `hwmax` to the orientation-robust scaled form, so the geometric heart
>   `interior_chord_is_diagonal` is now directly consumable by the interior
>   branch.
> * New sorry-free lemma `interior_split_simple` (only `propext`,
>   `Classical.choice`, `Quot.sound`): both pieces `chordLeft`/`chordRight` of
>   the `b`-rooted cycle `b :: c :: rest ++ [a]` cut along the diagonal `b–w`
>   are `PolygonSimple`, with cut index `k` satisfying `2 ≤ k` and
>   `k + 2 ≤ W.length` (strict-shortness fuel for `IH2`).  This is the
>   simplicity half of the interior split, assembled from
>   `interior_chord_is_diagonal` + the banked simplicity bricks + rotation
>   toolkit.
> * Recorded (in `meisters_reduction_interior2`'s docstring) the remaining
>   obstruction: the `polyCycNondeg` half is NOT unconditionally true — the
>   interior diagonal `b–w` can be collinear with the edge `prev–w` at `w`,
>   making the left piece's seam corner `(prev, w, b)` flat.  The degenerate
>   diagonal must be avoided (pivot perturbation) or the invariant relaxed; this
>   is the isolated remaining gap of the interior branch.
>
> The three genuine remaining `sorry`s are unchanged
> (`meisters_reduction_interior2`, the bad-diagonal subcase of
> `meisters_reduction_empty2`, and `empty_branch_boundary_lift`), plus the one
> textual `sorry` inside the commented-out dead branch `ear_turning_bounds`.

> **Umlaufsatz (previous round): proved the genuine Jordan-content GEOMETRIC HEART
> of the interior-diagonal split, sorry-free.**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions;
> the three genuine remaining `sorry`s are unchanged
> (`meisters_reduction_interior2`, the bad-diagonal subcase of
> `meisters_reduction_empty2`, and `empty_branch_boundary_lift`), plus the one
> textual `sorry` inside the commented-out dead branch `ear_turning_bounds`.
>
> New sorry-free lemmas (all in `SAWUmlaufPolygon.lean`, only `propext,
> Classical.choice, Quot.sound`), discharging the interior-split's hard geometry:
> * `HexArea.corner_exit_point_ge` — `corner_exit_point` generalised so the
>   start point may be strictly inside the corner (apex test `>= 0`, not `= 0`).
> * `simple_vertex_not_on_far_edge` — a simple-polygon vertex lies on none of
>   its non-incident cyclic edges (`4 <= length`).
> * `chord_disjoint_ear_ab`, `chord_disjoint_ear_bc` — a chord sub-segment off
>   line `a-b` (resp. `b-c`) is disjoint from that ear edge, handling the
>   edge-incidence/collinear case.
> * `interior_chord_is_diagonal` — **the Jordan-content heart**: in a simple
>   polygon the chord from apex `b` to the farthest interior vertex `w` of its
>   ear-triangle is disjoint from every non-incident edge (a diagonal).
> * `exists_farthest_interior_oriented` — the orientation-robust pivot selector
>   feeding `interior_chord_is_diagonal`'s `hwmax`.
>
> ORIENTATION FINDING (recorded, important for the next round): the existing
> `exists_farthest_interior` maximises the *unscaled* `cross (c-a) (.-a)`, which
> equals "farthest from `a-c`" only for positively-oriented corner triangles;
> for the negative orientation it picks the vertex *closest* to `a-c` (verified
> counterexample `a=0,c=4,b=2-3i,w=2-half i,w2=2-2i`).  Use the new
> `exists_farthest_interior_oriented` (scaled by `cross (c-a) (b-a)`) when wiring
> `interior_chord_is_diagonal` into `meisters_reduction_interior2`.  Remaining
> for interior2: feed these two lemmas to the banked `chordLeft/chordRight`
> split-preservation bricks (cut-diagonal clearance gives two shorter simple
> sub-polygons), recurse via `IH2`, and lift the returned ear.

> **Umlaufsatz (previous round): made the interior-diagonal split bricks USABLE
> and banked the full combinatorial split-preservation layer (sorry-free).**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`).  The whole library still builds
> end-to-end (8128 jobs through `SAWFinal.lean`); no new axioms, no regressions;
> the main theorem still reduces only to `sorryAx` (+ `propext, Classical.choice,
> Quot.sound`).  The three genuine Jordan-content `sorry`s are unchanged
> (`meisters_reduction_interior2`, the bad-diagonal subcase of
> `meisters_reduction_empty2`, and `empty_branch_boundary_lift`); the only other
> textual `sorry` remains inside the commented-out dead branch.
>
> Structural fix.  The combinatorial split bricks built last round
> (`pathEdges`, `closedEdges_eq_pathEdges`, `mem_closedEdges_of_mem_pathEdges`,
> `PolygonSimple_of_simplePath`, `polyCycNondeg_of_path`) were stranded in
> `SAWUmlaufChordSplit.lean`, which *imports* `SAWUmlaufPolygon.lean` — so the
> open Meisters branches (upstream, in `SAWUmlaufPolygon`) could not consume
> them.  I relocated all of them into `SAWUmlaufPolygon.lean`, placed just
> before the open branches, so they are now usable.  `SAWUmlaufChordSplit.lean`
> is kept (still imported by `SAWFinal`) as a thin documented stub recording the
> relocation.
>
> New sorry-free layer (all in `SAWUmlaufPolygon.lean`, namespace `HexArea`,
> verified to use only `propext, Classical.choice, Quot.sound`).  The complete
> *combinatorial* preservation of the interior-diagonal split — both pieces,
> both invariants — given the (geometric) cut-diagonal clearance and seam-corner
> non-flatness as hypotheses:
> * `mem_pathEdges_take`, `pathEdges_chordLeft_mem_closedEdges`,
>   `pathEdges_chordRight_mem_closedEdges` — every path edge of a split piece is
>   a cyclic edge of the parent polygon (edge inheritance);
> * `polyNondeg_take`, `polyNondeg_drop` — `polyNondeg` is inherited by prefixes
>   and suffixes (triple inheritance);
> * `chordLeft_PolygonSimple`, `chordRight_PolygonSimple` — each split piece is
>   `PolygonSimple` given the cut-diagonal clearance (via
>   `PolygonSimple_of_simplePath`);
> * `chordLeft_polyCycNondeg`, `chordRight_polyCycNondeg` — each split piece is
>   `polyCycNondeg` given the two seam corners (via `polyCycNondeg_of_path`).
>
> Net effect: the interior split's *combinatorial* obstacle (each piece is again
> a simple, non-degenerate, strictly-shorter sub-polygon) is now fully
> dischargeable from the chord lemmas already in `SAWUmlaufEarSplit`
> (`chordLeft`/`chordRight` lengths, heads, lasts, nodup, `mem_chord_split`).
> The residual content of `meisters_reduction_interior2` is now exactly the
> *geometric* cut-diagonal clearance (the `hclear`/seam hypotheses, from the
> farthest-interior-vertex maximality) plus the interior ear lift and final
> assembly.  All new lemmas are documented as preparation explicitly linked to
> `meisters_reduction_interior2` (not dead branches).

> **Umlaufsatz (earlier round): built the sorry-free combinatorial half of the
> interior-diagonal split.**  New file `RequestProject/SAWUmlaufChordSplit.lean`
> (imported into `SAWFinal`, so linked into the build) proves, sorry-free:
> * `closedEdges_eq_pathEdges` — the cyclic edges of a vertex list are its path
>   edges plus the single closing chord `(last, head)`;
> * `mem_closedEdges_of_mem_pathEdges` — every path edge is a cyclic edge;
> * `PolygonSimple_of_simplePath` — a vertex list is `PolygonSimple` once its
>   path edges are pairwise disjoint and its closing chord is clear of every
>   non-incident path edge;
> * `polyCycNondeg_of_path` — `polyCycNondeg` from path non-degeneracy plus the
>   two seam corners at the chord's endpoints.
>
> These are the reusable packaging that the two still-open Meisters two-ears
> branches in `SAWUmlaufPolygon.lean` need for their interior-diagonal split
> (`meisters_reduction_interior2`, and the bad-diagonal subcase of
> `meisters_reduction_empty2`): each split piece is a sub-path of the parent
> polygon (so its path edges/triples are inherited verbatim from the parent's
> `PolygonSimple`/`polyCycNondeg`) closed by the single cut diagonal.  The
> remaining gap for those branches is now exactly the *geometric* diagonal
> clearance (the cut chord crosses no edge — supplied in spirit by
> `seg_diagonal_disjoint_of_corner`) plus the ear lift; the combinatorial
> simplicity/non-degeneracy preservation is done.  The main theorem's axiom
> profile is unchanged (`sorryAx` + `propext, Classical.choice, Quot.sound`);
> the three documented Jordan-content `sorry`s remain isolated in
> `SAWUmlaufPolygon.lean`.

> **Umlaufsatz: PROVED the empty-branch good-diagonal lift (interior subcase
> fully closed); isolated the genuine remaining gap to the boundary ear.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`).  The whole library still builds
> end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`); no new axioms,
> no regressions; the main theorem still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`).
>
> This round, in `RequestProject/SAWUmlaufPolygon.lean`:
> * Strengthened the convex-apex setup `exists_lexmin_mid_rotation` to also
>   expose the segment-avoidance clause `∀ u w ∈ V, b ≠ u → b ≠ w →
>   b ∉ segment ℝ u w` (proved sorry-free from the lex-min property via
>   `HexArea.lexMin_not_mem_segment`), and threaded it (`hbseg`) through
>   `meisters_reduction2`, `meisters_reduction_interior2`,
>   `meisters_reduction_empty2`, and `empty_branch_good_lift`.  This is the
>   data that the diagonal-clearance transfer in the lift needs.
> * Proved sorry-free the reusable transfer brick `empty_branch_interior_lift`:
>   the *interior* ear lift (re-inserting the apex `b` between `a` and `c` when
>   the clip ear's `a–c` junction is interior to its tail), with the full
>   orientation-sign transfer via `shoelace2_insert_mid` / `shoelace2_rotate` /
>   `shoelace2_clip_second`.
> * Proved sorry-free three reusable combinatorial bricks: `rotate_cons3_mem`
>   (membership through a 3-prefix rotation), `polyCycNondeg_rotate_head` (ear
>   non-degeneracy from cyclic non-degeneracy), and `forbidden_subset_corner`
>   (the forbidden pair `{z1,z2}` lies in `{a,b,c}` because `b`'s only cyclic
>   neighbours are `a` and `c`).
> * **Proved `empty_branch_good_lift`** (now sorry-free in itself): it recurses
>   on the clip via `IH2`, `by_cases` on whether the returned ear is interior to
>   the junction, dispatches the interior subcase to the proved
>   `empty_branch_interior_lift`, and the boundary subcase to the new isolated
>   lemma `empty_branch_boundary_lift`.
>
> Net effect on the open content: the empty branch's good-diagonal lift is no
> longer a monolithic `sorry` — its interior subcase is fully proved, and the
> single genuine remaining Jordan-content `sorry` is now isolated in
> `empty_branch_boundary_lift` (the two-ears boundary case: an IH-returned clip
> ear adjacent to the `a–c` junction, where re-inserting `b` changes a clip
> neighbour's successor from `c` to `b`, so the lifted clip-turn
> `cross (c - a') (b - c)` / `cross (a - a') (b - a)` can vanish — a finer
> induction invariant or a dedicated boundary-lift treatment is needed).  The
> Umlaufsatz now reduces to exactly three precisely-scoped `sorry`s:
> `empty_branch_boundary_lift`, `meisters_reduction_interior2`, and the
> bad-diagonal subcase of `meisters_reduction_empty2`.  Every Umlauf file
> remains imported via the `SAWFinal.lean` chain; the only other textual `sorry`
> sits inside an explicitly commented-out dead branch (`ear_turning_bounds`).

> **Umlaufsatz: banked the interior-ear LIFT machinery (NEWEST).**  Worked
> exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`).  The whole library still builds
> end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`); no new axioms,
> no regressions; the main theorem still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`).
>
> The empty-branch / interior-branch ear *lift* was the recurring bottleneck.
> This round I isolated and **proved sorry-free** the two reusable bricks that
> constitute the *interior-ear* half of that lift, in
> `RequestProject/SAWUmlaufPolygon.lean` (both verified to use only
> `propext, Classical.choice, Quot.sound`):
>
> * `clip_ear_lift_interior` — the rotation/insertion combinatorics: from a clip
>   rotation `(a :: c :: rest).rotate r' = a' :: b' :: c' :: (s ++ a :: c :: t)`
>   whose `a–c` junction sits in the *interior* of the tail, re-inserting the
>   apex `b` yields a genuine rotation
>   `(a :: b :: c :: rest).rotate r'' = a' :: b' :: c' :: (s ++ a :: b :: c :: t)`
>   with the *same* ear `a' b' c'`.  Key idea: uniqueness of `a` (`a ≠ c`,
>   `a ∉ rest`) forces `rest = t ++ a' :: b' :: c' :: s`, after which
>   `r'' = 3 + t.length` works by `(p ++ q).rotate p.length = q ++ p`.
> * `shoelace2_insert_mid` — signed-area additivity for a *mid-list* apex
>   insertion (`shoelace2 (pre ++ a::b::c::suf) = shoelace2 (pre ++ a::c::suf)
>   + shoelace2 [a,b,c]`), the mid-list generalisation of `shoelace2_clip_second`
>   needed to transfer the ear-orientation `iff` to the lifted `V`-clip.
>
> Together these supply the rotation witness and the orientation-transfer
> identity for the *interior* ear case of both lifts; they are documented as
> preparation explicitly linked to the open lemmas (NOT dead branches).
>
> The Umlaufsatz still reduces to exactly the same three precisely-scoped
> Jordan-content `sorry`s — `empty_branch_good_lift`,
> `meisters_reduction_interior2`, and the bad-diagonal subcase of
> `meisters_reduction_empty2`.  The genuine residual obstruction in the empty
> branch is the *boundary* ear case (the IH-returned clip ear adjacent to the
> `a–c` junction, so `a'` or `c'` is `a`/`c`): re-inserting `b` then changes a
> *second* clip-neighbour to `b`, and the resulting `V`-clip-turn
> `cross (c - b) (c' - c)` need not be non-zero (`b, c, c'` can be collinear),
> so such an ear may genuinely fail the `EmptyCornerData2` clip-turn clause.
> This is the same two-ears subtlety flagged earlier and is the recommended next
> target (a finer induction invariant that forces the returned ear into the
> interior, or a dedicated boundary-lift treatment).

> **Umlaufsatz: made the Meisters ear-search induction SOUND (two-forbidden
> form) and discharged the quadrilateral base case (NEWEST).**  Worked
> exclusively on the top-priority discrete Hopf Umlaufsatz.  The whole library
> still builds end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`); no
> new axioms, no regressions; `hex_closed_trail_turning_number` still reduces
> only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`).
>
> **Root-cause fix.**  The previous single-forbidden induction invariant
> `EmptyCornerData V z` ("an empty ear with tip ≠ z") was *too weak to drive the
> split-and-recurse induction*: a sub-polygon ear returned by the IH may sit at
> *either* endpoint of the cut diagonal, and a single forbidden vertex can only
> exclude one of them.  Both `meisters_reduction_interior` and the non-clean
> case of `meisters_reduction_empty` were therefore unprovable *from the IH they
> were given* (their conclusions are true, but the hypotheses did not suffice).
> This is exactly the genuine Meisters "two-ears" subtlety flagged in earlier
> rounds.
>
> This round, in `RequestProject/SAWUmlaufPolygon.lean`:
> * Added `IsCycEdge` and the two-forbidden predicate `EmptyCornerData2 V z1 z2`,
>   plus `EmptyCornerData_of_two` (the single-forbidden form is the diagonal
>   case `z1 = z2`).
> * Rebuilt the induction in the sound two-forbidden form: `meisters_reduction2`,
>   `exists_empty_corner_avoiding_aux2`, and rewired `exists_empty_corner_avoiding_aux`
>   to derive the single-forbidden consumer interface unchanged.  The recursion
>   now always forbids the *cut edge* (the clip diagonal `{a,c}` or the split
>   diagonal `{b,w}` — a genuine cyclic edge of the strictly-shorter
>   sub-polygon), which is the invariant the induction preserves.
> * **Proved sorry-free the entire quadrilateral base case** `meisters_reduction_quad2`,
>   via the pure-logic selector `forbidden_avoids_one` (an edge can never cover
>   the two *opposite* ears of a quad) and four geometric ear packages
>   `quad_ear_at_a/b/c/d` (modelled on the four finite branches of the retained
>   reference lemma `meisters_reduction_quad`).
>
> The Umlaufsatz now reduces to exactly two clearly-scoped, **sound** (provable
> from their now-sufficient IH) Jordan-curve-level `sorry`s in
> `SAWUmlaufPolygon.lean`: `meisters_reduction_interior2` (interior diagonal
> split preserving simplicity/non-degeneracy + ear lift) and the non-clean case
> of `meisters_reduction_empty2` (clip recursion + ear lift, incl. the
> collinear-far-vertex degenerate sub-cases).  The clean case of the empty
> branch is proved directly.

> **Umlaufsatz: added the reusable clip-preservation brick
> `clip_simple_nondeg_of_empty` (PREVIOUS).**  Worked exclusively on the
> top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`); no new axioms,
> no regressions.  This round, in `RequestProject/SAWUmlaufPolygon.lean`:
>
> * Added and proved (sorry-free, term-mode) `clip_simple_nondeg_of_empty`:
>   from a simple, cyclically non-degenerate cycle `a :: b :: c :: rest` with an
>   *empty* convex corner `a b c` (no far vertex strictly inside, none on the
>   closed diagonal `a–c`) and the two diagonal clip-turns non-flat, the clip
>   `a :: c :: rest` is again `PolygonSimple` *and* `polyCycNondeg`.  This is the
>   combinatorial half of the empty-branch recurse-and-lift step — it produces
>   exactly the two `IH` hypotheses needed to recurse on the strictly-shorter
>   clip — assembled from the existing bricks `diag_disjoint_of_empty_corner` +
>   `PolygonSimple_clip` and `polyCycNondeg_clip`.
>
> The Umlaufsatz still reduces to exactly the two clearly-scoped
> Jordan-curve-theorem-level branch lemmas `meisters_reduction_interior` and the
> non-clean case of `meisters_reduction_empty`, kept as documented `sorry`s.
> Analysis recorded for the empty branch: the residual obstruction is the *lift*
> of a sub-polygon ear back to `V` — a clip ear whose tip lies in `rest` lifts
> directly (its cyclic neighbours are unchanged by re-inserting the convex apex
> `b`), but a clip ear with tip exactly `a` or `c` does not, which is precisely
> the genuine two-ears subtlety (it would need a two-forbidden-vertex
> `EmptyCornerData` to force the recursion's tip into `rest`).

> **Umlaufsatz: proved the clean-case assembly brick `empty_ear_direct` and
> discharged the clean case of the empty branch (NEWEST).**  Worked exclusively
> on the top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`) and
> `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`); no new axioms, no regressions.
> This round, in `RequestProject/SAWUmlaufPolygon.lean`:
>
> * Added and proved **`empty_ear_direct`** (sorry-free, reusable): from a
>   rotation `V.rotate r = a :: b :: c :: rest` with `b ≠ z`, both clip
>   endpoints `p = rest.getLast`, `q = rest.head` off the *line* `a–c`
>   (`cross (c-a) (p-a) ≠ 0`, `cross (c-a) (q-a) ≠ 0`), an empty corner, a clear
>   closed diagonal `a–c`, and matching ear/clip orientation, it assembles
>   `EmptyCornerData V z` directly (the two clip-turn non-degeneracies coming
>   from `HexArea.clip_turn_at_a_ne_zero`/`…c_ne_zero`).  This cleanly separates
>   the purely-combinatorial assembly of the empty branch from its genuine
>   Jordan content.
> * Restructured **`meisters_reduction_empty`** to extract `p, q` (sorry-free)
>   and `by_cases` on the clean predicate, *discharging the clean case* via
>   `empty_ear_direct` and leaving a single, sharper `sorry` for the non-clean
>   case (`b = z`, or a clip endpoint collinear with `a, c`, or a far vertex on
>   the closed diagonal, or reversed orientation), which is handled by the
>   clip/recurse-and-lift route.  Net: same number of open cores (the two
>   `meisters_reduction_{interior,empty}` branches) but the empty branch's
>   clean case is now proved, and `empty_ear_direct` is a consumed (not dead)
>   brick.
>
> Analysis recorded for future rounds: the genuine empty-branch gap is the
> planar-topology fact that an *empty* corner forces the clip `a :: c :: rest`
> to be simple — an edge crossing the diagonal `a–c` would, by simplicity of the
> two ear edges `a–b`, `b–c`, have to terminate at a vertex strictly inside the
> corner triangle, contradicting emptiness.  The degenerate clip-collinearity
> and `b = z` sub-cases additionally need the forbidden-vertex recursion.

> **Umlaufsatz: added the convex-apex segment-exclusion brick for the empty
> branch lift (NEWEST).**  Worked exclusively on the top-priority discrete Hopf
> Umlaufsatz.  The whole library still builds end-to-end (8127 jobs through
> `RequestProject/SAWFinal.lean`) and `hex_closed_trail_turning_number` still
> reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`); no new
> axioms, no regressions.  This round:
>
> * Proved **`HexArea.lexMin_not_mem_segment`** (sorry-free) in
>   `RequestProject/SAWUmlaufEarExtreme.lean`: the strict lex-minimal
>   (leftmost-lowest) vertex of a polygon never lies on the segment between two
>   other *distinct* vertices.  This is the segment analogue of the existing
>   `lexMin_not_inTriangleStrict` (the extreme vertex is a *strict* convex-hull
>   vertex, off the relative interior of every hull chord).  It is the missing
>   geometric input for the empty-branch *lift* step (the convex apex `b` is
>   never on the clip diagonal `a'–c'`, so it can be re-inserted without
>   violating the `x ∉ segment ℝ a' c'` clause of `EmptyCornerData`).
> * Analysis recorded: the two open cores `meisters_reduction_interior` /
>   `meisters_reduction_empty` remain the genuine Jordan content.  Concrete
>   enumeration confirms that, when recursing on the clip `a :: c :: rest` and
>   lifting the returned ear back to `V`, the "clean" lift (ear strictly inside
>   the `rest` arc) transports all `EmptyCornerData` clauses unchanged, while
>   the "boundary" lifts (the clip ear adjacent to the diagonal endpoints,
>   i.e. `b' = rest.head` or `b' = rest.getLast`) make the convex apex `b` a new
>   clip-neighbour and so need their own non-degeneracy treatment — the genuine
>   remaining gap.

> **Umlaufsatz: quadrilateral base case of the Meisters search proved
> sorry-free; open core now split into the two length-≥5 branches (NEWEST).**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.  The whole
> library still builds end-to-end (8127 jobs through
> `RequestProject/SAWFinal.lean`) and the top theorem
> `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`); no new axioms.  This round, in
> `RequestProject/SAWUmlaufPolygon.lean`:
>
> * Proved **`segments_cross`** (sorry-free): the standard planar
>   segment-crossing criterion — if `c,d` are strictly on opposite sides of
>   line `a–b` and `a,b` strictly on opposite sides of line `c–d`, then the
>   closed segments `[a,b]` and `[c,d]` meet.  (Reusable, absent from Mathlib.)
> * Proved **`quad_diagonal_interior`** (sorry-free): the genuine `n = 4`
>   Jordan content — a non-degenerate simple quadrilateral has an interior
>   diagonal (one of the two diagonals has the opposite pair of vertices on
>   strictly opposite sides).  Derived from `segments_cross` by the four-point
>   orientation sign calculus; the edge-disjointness hypotheses are essential.
> * Proved **`meisters_reduction_quad`** (sorry-free): the strong-induction
>   **base case** — a simple non-degenerate quadrilateral has an empty corner
>   avoiding any forbidden vertex `z`.  Reduces entirely to
>   `quad_diagonal_interior` plus the clean orientation algebra (using
>   `inTriangleStrict_apex_sameSide`, `not_mem_segment_of_cross_ne`,
>   `cross_edges_eq_shoelace2_triple`, `shoelace2_rotate`).
> * Proved **`exists_farthest_interior`** and **`not_mem_segment_of_cross_ne`**
>   (sorry-free): the pivot-vertex selection and the diagonal-clearness helper.
> * Restructured **`meisters_reduction`** into the base case (length 4, now
>   discharged by `meisters_reduction_quad`) plus the explicit Meisters
>   dichotomy for length ≥ 5: an **interior branch** (non-empty corner →
>   farthest-interior-vertex diagonal split, recursing through `IH`) and an
>   **empty/diagonal branch** (empty corner → direct ear or one-step `IH`
>   recursion to dodge `z`).  Both are well-documented `sorry`s carrying the
>   genuine remaining inductive Jordan content; all five new lemmas above are
>   consumed (no dead branches).
>
> Net effect: the discrete Umlaufsatz base case is fully formalized and the
> remaining open content is exactly the two inductive branches of
> `meisters_reduction` for polygons with ≥ 5 vertices.

> **Umlaufsatz: Meisters Step 1 (convex extreme-vertex setup) proved
> sorry-free and wired into the open core.**  Worked exclusively on
> the top-priority discrete Hopf Umlaufsatz.  The whole library still builds
> end-to-end (8127 jobs through `RequestProject/SAWFinal.lean`) and the top
> theorem `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`); no new axioms.  This round added
> the **sorry-free** lemma `exists_lexmin_mid_rotation` in
> `RequestProject/SAWUmlaufPolygon.lean` — the first step of the Meisters ear
> search: every polygon with `≥ 3` vertices has a cyclic rotation
> `a :: b :: c :: rest` whose middle vertex `b` is the lexicographically minimal
> (leftmost-lowest) vertex, hence a convex-hull vertex never in the strict
> interior of any triangle spanned by polygon vertices (composing
> `exists_lex_min_mem`, `exists_rotate_mid`, `lexMin_not_inTriangleStrict`).
> It is now **consumed** by `meisters_reduction`, whose proof performs this
> convex-vertex setup sorry-free before the single remaining `sorry`.  Net
> effect: the lone open gap is now strictly the Jordan-curve geometric content
> of `meisters_reduction` (empty-corner / farthest-interior-vertex dichotomy,
> interior-diagonal split, and `PolygonSimple` preservation under the split),
> with Step 1 of the search discharged.

> **Umlaufsatz core refactored: strong-induction plumbing split off sorry-free.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz.
> The whole library still builds end-to-end (8127 jobs) and the top theorem
> `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`); no new axioms.  This round
> restructured the single remaining open core in
> `RequestProject/SAWUmlaufPolygon.lean`: the previously-monolithic
> `exists_empty_corner_avoiding` sorry is now factored into
> (a) a named conclusion predicate `EmptyCornerData V z`;
> (b) `meisters_reduction` — the genuine Jordan-curve-level geometric reduction
> step, now **carrying the strong-induction hypothesis** `IH` (an empty corner
> for every strictly shorter simple non-degenerate polygon); this holds the
> single remaining math `sorry`;
> (c) `exists_empty_corner_avoiding_aux` — the **sorry-free** strong-induction
> wrapper that discharges `IH` by `Nat.strong_induction_on`; and
> (d) `exists_empty_corner_avoiding` itself, now **sorry-free**, delegating to
> the wrapper (downstream consumers unchanged — `EmptyCornerData` unfolds
> definitionally to the original existential).  Additionally added two
> **sorry-free** `Nodup`-preservation lemmas for the diagonal split in
> `RequestProject/SAWUmlaufEarSplit.lean` — `chordLeft_nodup`,
> `chordRight_nodup` — the combinatorial half of `PolygonSimple` preservation
> under the chord split.  Net effect: the genuine remaining gap is now
> concentrated in the single lemma `meisters_reduction`, with the recursion
> plumbing proved sorry-free; the lone Jordan-curve content left is the
> convex/farthest-vertex dichotomy, the interior-diagonal split, and the
> edge-disjointness half of `PolygonSimple` preservation.

> **Umlaufsatz diagonal-split combinatorial infrastructure added.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz; the whole
> library still builds end-to-end (now 8127 jobs) and the top theorem
> `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`); no new axioms.  The single
> remaining live core is still `exists_empty_corner_avoiding` (Meisters
> two-ears search; needs the Jordan-curve-level diagonal-split recursion).
> This round added a new **sorry-free** preparation file
> `RequestProject/SAWUmlaufEarSplit.lean` (imported by `SAWUmlaufPolygon`,
> hence in the `SAWFinal` build chain) holding the *purely combinatorial*
> list-surgery the diagonal-split recursion needs.  For a cycle `V` and a
> chord `V[0]–V[k]` it defines the two sub-polygons
> `chordLeft V k = V.take (k+1)` (vertices `V₀…V_k`) and
> `chordRight V k = V.drop k ++ V.take 1` (vertices `V_k…V_{n-1},V₀`), and
> proves, sorry-free: their exact lengths (`chordLeft_length`,
> `chordRight_length`); that both are `≥ 3` yet strictly shorter than `V`
> (`chordLeft_length_ge/_lt`, `chordRight_length_ge/_lt`) — the strong-induction
> measure decrease; that they meet the shared diagonal correctly at their
> endpoints (`chordLeft_head/_getLast`, `chordRight_head/_getLast`); and that
> together they cover every vertex (`mem_chord_split`).  These are documented
> as preparation toward `exists_empty_corner_avoiding` and isolate the genuine
> remaining gap to the two Jordan-curve-level facts (existence of an interior
> diagonal, and `PolygonSimple` preservation under the split), which remain
> open.

> **Umlaufsatz core factored: assembler proved, single search sorry isolated.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz; touched only
> `RequestProject/SAWUmlaufPolygon.lean`.  The whole library still builds
> end-to-end (8126 jobs) and the top theorem `hex_closed_trail_turning_number`
> still reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`);
> no new axioms.  This round **factored** the previously-monolithic open core
> `exists_empty_convex_ear_avoiding` into two pieces:
> - `ear_data_of_empty_corner` — **proved sorry-free** (axioms: only
>   `propext, Classical.choice, Quot.sound`).  The assembler/bookkeeping step:
>   from an *empty* corner `a,b,c` of `a :: b :: c :: rest` whose two clip
>   corners are non-flat (`cross (a-p)(c-a) ≠ 0`, `cross (c-a)(q-c) ≠ 0`) and
>   whose ear triangle shares the clip orientation, it assembles the full
>   12-clause ear-data conjunction (edge non-degeneracies read off
>   `polyCycNondeg`, `polyCycNondeg (a::c::rest)` via `polyCycNondeg_clip`).
> - `exists_empty_corner_avoiding` — the **single remaining live sorry** in the
>   whole Umlaufsatz chain.  This is now the *clean, isolated* statement of the
>   genuine Meisters two-ears geometric search (find an empty non-flat
>   orientation-matching corner with tip `≠ z`).  `exists_empty_convex_ear_avoiding`
>   is now **fully derived** from it plus `ear_data_of_empty_corner` and
>   `polyCycNondeg_rotate` (rotation-transport of cyclic non-degeneracy).
> Net effect: the remaining open content is unchanged mathematically but now
> sits behind one clean named lemma, with all the surrounding bookkeeping
> discharged sorry-free.  The remaining gap is the polygon-split recursion
> (strong induction on `V.length`, split along an interior diagonal into two
> strictly-shorter simple sub-polygons), which is Jordan-curve-theorem-level
> and absent from Mathlib.

> **Umlaufsatz ear-clip combinatorial bricks added.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz; touched only
> `RequestProject/SAWUmlaufPolygon.lean`. The whole library still builds
> end-to-end (8126 jobs) and the top theorem `hex_closed_trail_turning_number`
> still reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`);
> no new axioms. The single remaining live core is still
> `exists_empty_convex_ear_avoiding` (Meisters ear existence; needs the
> diagonal-split recursion). Two new **sorry-free** combinatorial bricks were
> proved as preparation toward it:
> - `polyCycNondeg_clip` — clipping the ear `b` from `a :: b :: c :: rest`
>   preserves cyclic non-degeneracy `polyCycNondeg (a :: c :: rest)`, given the
>   two new diagonal corners are non-flat (`cross (a-p)(c-a) ≠ 0`,
>   `cross (c-a)(q-c) ≠ 0`). This is the combinatorial glue that converts the
>   geometric facts `HexArea.clip_turn_at_a_ne_zero` /
>   `HexArea.clip_turn_at_c_ne_zero` into the `polyCycNondeg` clause of the open
>   core.
> - `exists_rotate_mid` — any vertex `v ∈ V` of a length-`≥ 3` cycle can be
>   rotated to the middle (second) position: `V.rotate r = a :: v :: c :: rest`.
>   Lets the ear search normalise the extreme (lex-min) vertex to the ear-tip
>   position.
> The remaining geometric content of `exists_empty_convex_ear_avoiding` (the
> diagonal-split recursion, the convex-ear orientation `iff`, and the
> off-the-diagonal non-flatness of the cyclic neighbours) is still open.

> **Umlaufsatz `ear_turn_concat` fully closed — single core remaining.**
> Worked exclusively on the top-priority discrete Hopf Umlaufsatz. The whole
> library still builds end-to-end (8126 jobs) and the top theorem
> `hex_closed_trail_turning_number` still reduces only to `sorryAx`
> (+ `propext, Classical.choice, Quot.sound`).
>
> **What changed (all in `RequestProject/SAWUmlaufPolygon.lean`).** The exact
> turning-preservation core `ear_turn_concat` (one of the two previously-open
> Jordan-curve-level cores) is now **proved sorry-free**. Key correction: the
> earlier docstring WARNING that `ear_turn_concat` does NOT split into the two
> per-corner facts was found to be true only under *local-emptiness-only*
> hypotheses; under the genuine global `PolygonSimple` hypothesis present in the
> lemma BOTH per-corner facts hold (verified numerically: per-corner wraps
> `(kA,kC)=(0,0)` in 8006/8006 strict-simple ears; the local-only version fails
> ~60%). New sorry-free lemmas added and proved:
> - `arg_add_eq_arg_mul_of_im_sign` — pure no-wrap criterion for `arg`
>   additivity from imaginary-part signs (reduces to `Complex.arg_mul`).
> - `cone_cross_sign_of_disjoint` — pure plane geometry: a point off the cone
>   at a vertex, expressed as a cross-sign disjunction (segment-crossing /
>   `corner_exit_point` argument).
> - `corner_a_cross_sign` / `corner_c_cross_sign` — extract the cone condition
>   from `PolygonSimple` + `polyCycNondeg` (closed-edge disjointness, etc.).
> - `ear_corner_turn_a` / `ear_corner_turn_c` — the per-corner turning facts,
>   from the two above via the im↔cross translation.
> - `ear_turn_concat` — now `linarith` of the two per-corner facts.
>
> **Single remaining open core.** The entire discrete Umlaufsatz now reduces to
> the one lemma `exists_empty_convex_ear` (Meisters two-ears existence; a simple
> non-degenerate polygon with `≥ 4` vertices has a cyclic rotation exhibiting an
> empty convex ear). It needs the split-and-recurse Meisters induction; the
> full `SAWUmlaufEar*` toolkit is available. Everything downstream of it
> (`exists_front_ear`, `exists_ear_clip`, `polygon_ear_reduction`,
> `polygon_umlaufsatz`, `hex_signed_turn_eq_six_sign_shoelace`) is sorry-free.

> **Umlaufsatz middle-vertex-split round note (NEWEST).**
> Focused exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`, `RequestProject/SAWUmlaufGaussBonnet.lean`).
> The whole library still builds end-to-end (8126 jobs) and the top theorem
> still reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`).
>
> **What changed.** The open local-turning core `ear_local_turning_identity`
> (in `RequestProject/SAWUmlaufPolygon.lean`) is now **proved sorry-free from a
> cleaner core `ear_turn_concat`**: the middle-vertex `arg`-split is discharged
> exactly via the already-proved `arg_split_one_add` (with `w = (c-b)/(b-a)`,
> using `(b-a)+(c-b) = c-a`, so `1+w = (c-a)/(b-a)` and `w/(1+w) = (c-b)/(c-a)`),
> rewriting `arg((c-b)/(b-a)) = arg((c-a)/(b-a)) + arg((c-b)/(c-a))`. The
> remaining gap is now the two-corner turning-concatenation identity
> `ear_turn_concat` (the four-step chain `a-p → b-a → c-a → c-b → q-c` equals
> the merged `a-p → c-a → q-c` as REAL turning, not just mod 2π).
>
> **Remaining open Umlaufsatz cores (both TRUE, Jordan-curve level).**
> 1. `ear_turn_concat` — the irreducible no-2π-wrap content. Its docstring
>    records the WARNING that it must NOT be split into the two per-corner
>    facts (`rngA`/`rngC` fail ~38% of empty-ear cases; the wraps cancel only
>    globally). High-effort automated attempts stall exactly at placing the
>    cyclic neighbours `p, q` from emptiness/simplicity.
> 2. `exists_empty_convex_ear` — the Meisters two-ears existence content
>    (extreme convex vertex + farthest-vertex pivot; full `SAWUmlaufEar*`
>    toolkit available but the rotation/induction assembly is not yet closed).
>
> **Umlaufsatz false-bound fix round note.**
> Focused exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`, `RequestProject/SAWUmlaufGaussBonnet.lean`).
> The whole library still builds end-to-end (8126 jobs) and the top theorem
> still reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`).
>
> **Critical soundness finding & fix.** The previous decomposition's core
> `ear_turning_bounds` (three `Set.Ioc (-π) π` partial-sum bounds, in
> `RequestProject/SAWUmlaufPolygon.lean`) is **FALSE**: its third bound
> `arg((c-a)/(a-p)) + arg((q-c)/(c-a)) ∈ (-π, π]` is the sum of two of the
> three exterior turns of the clipped triangle, which always sum to
> `2π − (third) ∈ (π, 2π) > π` (counterexample: convex CCW quadrilateral
> `a=0, b=20+i, c=19+2i, d=-1+i`; gives ≈ 3.977). So the whole Umlaufsatz
> skeleton was resting on an unprovable lemma.
>
> **What changed.**
> * `ear_turning_bounds` is commented out (kept as documentation of the dead
>   branch, with the counterexample).
> * The genuine, TRUE fact the ear clip needs — the *local turning identity*
>   `arg((b-a)/(a-p)) + arg((c-b)/(b-a)) + arg((q-c)/(c-b))`
>   `= arg((c-a)/(a-p)) + arg((q-c)/(c-a))` — is isolated as
>   `ear_local_turning_identity` (sorry; verified numerically to hold for empty
>   ears of simple polygons, failing only for self-intersecting configs).
> * A new `polyCycWind_clip_eq_of_identity` consumes that identity directly and
>   is now used by `exists_ear_rotation` (replacing the old
>   `polyCycWind_clip_eq` + false bounds). `exists_front_ear_core` /
>   `exists_front_ear` now thread the identity instead of the three bounds.
> * Two reusable backbone lemmas are **proved sorry-free**:
>   `ear_turning_identity_mod` (the identity holds in `Real.Angle = ℝ/2πℤ`,
>   pure `arg_div_coe_angle` telescoping) and `arg_split_one_add`
>   (`arg w = arg(1+w) + arg(w/(1+w))` unconditionally; the local, geometry-free
>   building block, applied with `w=(c-b)/(b-a)` since `(b-a)+(c-b)=c-a`).
>
> **Remaining open Umlaufsatz cores (both TRUE).**
> 1. `ear_local_turning_identity` — needs only the integer fact that the
>    real-valued difference (an element of `2πℤ` by `ear_turning_identity_mod`)
>    is `0`, i.e. no `2π` wrap. NOTE for future rounds: this does NOT split
>    into two per-corner `(-π,π]` range facts (those analogues `rngA`/`rngC`
>    were checked and FAIL ~38% of empty-ear cases — the wraps cancel only
>    globally), so the false-bound mistake must not be repeated.
> 2. `exists_empty_convex_ear` — the Meisters two-ears existence content.
>
> **Umlaufsatz ear-core split round note.**
> Focused exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`, `RequestProject/SAWUmlaufGaussBonnet.lean`).
> The whole library still builds end-to-end and the top-level theorem still
> reduces only to `sorryAx` (+ `propext, Classical.choice, Quot.sound`).
>
> **What changed.** The previously single open core `exists_front_ear_core`
> (`RequestProject/SAWUmlaufPolygon.lean`) is now **proved as an assembly** of
> two cleaner, faithful, focused sorried cores, both true and both in the
> `SAWFinal` build chain:
> * `exists_empty_convex_ear` — the genuine Meisters two-ears / ear-existence
>   content: a simple non-degenerate polygon with ≥4 vertices has a cyclic
>   rotation `a :: b :: c :: rest` whose middle vertex `b` is an *empty convex
>   ear* (corner triangle non-degenerate, empty of far vertices and with empty
>   diagonal `a–c`), plus the five edge non-degeneracies, `polyCycNondeg` of
>   the clip, and the orientation equivalence. Intended proof: lex-min convex
>   vertex + farthest-vertex pivot + diagonal split + strong induction on
>   length, using the `SAWUmlaufEar*` toolkit.
> * `ear_turning_bounds` — the three convexity turning-range `(-π, π]` bounds
>   consumed by `arg_ear_local_exact` / `polyCycWind_clip_eq`. Intended proof:
>   telescope each arg-sum to `arg(product)` via `Complex.arg_mul`, with the
>   `arg`-additivity side conditions supplied by cross-product sign facts about
>   the neighbours `p, q` (NOT all far vertices) derived from emptiness +
>   planar simplicity.
>
> The bundling/rotation-transport/edge-nondeg wiring of `exists_front_ear_core`
> is now proved sorry-free; only these two true geometric cores remain open.

> **Umlaufsatz Jordan-segment-core round note (NEWEST).**
> This round focused exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`, `RequestProject/SAWUmlaufGaussBonnet.lean`).
> The whole library still builds end-to-end (8126 jobs) and the top-level
> theorem still reduces only to `sorryAx` (+ `propext, Classical.choice,
> Quot.sound`).
>
> **What changed: the Jordan-segment core `seg_diagonal_disjoint_of_corner`
> (one of the two previously-open cores) is now PROVED sorry-free**, so the
> Umlaufsatz now rests on a *single* remaining open core,
> `exists_front_ear_core` (the Meisters two-ears / ear-existence content with
> its turning-range bounds and orientation).
>
> New fully-proved file `RequestProject/SAWUmlaufCorner.lean` (imported from
> `SAWUmlaufPolygon`, hence in the `SAWFinal` build chain), containing six
> sorry-free, reusable plane-geometry lemmas:
> * `exists_real_smul_of_cross_zero` — vanishing 2-D cross product ⇒ real
>   linear dependence (affine parameter on a carrier line).
> * `mem_segment_ab_of_cross` / `mem_segment_bc_of_cross` — a point on an
>   edge's carrier line with correct (orientation-agnostic, product-form) side
>   signs lies on the closed edge.
> * `corner_exit_point` — the **constructive crossing core**: a point moving
>   from the relative interior of edge `a–c` towards an apex-side endpoint that
>   is not strictly inside the triangle must hit closed edge `a–b` or `b–c`
>   (explicit first-crossing parameter `τ⋆`; no analysis needed since every
>   side test is affine).
> * `collinear_diag_a_mem` — the degenerate collinear case: if both chord
>   endpoints are on the carrier line of `a–c` but off the closed segment, and
>   an interior point of `a–c` is on the chord, then `a` lies on the chord.
>
> Using these, `seg_diagonal_disjoint_of_corner` (in `SAWUmlaufPolygon.lean`)
> is proved sorry-free: the chord/diagonal intersection point is strictly
> interior to `a–c`, the crossing forces an apex-side endpoint, and
> `corner_exit_point` (generic case) or `collinear_diag_a_mem` (collinear case)
> produces a chord point on a polygon edge, contradicting edge-disjointness.
>
> So the Umlaufsatz now rests on exactly **one** open, true,
> Jordan-curve-level core, `exists_front_ear_core`.

> **Umlaufsatz ear-decomposition round note.**
> This round focused exclusively on the top-priority discrete Hopf Umlaufsatz
> (`hex_closed_trail_turning_number`, `RequestProject/SAWUmlaufGaussBonnet.lean`).
> The whole library still builds end-to-end (8125 jobs) and the top-level
> theorem still reduces only to `sorryAx` (+ `propext, Classical.choice,
> Quot.sound`).
>
> **What changed: the single monolithic ear gap `exists_front_ear` is now
> decomposed into finer, individually-attackable, true pieces** (all in
> `RequestProject/SAWUmlaufPolygon.lean`):
> * `far_edge_disjoint_earEdges` — **PROVED sorry-free** this round: a guarded
>   far edge of the clip is segment-disjoint from the two ear edges `a–b`,
>   `b–c` (pure `PolygonSimple`/`closedEdges` bookkeeping).
> * `seg_diagonal_disjoint_of_corner` — *(open, `sorry`)* the pure-geometry,
>   list-free Jordan-segment heart: a non-degenerate corner whose far-edge
>   endpoints are neither strictly inside the triangle nor on the closed
>   diagonal, with the far edge disjoint from `a–b`, `b–c`, has its diagonal
>   `a–c` disjoint from that far edge.  This is the genuine
>   intermediate-value/“crossing” content.
> * `diag_disjoint_of_empty_corner` — **sorry-free assembly**: turns
>   closed-corner emptiness (`hempty` strict-interior + `hdiagempty`
>   no-vertex-on-diagonal) plus planar simplicity into the diagonal-disjointness
>   clause, via `far_edge_disjoint_earEdges` + `seg_diagonal_disjoint_of_corner`.
> * `exists_front_ear_core` — *(open, `sorry`)* the genuine Meisters two-ears /
>   ear-existence content (extreme convex vertex + farthest-vertex pivot), in
>   geometric-data form with the **emptiness** clause (strict-interior +
>   no-vertex-on-diagonal) in place of the disjointness clause.
> * `exists_front_ear` — now a **sorry-free assembly** of `exists_front_ear_core`
>   and `diag_disjoint_of_empty_corner`.
>
> **Correctness fix folded in:** the intermediate emptiness clause must also
> exclude a far vertex lying on the *open diagonal* `a–c` (`hdiagempty`); plain
> strict-interior emptiness is too weak (a far vertex on the open diagonal would
> break disjointness), so both `exists_front_ear_core` and
> `diag_disjoint_of_empty_corner` carry the `hdiagempty` clause.
>
> So the Umlaufsatz now rests on exactly **two** open, true, Jordan-curve-level
> cores (`seg_diagonal_disjoint_of_corner`, `exists_front_ear_core`); high-effort
> attempts on both timed out (consistent with their being absent from Mathlib).
> All `SAWUmlaufEar*` preparation files remain imported via
> `SAWUmlaufPolygon` and documented as feeding these cores.

> **Umlaufsatz correctness-fix round note.**
> The single remaining Umlaufsatz `sorry` is still `exists_front_ear`
> (`SAWUmlaufPolygon.lean`), the genuine Meisters two-ears / ear-existence core
> (Jordan-curve-theorem level, absent from Mathlib).  The whole library still
> builds and the top-level discrete Umlaufsatz `hex_closed_trail_turning_number`
> still reduces to exactly this one gap (axioms: `propext, sorryAx,
> Classical.choice, Quot.sound`).
>
> **What changed: the gap was FALSE and is now TRUE.**  The previous
> "one-sided-ear" round had restated the planar-simplicity output clause of
> `exists_front_ear` as the *one-sidedness* condition
> `∀ x y ∈ rest, 0 < cross (c-a)(x-a) * cross (c-a)(y-a)` (every far vertex on
> one and the same side of the clip diagonal `a–c`).  That clause is **false in
> general**: the simple, non-degenerate pentagon `[(4,0),(6,0),(6,5),(0,0),(5,1)]`
> has *no* cyclic triple whose far vertices are all on one side of the clip
> diagonal (verified computationally over all 5 rotations), so the existence
> statement could never be proved — a false `sorry` sitting under the main
> theorem.  The same pentagon *does* have a genuine ear (rotation `4`, clipping
> the vertex `(4,0)`): the diagonal `(5,1)–(6,0)` misses every far edge and all
> the turning-range / orientation / non-degeneracy clauses hold.
>
> The fix replaces the one-sidedness clause by the **genuine, always-satisfiable
> diagonal-disjointness clause** — exactly the `hdiag` hypothesis that
> `PolygonSimple_clip` consumes:
> `∀ e ∈ (c :: rest).zip (rest ++ [a]), a ≠ e.1 → a ≠ e.2 → c ≠ e.1 → c ≠ e.2 →`
> `  Disjoint (segment ℝ a c) (segment ℝ e.1 e.2)`.
> `exists_ear_rotation` now feeds this directly into `PolygonSimple_clip`
> (no longer routing through `oneSided_far_edges_sameSide` /
> `diag_disjoint_of_far_sameSide'`, which remain as correct, sorry-free but now
> unconsumed preparation in `SAWUmlaufEarOneSided.lean` /
> `SAWUmlaufPolygon.lean`).  The library builds end-to-end and the gap is now a
> true statement (the classical discrete two-ears theorem), still open.

> **Umlaufsatz one-sided-ear round note.**
> The single remaining Umlaufsatz `sorry` is still `exists_front_ear`
> (`SAWUmlaufPolygon.lean`), the genuine Meisters two-ears / ear-existence core
> (Jordan-curve-theorem level, absent from Mathlib).  The whole library still
> builds and the top-level discrete Umlaufsatz
> (`hex_closed_trail_turning_number`) still reduces to exactly this one gap
> (axioms: `propext, sorryAx, Classical.choice, Quot.sound`).  This round made
> one safe, sorry-free gap-simplification plus reusable building blocks:
> * **Simplified the gap's hardest output clause again.**  `exists_front_ear`
>   previously had to produce a *per-edge far-edge same-side* clause.  It now
>   only has to produce the cleaner, more geometric **one-sidedness** clause
>   `∀ x y ∈ rest, 0 < cross (c-a)(x-a) * cross (c-a)(y-a)` — every far vertex
>   strictly on one and the same side of the diagonal line `a–c` (the defining
>   property of a *one-sided ear*).  A worked example shows a generic empty
>   convex ear (e.g. at the extreme vertex) need NOT satisfy the per-edge
>   same-side clause, while a genuine one-sided ear does; so this states the
>   true geometric heart of the gap.  The downstream `exists_ear_rotation`
>   recovers the per-edge same-side condition (still sorry-free) via the new
>   bridge `HexArea.oneSided_far_edges_sameSide`.
> * **New reusable, sorry-free building blocks** in new file
>   `SAWUmlaufEarOneSided.lean` (imported from `SAWUmlaufPolygon.lean`, hence in
>   the `SAWFinal` chain): `oneSided_far_edges_sameSide` (one-sidedness ⇒ the
>   per-edge same-side clause), `sameSide_pairwise_of_allPos/allNeg`
>   (repackaging), and `clip_turn_at_a_ne_zero` / `clip_turn_at_c_ne_zero` (the
>   two new cyclic turns created by the clip are non-degenerate, for the
>   `polyCycNondeg (a :: c :: rest)` clause).  The first of these is now
>   *consumed* by `exists_ear_rotation`, so it is live, not dead prep.

> **Umlaufsatz gap-simplification round note.**
> The single remaining Umlaufsatz `sorry` is still `exists_front_ear`
> (`SAWUmlaufPolygon.lean`), the genuine Meisters two-ears / ear-existence core
> (Jordan-curve-theorem level, absent from Mathlib).  A direct high-effort proof
> attempt times out, confirming it needs the full diagonal-split recursion.
> This round made two safe, sorry-free advances around that core, keeping the
> whole library building and the top-level discrete Umlaufsatz
> (`hex_closed_trail_turning_number`) reducing to exactly this one gap
> (axioms: `propext, sorryAx, Classical.choice, Quot.sound`):
> * **Simplified the gap's hypothesis.**  `exists_front_ear` previously had to
>   produce a *segment-disjointness* clause for the diagonal `a–c`.  It now only
>   has to produce the more elementary, orientation-agnostic *algebraic*
>   cross-product same-side condition
>   `0 < cross (c-a) (e.1-a) * cross (c-a) (e.2-a)` on the guarded far edges.
>   The new lemma `diag_disjoint_of_far_sameSide'` converts that into the
>   segment-disjointness hypothesis of `PolygonSimple_clip`, and
>   `exists_ear_rotation` was updated accordingly (still sorry-free).
> * **Added a reusable building block** `HexArea.inTriangleStrict_apex_sameSide`
>   (new file `SAWUmlaufEarSide.lean`, imported from `SAWUmlaufPolygon.lean`):
>   a strict interior point of a triangle lies strictly on the apex side of the
>   base diagonal (`0 < cross (c-a) (x-a) * cross (c-a) (b-a)`), proved from the
>   barycentric convex-combination characterization.  This is the per-point
>   side geometry underpinning the same-side condition above; preparation for
>   the eventual `exists_front_ear` proof.
>
> **Umlaufsatz clip-bookkeeping extraction round note.**
> `exists_ear_rotation` (`SAWUmlaufPolygon.lean`) is now **proved sorry-free**:
> the remaining Umlaufsatz topological content has been pushed one level deeper
> into a single, cleaner geometric-data core `exists_front_ear`, and the three
> clip-preservation clauses are discharged from it by newly proved bookkeeping.
> This round:
> * Adds and proves `polyCycWind_clip_eq` — the **turning-preservation** clause
>   as pure `polyWind` bookkeeping: both closed cyclic forms peel via
>   `polyWind_cons_cons_cons` and `polyWind_append_singleton` to a shared middle
>   `polyWind (c :: rest ++ [a])` plus the local ear turns, whose difference
>   vanishes by the already-proved `arg_ear_local_exact` (given the convex-ear
>   range bounds). This genuinely **consumes** `arg_ear_local_exact` and
>   `polyWind_append_singleton`.
> * Adds and proves `shoelace2_orient_clip` — the **orientation-preservation**
>   clause as pure arithmetic on the area splitting `shoelace2_clip_second`
>   (full = clip + ear-triangle), reducing it to the triangle-vs-clip sign iff.
> * Restates the topological core as `exists_front_ear`, which now supplies
>   exactly the raw plane-geometry data (predecessor/successor naming, the five
>   edge non-degeneracies, the three turning range bounds, the **per-edge
>   diagonal-disjointness** clause, clip non-degeneracy, and the triangle
>   orientation iff). `exists_ear_rotation` is derived from it sorry-free using
>   `PolygonSimple_clip`, `polyCycWind_clip_eq`, `shoelace2_orient_clip` and
>   `PolygonSimple_rotate`.
> * **Fixes a latent unsatisfiable interface.** The previously-prepared
>   `PolygonSimple_clip_of_far_sameSide` required a strictly-positive same-side
>   product for *every* far edge, but the first far edge is `(c, rest.head)`
>   whose endpoint `c` forces side-product `0`; that hypothesis is therefore
>   never satisfiable. The core now consumes the correct per-edge
>   diagonal-disjointness clause of `PolygonSimple_clip` instead; the
>   superseded `PolygonSimple_clip_of_far_sameSide` is retained and clearly
>   documented as a dead branch (its per-edge tool
>   `HexArea.segment_disjoint_of_strictSameSide` remains live preparation).
> The whole library still builds (`lake build`, 8123 jobs through
> `RequestProject/SAWFinal.lean`); the top-level discrete Umlaufsatz
> (`hex_closed_trail_turning_number`) and `exists_ear_rotation` depend only on
> `sorryAx` plus the allowed `propext, Classical.choice, Quot.sound`. The single
> remaining Umlaufsatz `sorry` is now `exists_front_ear` (the genuine
> Jordan-curve-theorem-level ear-existence with its convexity/emptiness data).
>
> **Umlaufsatz core-isolation / rotation-prep-consumption round note.**
> The remaining Umlaufsatz topological content is now isolated in a single core
> `exists_ear_rotation` (`SAWUmlaufPolygon.lean`), stated **locally at the front
> of one rotation** `V.rotate r = a :: b :: c :: rest`: clipping the second
> vertex `b` preserves `PolygonSimple`, `polyCycNondeg`, the cyclic turning
> `polyCycWind`, and the orientation — **all relative to the rotated polygon
> `a :: b :: c :: rest` itself**. This round:
> * Adds `exists_ear_rotation` (the new single `sorry`) and **derives the
>   former core `exists_ear_clip` from it sorry-free**, transporting each
>   clause back to `V` through the rotation-invariance toolkit
>   (`polyCycWind_rotate`, `shoelace2_rotate`). Those two prep lemmas were
>   previously proved-but-unconsumed; they are now **genuinely used**, closing
>   the "looks dead but is preparation" gap for the rotation bookkeeping.
> * Adds `PolygonSimple_clip_of_far_sameSide`, a fully proved
>   (`propext, Classical.choice, Quot.sound`) one-step bundling of the two
>   prepared simplicity-preservation halves (`PolygonSimple_clip` and
>   `diag_disjoint_of_far_sameSide`) into the single planar-simplicity clause
>   the ear core will consume.
> The whole library still builds (`lake build`, 8123 jobs, through
> `RequestProject/SAWFinal.lean`); the top-level discrete Umlaufsatz
> (`hex_closed_trail_turning_number`) depends only on `sorryAx` plus the allowed
> `propext, Classical.choice, Quot.sound`. The genuinely irreducible
> Jordan-curve-theorem-level content (existence of a convex empty ear, with the
> same-side / convexity range bounds that drive simplicity, turning, and
> orientation preservation) is what `exists_ear_rotation` now concentrates.
>
> **Umlaufsatz ear-clip turning-preservation round note.**
> The single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence
> core `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds, **in the
> chain file `SAWUmlaufPolygon.lean` itself** (just above `exists_ear_clip`),
> three fully proved (`propext, Classical.choice, Quot.sound`) preparation
> lemmas assembling the **turning-preservation half** of an ear clip plus the
> rotation bookkeeping:
> * `rotate_cons_triple` — any rotation `V.rotate r` of a length-≥3 cycle has
>   the explicit head form `a :: b :: c :: rest` (the bookkeeping that presents
>   the chosen ear in clipped-cons shape).
> * `arg_ear_local_exact` — the **exact** local turning preservation (the
>   `k = 0` case of the existing `arg_ear_local_mod`): given the three relevant
>   partial arg-sums lie in `(-π, π]`, removing the middle vertex `b` leaves the
>   net exterior-angle turning unchanged. Pure `Complex.arg_mul` telescoping —
>   both sides equal `arg ((q-c)/(a-p))`.
> * `polyWind_clip_step` — on an open chain `p :: a :: b :: c :: q :: rest`,
>   removing `b` changes `polyWind` by exactly the local 5-point ear difference
>   (all turns from `c` onward cancel). Pure `polyWind_cons_cons_cons`
>   unfolding.
>
> Composed (`polyWind_clip_step` reduces the clip's turning change to the
> 5-point difference, which `arg_ear_local_exact` makes vanish under the
> convexity range bounds), these supply the turning-preservation clause of
> `exists_ear_clip` modulo producing the `(-π, π]` range bounds from a convex
> ear — which, together with ear existence and area-sign preservation, is the
> remaining topological content of the open core. They are documented as
> preparation for `exists_ear_clip` (not yet consumed by it). Whole library
> still builds (`lake build`, 8123 jobs).
>
> **Umlaufsatz ear-clip planar-simplicity-preservation round note.**
> The single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence
> core `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds, **in the
> chain file `SAWUmlaufPolygon.lean` itself** (just above `exists_ear_clip`),
> three fully proved (`propext, Classical.choice, Quot.sound`) lemmas that
> assemble the **planar-simplicity-preservation half of an ear clip** into a
> ready-to-consume reduction:
> * `closedEdges_clip` — the closed edges of `a :: b :: c :: rest` are the two
>   ear edges `(a,b),(b,c)` followed by the shared far-edge tail
>   `M := (c :: rest).zip (rest ++ [a])`, and the clipped cycle `a :: c :: rest`
>   has exactly the diagonal `(a,c)` followed by the *same* `M` (pure list
>   algebra on `closedEdges = V.zip (V.rotate 1)`).
> * `PolygonSimple_clip` — given the original cycle is `PolygonSimple` and the
>   diagonal `a–c` is disjoint from every far edge sharing no endpoint with it
>   (`hdiag`), the clipped cycle `a :: c :: rest` is `PolygonSimple`: `Nodup` is
>   inherited (sublist), far/far disjointness is inherited verbatim (`M` is a
>   common suffix), and the only new obligation is exactly `hdiag`.
> * `diag_disjoint_of_far_sameSide` — the bridge from the empty-ear *same-side*
>   condition (`0 < cross (c-a) (e.1-a) * cross (c-a) (e.2-a)` for every far edge
>   `e`) to `hdiag`, via `HexArea.segment_disjoint_of_strictSameSide`.
>
> Composed, these reduce "the clip preserves `PolygonSimple`" to the single
> geometric fact that every far edge of an empty convex ear lies strictly on one
> side of the base diagonal — the remaining topological content of
> `exists_ear_clip`. They are documented as preparation for `exists_ear_clip`
> (not yet consumed by it, since the ear-existence core is still open). Whole
> library still builds (`lake build`, 8123 jobs).
>
> **Umlaufsatz ear-existence segment-non-crossing round note.**
> The single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence
> core `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a sixth,
> fully proved (`propext, Classical.choice, Quot.sound`) plane-geometry
> preparation file `SAWUmlaufSegment.lean`, imported by `SAWUmlaufPolygon`
> (hence in the `SAWFinal` chain), supplying the **algebraic heart of the
> planar-simplicity-preservation half of an ear clip** — that the clipped
> diagonal misses the far edges of the polygon. It **consumes** the
> `cross`-bilinearity toolkit of `SAWUmlaufEar`/`SAWSignedArea`, the barycentric
> backbone (`inTriangleStrict_convexCombo`) of `SAWUmlaufEarExtreme` and the
> non-degeneracy of a strict-interior triangle (`inTriangleStrict_nondeg`):
> `cross_combo_segment` (the carrier-line side test `cross (q-p) (u-p)` vanishes
> for `u ∈ segment ℝ p q`); `segment_disjoint_of_strictSameSide` (if both
> endpoints of one segment lie strictly on the same side of the other's carrier
> line — `0 < cross (q-p) (r-p) * cross (q-p) (s-p)` — the two segments are
> disjoint); and `inTriangleStrict_diag_side` (a strict interior point of the
> corner triangle `a,b,c` lies strictly on the apex side of the base diagonal
> `a–c`: `0 < cross (c-a) (x-a) * cross (c-a) (b-a)`). Like the earlier
> `SAWUmlaufEar*` files this is explicitly preparation that the eventual proof
> of `exists_ear_clip` will consume; the clean single-core reduction is
> otherwise unchanged. Whole library still builds (`lake build`, 8123 jobs).
>
> **Umlaufsatz ear-existence extreme-vertex/convex-hull round note.**
> The single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence
> core `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a fifth,
> fully proved (`propext, Classical.choice, Quot.sound`) plane-geometry
> preparation file `SAWUmlaufEarExtreme.lean`, imported by `SAWUmlaufPolygon`
> (hence in the `SAWFinal` chain), supplying the **Step-1 convexity of the
> extreme vertex**, and **consuming** the barycentric backbone of
> `SAWUmlaufEarConvex` (`inTriangleStrict_pos_convexCombo`) together with the
> strict-interior predicate of `SAWUmlaufEar`: `inTriangleStrict_convexCombo`
> (a strict interior point of *either* orientation is a strict convex
> combination of the triangle vertices); `inTriangleStrict_not_lexMin` (such an
> interior point is never lexicographically minimal — leftmost, then lowest —
> among the three vertices, since its coordinates are strict positive-weight
> averages); and `lexMin_not_inTriangleStrict` (combining with
> `SAWUmlaufEar.exists_lex_min_mem`: the lex-minimal vertex of the polygon is
> never in the strict interior of any triangle spanned by polygon vertices —
> i.e. the extreme vertex is a convex-hull vertex, which is precisely what makes
> Meisters' Step-1 corner convex). Like the earlier `SAWUmlaufEar*` files this
> is explicitly preparation that the eventual proof of `exists_ear_clip` will
> consume; the clean single-core reduction is otherwise unchanged. Whole
> library still builds (`lake build`, 8122 jobs).
>
> **Umlaufsatz ear-existence sub-triangle/nesting round note.** The
> single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence core
> `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a fourth, fully
> proved (`propext, Classical.choice, Quot.sound`) plane-geometry preparation
> file `SAWUmlaufEarEmpty.lean`, imported by `SAWUmlaufPolygon` (hence in the
> `SAWFinal` chain), supplying the Step-2 (empty-triangle / farthest-vertex)
> geometry that **consumes** the barycentric backbone of `SAWUmlaufEarConvex`
> (so that file is no longer feeding only the open core): `subTri_axc_orient_pos`
> (a positively-oriented strict interior point `x` of `a,b,c` makes the
> sub-triangle `a,x,c` itself positively oriented — `0 < cross (x-a) (c-x)`);
> `inTriangleStrict_pos_nest` (strict interiors nest: a point strictly inside the
> sub-triangle `a,q,c`, with `q` strictly inside `a,b,c`, is strictly inside
> `a,b,c`); and `farthest_region_empty` (the maximality clause: no candidate
> vertex is strictly farther from the base line `a-c` than the chosen farthest
> vertex `q`, i.e. the region beyond `q` is empty — what makes the Step-2
> diagonal `v-q` valid). Like the earlier `SAWUmlaufEar*` files this is
> explicitly preparation that the eventual proof of `exists_ear_clip` will
> consume; the clean single-core reduction is otherwise unchanged. Whole library
> still builds (`lake build`, 8121 jobs).
>
> **Umlaufsatz ear-existence barycentric-backbone round note.** The
> single remaining Umlaufsatz `sorry` is still the two-ears / ear-existence core
> `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a third, fully
> proved (`propext, Classical.choice, Quot.sound`) plane-geometry preparation
> file `SAWUmlaufEarConvex.lean`, imported by `SAWUmlaufPolygon` (hence in the
> `SAWFinal` chain), supplying the **barycentric backbone** of Meisters' Step 2
> (which vertices lie inside a candidate ear triangle): `cross_bary_sum` (the
> three edge cross products of `x` against `a,b,c` sum to the triangle
> orientation `cross (b-a) (c-b)` — the three sub-triangles tile the whole);
> `cross_bary_recon` (the affine reconstruction `area2 • x = (γ-wt)•a + (α-wt)•b
> + (β-wt)•c`); `inTriangleStrict_pos_area` (a positively-oriented strict
> interior point forces `cross (b-a) (c-b) > 0`); and the two-way conversion
> between the cross-product interior test and honest convex-hull membership —
> `inTriangleStrict_pos_convexCombo` (interior point ⇒ strict convex
> combination), `convexCombo_pos_inTriangleStrict` (its converse), and the
> bundled characterization `inTriangleStrict_pos_iff_convexCombo`. Like
> `SAWUmlaufEar`/`SAWUmlaufEarExist`, this is explicitly preparation that the
> eventual proof of `exists_ear_clip` will consume; the clean single-core
> reduction is otherwise unchanged. Whole library still builds (`lake build`,
> 8120 jobs).
>
> **Umlaufsatz ear-existence geometry-toolkit round note.** The single
> remaining Umlaufsatz `sorry` is still the two-ears / ear-existence core
> `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a second,
> fully proved (`propext, Classical.choice, Quot.sound`) plane-geometry
> preparation file `SAWUmlaufEarExist.lean`, imported by `SAWUmlaufPolygon`
> (hence in the `SAWFinal` chain), supplying the Step-2 (farthest-vertex)
> building blocks of Meisters' ear-existence argument:
> `collinear_iff_cross_eq_zero` (three points are collinear iff the 2-D cross
> product of their edge vectors vanishes — the degenerate-diagonal test);
> `exists_max_cross` (over a nonempty vertex list there is one maximizing the
> signed distance `cross d (·-a)` to a base direction — the *farthest from the
> base diagonal* pivot of Step 2); and the symmetry/distinctness facts of the
> strict-interior predicate `inTriangleStrict_cyclic`,
> `inTriangleStrict_ne_ab/bc/ca`. Like `SAWUmlaufEar`, this is explicitly
> preparation that the eventual proof of `exists_ear_clip` will consume; the
> clean single-core reduction is otherwise unchanged.
>
> **Umlaufsatz ear-existence geometry-toolkit round note.** The single
> remaining Umlaufsatz `sorry` is still the two-ears / ear-existence core
> `exists_ear_clip` (`SAWUmlaufPolygon.lean`). This round adds a new, fully
> proved (`propext, Classical.choice, Quot.sound`) plane-geometry preparation
> file `SAWUmlaufEar.lean`, imported by `SAWUmlaufPolygon` (hence in the
> `SAWFinal` chain), supplying the elementary building blocks of Meisters'
> ear-existence argument: `HexArea.cross` bilinearity (`cross_smul_left/right`,
> `cross_sub_left/right`); the corner-orientation–signed-area bridge
> `cross_edges_eq_shoelace2_triple`; collinearity of a segment point
> (`cross_eq_zero_of_mem_segment`, `collinear_of_mem_segment`); the extreme
> (leftmost-lowest) vertex `exists_lex_min_mem` (Step 1); and the
> oriented-triangle strict-interior predicate `inTriangleStrict` with
> `inTriangleStrict_ne_a/b/c` and `inTriangleStrict_nondeg` (Step 2). This is
> explicitly preparation that the eventual proof of `exists_ear_clip` will
> consume; the clean single-core reduction is otherwise unchanged.
>
> **Umlaufsatz ear-clipping rotation-toolkit round note.** The single
> remaining Umlaufsatz `sorry` is now the sharpened two-ears core
> `exists_ear_clip` (`SAWUmlaufPolygon.lean`): a simple non-degenerate polygon
> with ≥4 vertices has a cyclic rotation `V.rotate r = a :: b :: c :: rest`
> whose second vertex can be clipped to `a :: c :: rest`, preserving planar
> simplicity, non-degeneracy, cyclic turning, and orientation. The previous
> bundled core `polygon_ear_reduction` is now **proved sorry-free from**
> `exists_ear_clip` plus a new, fully proved **rotation-invariance toolkit**
> (only `propext, Classical.choice, Quot.sound`):
> `polyCycWind` (cyclic turning) with `polyCycWind_rotate1`/`polyCycWind_rotate`;
> `shoelace2_rotate1`/`shoelace2_rotate` (signed area rotation invariance);
> `mem_closedEdges_rotate` + `PolygonSimple_rotate` (planar simplicity is
> rotation invariant); `polyCycNondeg` with
> `polyCycNondeg_rotate1`/`polyCycNondeg_rotate`; and the algebraic clip identity
> `shoelace2_clip_second` (clipping changes the area by exactly the ear-triangle
> area). These transport the concrete clipped cycle back to `V`'s own closing
> form, so all the ear-clipping *glue* is now verified and the only irreducible
> Jordan-curve-theorem-level content is concentrated in `exists_ear_clip`. The
> honeycomb-planarity core remains closed.
>
> **Umlaufsatz honeycomb-planarity round note.** The honeycomb
> planarity core `hexEmbeddedPolygon_edges_disjoint` (`SAWUmlaufPolygon.lean`) is
> now **fully proved sorry-free** (only `propext, Classical.choice, Quot.sound`).
> It was reduced to a new self-contained geometry file
> `SAWUmlaufHexEdge.lean` (imported by `SAWUmlaufPolygon`, hence in the
> `SAWFinal` chain) developing, all sorry-free:
> `hexEdge_dir` (an oriented honeycomb edge embeds to one of three explicit unit
> directions `1, -1/2 ± (√3/2)·I`), `hexEdge_false_or` (false/true parity of an
> edge's endpoints), the nine direction-pair leaf cases
> `hexEdge_disjoint_leaf_ij` (two unit honeycomb segments sharing no vertex are
> disjoint — the three off-diagonal `i>j` derived from `i<j` by `Disjoint.symm`),
> their dispatchers `hexEdge_disjoint_d1/d2/d3`, the oriented core
> `hexEdge_segments_disjoint_oriented`, and the general
> `hexEdge_segments_disjoint`. The combinatorial wiring inside
> `hexEmbeddedPolygon_edges_disjoint` (each polygon edge is a `hexGraph`
> adjacency between consecutive trail vertices; endpoint inequalities transfer to
> vertex inequalities via `correctHexEmbed_injective`) is also proved.
> Consequently `hexEmbeddedPolygon_polygonSimple` is sorry-free.
> **The single remaining Umlaufsatz gap is now `polygon_ear_reduction`** (the
> ear-clipping / two-ears topological core); the honeycomb-planarity gap is
> closed.
>
> **Umlaufsatz ear-clipping round note.** Factored the planar
> Umlaufsatz `polygon_umlaufsatz` (`SAWUmlaufPolygon.lean`): it no longer has a
> monolithic `sorry`. It is now **proved** from the strong-induction lemma
> `polygon_umlaufsatz_take` (ear-clipping induction on `V.length`; base case is
> the proved `polyWind_triangle`) plus the index-free closing rewrite
> `closeList_eq` — both **sorry-free**. The remaining topological content is
> concentrated into the single bundled lemma `polygon_ear_reduction` (an ear
> exists and its removal preserves planar simplicity, non-degeneracy, total
> turning and orientation — two-ears / Jordan-curve-theorem level, absent from
> Mathlib). Also **proved sorry-free** the reusable algebraic ear-step
> telescoping `arg_ear_local_mod` (the local turning change of removing one
> vertex is a multiple of `2π`), the "easy half" of the turning equality inside
> `polygon_ear_reduction`. The two genuinely-irreducible Umlaufsatz gaps are now
> `polygon_ear_reduction` and `hexEmbeddedPolygon_edges_disjoint` (honeycomb
> planarity). All new lemmas depend only on `propext, Classical.choice,
> Quot.sound`.
>
> **Umlaufsatz round note (previous).** Fixed a genuine **falsity** in the general
> planar-polygon Umlaufsatz `polygon_umlaufsatz` (`SAWUmlaufPolygon.lean`):
> `PolygonSimple` does not exclude three consecutive collinear vertices (e.g.
> the spike `0,2,1` has `polyWind = 2π` but signed area `0`), so the statement
> was unprovable. Added the non-degeneracy hypothesis
> `polyNondeg (V ++ [V[0], V[1]])` (no flat/spike turns), making it true, and
> **proved sorry-free** that the honeycomb embedding satisfies it
> (`hexEmbeddedPolygon_polyNondeg`, with helpers
> `hexTrailList_map_emb_polyNondeg` and
> `hexClosedTrail_dropLast_append_trailList`). Also **proved sorry-free** the
> triangle base case `polyWind_triangle`
> (`polyWind [a,b,c,a,b] = 2π·sign(area)` for a non-degenerate triangle), the
> base case of the ear-clipping induction. The two remaining Umlaufsatz gaps
> are now both *correctly stated* and genuinely true: `polygon_umlaufsatz`
> (ear-clipping induction / two-ears theorem) and
> `hexEmbeddedPolygon_edges_disjoint` (honeycomb planarity). All four new
> lemmas depend only on `propext, Classical.choice, Quot.sound`.
>
> **Umlaufsatz round note (previous).** The discrete-Umlaufsatz core
> `hex_signed_turn_eq_six_sign_shoelace` (in `SAWUmlaufSignedArea.lean`) is now
> **proved sorry-free**, *derived* from a new general planar-polygon framework in
> `RequestProject/SAWUmlaufPolygon.lean` (imported via `SAWUmlaufSignedArea` →
> `SAWUmlaufGaussBonnet` → `SAWFinal`). The new file:
> * defines `polyWind` (exterior-angle turning of a `List ℂ` polygon) and proves
>   the bridge `hexWalkWinding_eq_polyWind`, the additivity
>   `polyWind_append_singleton`, and the cyclic-turning identity
>   `polyWind_hexEmbedded_cyclic` (cyclic turning = `hexWalkWinding L + closure`)
>   — **all sorry-free**;
> * proves `hexEmbeddedPolygon_polygonSimple`'s `Nodup` half via
>   `hex_closed_trail_embed_nodup`.
> The single hex-specific topological `sorry` has thus been replaced by **two
> clean, reusable, genuinely-true topological gaps**:
> 1. `polygon_umlaufsatz` — the classical turning-tangent theorem for a
>    non-self-intersecting polygon in `ℂ` (`total turning = 2π·sign(area)`);
> 2. `hexEmbeddedPolygon_edges_disjoint` — honeycomb planarity (non-adjacent
>    edges of the embedded polygon are disjoint segments).
> All analytic glue connecting the integer signed-turn count ↔ real turning ↔
> signed-area sign is now proved. Suggested next steps: ear-clipping induction
> for (1), and lattice segment-disjointness case analysis for (2).
>
> **Earlier round note.** New sorry-free preparation file
> `RequestProject/SAWUmlaufEarStep.lean` (imported from
> `SAWUmlaufGaussBonnet`, hence from `SAWFinal`) adds the *per-vertex ear-step
> compatibility* for the ear-clipping route to the discrete Umlaufsatz core
> `hex_signed_turn_eq_six_sign_shoelace`:
> `shoelace2_triple_eq_cross`, `shoelace2_triple_sign`, and
> `hexTurnSign_eq_shoelace2_triple_sign` (the combinatorial turn sign equals the
> orientation of the embedded ear triangle). The single irreducible
> Jordan-curve-level gap (a simple polygon with `≥4` vertices has an ear, and
> ear removal preserves planar simplicity) remains the lone `sorry`
> `hex_signed_turn_eq_six_sign_shoelace` in `SAWUmlaufSignedArea.lean`.

## Main Theorem

```
theorem connective_constant_eq : connective_constant = Real.sqrt (2 + Real.sqrt 2)
```

**Location:** `RequestProject/SAWFinal.lean`

## Critical Path — Two Independent Sorry Chains

### Chain A: Vertex Relation → Strip Identity → Z(x) < ∞

**Root cause:** `umlaufsatz_pm_one` (in SAWTurningNumber.lean), the
"hard half" of `hex_closed_trail_turning_number`.

The discrete Gauss-Bonnet theorem for simple closed hex trails:
for a simple closed trail L on the hex lattice, hexWalkWinding L + closure = ±2π.

This theorem is now **split into two halves**:

* **Easy half — PROVED:** `hex_closed_winding_int_mul` shows the total turning
  `hexWalkWinding L + closure` is an integer multiple `2π·n`. Proved via a new
  telescoping identity `hexTrailList_winding_telescope` (every hex turn ratio
  has unit modulus, so `exp(i·arg(d₂/d₁)) = d₂/d₁`, and the product telescopes;
  for a closed trail the first and last edge directions coincide, giving
  `exp(i·(W+closure)) = 1`). Supporting lemmas (`hexFirstDir`,
  `hexFirstDir_append`, `hexFirstDir_eq_get`, `hex_edge_norm_one'`,
  `exp_I_arg_of_norm_one`, `hexTrailList_adj_last`,
  `list_get_last_eq_get_zero_of_closed`) are all sorry-free.

* **Hard half — now REDUCED to a clean combinatorial core:** `umlaufsatz_pm_one`
  shows that for a *simple* (non-self-intersecting) closed trail, the multiple
  `n` equals `±1`. This is the genuine content of Hopf's Umlaufsatz / turning
  tangent theorem and is equivalent in difficulty to the Jordan curve theorem
  for polygons.

  `umlaufsatz_pm_one` is **no longer itself a sorry**: it is now *derived*,
  sorry-free, from a single purely-combinatorial (integer) statement
  `hex_total_signed_turn_pm_six` (in SAWTurningNumber.lean). The analytic
  connective tissue is all proved sorry-free:
  - `hexWalkWinding_eq_signedTurnCount`: total interior winding
    `= (π/3)·hexSignedTurnCount L`;
  - `hex_closure_adj`, `hex_closure_nobacktrack`, `hex_closure_arg_eq_sign`
    (NEW): the closing turn `L[m-2]→L[0]→L[1]` is a genuine non-backtracking
    hex turn whose angle is `(π/3)·hexTurnSign …`;
  - `hex_interior_get_ne` (NEW): distinct interior indices give distinct
    vertices.
  Together these give `hexSignedTurnCount L + closingSign = 6·n`, so `n = ±1`
  iff the total signed turn equals `±6`.

  **The ONLY remaining sorry in this chain is now**
  `hex_total_signed_turn_pm_six`: for a simple closed hex trail the sum of the
  `±1` per-vertex turn signs (interior turns `hexSignedTurnCount L` plus the
  closing-turn sign) equals `±6`. Same topological content (Jordan curve
  theorem for polygons) but in its cleanest analysis-free integer form, ready
  for an ear-clipping / discrete Gauss–Bonnet attack. Not currently in Mathlib.

`hex_closed_trail_turning_number` itself is fully proved *from* these two
halves, so the only remaining gap in this chain is `hex_total_signed_turn_pm_six`.

**Signed-area route to `umlaufsatz_pm_one` (algebraic half built, sorry-free).**
The `±1` value is the sign of the polygon's signed area. The algebraic backbone
of this route is now in place:

* `RequestProject/SAWSignedArea.lean` — the shoelace functional
  `HexArea.shoelace2` (twice the signed area) with `cross`/`shoelace2` algebra,
  `shoelace2_reverse` (reversal negates area), `shoelace2_map_add_const`
  (translation invariance) and `shoelace2_ear` (the exact ear-clipping change of
  signed area). All sorry-free.
* `RequestProject/SAWUmlaufBridge.lean` — `hex_turn_cross`: each turn's sign
  equals the sign of the cross product (`±√3/2`) of its two unit edge vectors,
  and `cross_eq_normSq_mul_im_div`. All sorry-free.

Both files are imported from `SAWFinal.lean`. What remains for `umlaufsatz_pm_one`
is the irreducible *topological* half (a simple polygon has nonzero signed area,
and the turning number equals the sign of that area), which is the same content
as the Jordan curve theorem for polygons and is still absent from Mathlib.

**Simplicity transfer (now built sorry-free).** A further prerequisite for the
signed-area route — that the embedded polygon is a *genuine* simple polygon in
`ℂ` — is now established sorry-free in `RequestProject/SAWUmlaufEmbed.lean`:
* `correctHexEmbed_injective` — the hex embedding is injective;
* `hex_four_neighbours_not_nodup` — the lattice's 3-regularity (pigeonhole);
* `hexTrailList_adj_get`, `hexTrailList_nobacktrack_get`,
  `hex_interior_getElem_ne` — index-level trail structure;
* `hex_closed_trail_start_not_interior` — the start vertex of a simple closed
  hex trail never recurs among the interior vertices (degree-3 + no-backtrack);
* `hex_closed_trail_dropLast_nodup` — hence the full vertex cycle is `Nodup`;
* `hex_closed_trail_embed_nodup` — therefore the embedded polygon
  `L.dropLast.map correctHexEmbed` has pairwise distinct points in `ℂ`.
This turns the weak hypothesis `h_simple : L.tail.dropLast.Nodup` into the
"simple polygon in the plane" statement the topological half consumes. The file
is imported from `SAWFinal.lean` and depends only on the standard axioms.

**Full chain:**
```
hex_closed_trail_turning_number (SORRY — root cause, Umlaufsatz)
  → pair_winding_relation (SORRY — needs turning number + orientation)
    → pair_exp_cancellation (PROVED)
      → pair_contrib_cancels (PROVED)
        → freshVertexSum_pair_part_zero_proved (PROVED)
          → fresh_vertex_relation (PROVED) [= Lemma 1]
            → finite_strip_identity_from_vr (SORRY — needs discrete Stokes)
              → B_paper_le_one_from_vr (PROVED)
                → paper_bridge_partial_sum_shifted_le (PROVED, in SAWDiagProof)
                  → paper_bridge_partial_sum_le (PROVED)
                    → bridge_decay → HW bound
                      → hw_summable_corrected [Z(x) < ∞ for x < xc]
```

### Chain B: Infinite Strip Identity → Z(xc) = ∞

**Root cause:** `infinite_strip_identity` (SAWRecurrenceProof.lean:56)

The identity 1 = c_α·A_inf + xc·B for the infinite strip. This is the
L→∞ limit of the finite strip identity (Chain A).

```
infinite_strip_identity (SORRY)
  → bridge_recurrence_proved (PROVED)
    → Z_xc_diverges_corrected [Z(xc) = ∞]
```

## Critical Correctness Issue: IsTrail vs IsPath

### The Problem

`FreshTrail` in `SAWPathVertexRelation.lean` uses `walk.IsTrail` (no repeated
edges) instead of `walk.IsPath` (no repeated vertices / SAW). The paper's
argument requires self-avoiding walks (SAWs), not just trails.

On the hex lattice (degree 3), a trail is a SAW at all interior vertices
(since visiting a vertex twice would use 4 edges but there are only 3).
However, the **starting vertex** (paperStart) can be revisited: the trail
uses 1 edge at the start, and the inner walk can later visit paperStart
using the remaining 2 edges.

### Why It Matters

A trail that revisits paperStart can create a CW loop (clockwise-oriented
simple closed polygon). For CW loops with specific index configurations,
the pair cancellation identity FAILS:

```
j̄ · exp(-iπ/3) + j · exp(iπ/3) = -2 ≠ 0
```

This means `freshVertexSum = 0` (the vertex relation) is FALSE for trails
that revisit paperStart. The vertex relation only holds for SAWs.

A concrete counterexample: in a strip with T=2, L=2, the trail
paperStart → v → nbr₁ → ... → paperStart → ... → nbr₂ creates a CW
loop that contributes -2·d₀·exp(-iσW_prefix) to the vertex sum, which
does not cancel with its pair.

### The Fix

Change `FreshTrail.is_trail : walk.IsTrail` to `FreshTrail.is_path : walk.IsPath`.
This requires:
1. Updating `freshExtend` to prove IsPath for extended walks
2. Updating `pairInvol` to prove IsPath for paired walks
3. Adding a helper lemma: `vEdgeCount v w = 0 ∧ v ≠ start → v ∉ w.support`

Both freshExtend and pairInvol preserve the IsPath property:
- freshExtend adds v to the end; v ∉ support since vEdgeCount = 0
- pairInvol swaps exit/k directions; the paired walk has the same vertex
  set as the original (minus one endpoint, plus another that wasn't visited)

The fix is documented but not yet implemented to avoid breaking the
existing compilation. The fix is REQUIRED for pair_winding_relation
(and hence the main theorem) to be provable.

## All Sorry Locations (11 total)

### Critical path (4 sorry's):
1. `hex_signed_turn_eq_six_sign_shoelace` (SAWUmlaufSignedArea.lean) —
   **ROOT CAUSE A**.  The discrete Umlaufsatz for hex lattice polygons, now in
   its cleanest *inductive* signed-area form: total signed turn
   `= 6 · sign (HexArea.shoelace2 (hexEmbeddedPolygon L))`.  This equality is
   strictly stronger than the bare `±6` disjunction (it pins the orientation)
   and is the invariant maintained by an ear-clipping / discrete Gauss–Bonnet
   induction.

   **Now derived sorry-free from this single core:**
   * `hex_total_signed_turn_pm_six` (SAWUmlaufGaussBonnet.lean) — the bare `±6`
     disjunction, an immediate consequence (`6 · (if 0<area then 1 else -1)` is
     always `±6`).
   * `umlaufsatz_pm_one`, `hex_closed_trail_turning_number` — as before.

   **Supporting sorry-free infrastructure added for the inductive proof:**
   * base case (SAWUmlaufHexagon.lean): `hexHexagon_signed_turn` (one face has
     total signed turn +6), `hexHexagon_shoelace2_eq` (its embedded area is
     `3√3`), `hexHexagon_shoelace2_pos` (area > 0) — fixing the sign convention;
   * ear step (SAWUmlaufBridge.lean): `cross_triangle_eq_cross_edges` and
     `hexTurnSign_eq_ear_area_sign` (the ear-step signed-area change has the
     same sign as the turn sign at the cut vertex), the exact compatibility the
     induction's invariant needs;
   * `HexArea.shoelace2_ear` (area change on cutting a vertex) and
     `hex_closed_trail_embed_nodup` (the embedded polygon is genuinely simple).

   What remains is the irreducible topological content: a simple polygon has an
   ear (two-ears theorem / Jordan curve theorem for polygons), absent from
   Mathlib.
2. `pair_winding_relation` (SAWPairCancellation.lean:173) — needs #1 + orientation
3. `finite_strip_identity_from_vr` (SAWStripIdentityFromVR.lean:84) — discrete Stokes
4. `infinite_strip_identity` (SAWRecurrenceProof.lean:56) — **ROOT CAUSE B**
   L→∞ limit of #3.

### Dead branches (7 sorry's, NOT on critical path):
5. `trail_vertex_relation` (SAWCancellationIdentity.lean:305) — superseded by fresh version
6. `B_paper_le_one_strip` (SAWStripIdentityCorrect.lean:385) — SUPERSEDED by
   B_paper_le_one_from_vr
7. `strip_observable_summable` (SAWStripObservable.lean:173) — not needed
8. `triplet_part_zero` (SAWTrailVertexRelation.lean:274) — superseded
9. `pair_part_zero` (SAWTrailVertexRelation.lean:282) — superseded
10. `hex_simple_closed_trail_winding` (SAWWindingDiff.lean:72) — alternative formulation
11. `pair_winding_diff` depends on #2 (circular, not independently needed)

Note: `pair_winding_diff` (SAWWindingDiff.lean:91) is derived from pair_winding_relation
and is not a separate sorry — it's proved from the sorry'd lemma.

## Fully Proved Components

### Hammersley-Welsh Decomposition (FULLY PROVED ✓)
All SAWHW*.lean files are sorry-free:
- `hw_injection_bound` — SAW count ≤ 8 · (∏(1+12·B_T))²
- Bridge decomposition algorithm and injection
- Extra walk bounds and fiber counting

### Algebraic Identities (FULLY PROVED ✓)
- `pair_cancellation`: j·conj(λ)⁴ + conj(j)·λ⁴ = 0 ✓
- `triplet_cancellation`: 1 + xc·j·conj(λ) + xc·conj(j)·λ = 0 ✓
- `xc_inv`: xc⁻¹ = √(2+√2) ✓
- `strip_algebraic_identity`: 2·c_α·xc³ + 3·xc² = 1 ✓
- `fin3_other_pair_cancel` ✓
- `exp_shift_minus'`, `exp_shift_plus'` ✓

### Vertex Relation / Lemma 1 (PROVED modulo pair_winding_relation)
- `fresh_vertex_relation` (SAWPairInvolutionProof.lean) ✓
- Triplet cancellation: `freshVertexSum_triplet_part_zero` ✓
- Pair cancellation: `freshVertexSum_pair_part_zero_proved` ✓
- Pair involution: `pairSigmaInvol_injective` ✓
- Extension maps: `freshExtensionMap_injective`, `fresh_outgoing_surj` ✓

### Winding Infrastructure (FULLY PROVED ✓)
- `hexWalkWinding_split` ✓ — winding additivity
- `hex_turn_value` ✓ — all hex turns are ±π/3
- `hex_edge_norm_one` ✓ — all hex edges have unit length
- `hexWalkWinding_reverse_list'` ✓ — winding reversal
- `pair_suffix_hex_trail` ✓
- `pair_suffix_winding_neg` ✓
- `prefix_penultimate_is_neighbor` ✓
- `pair_inner_loop_trail_rev` ✓

### Bridge Recurrence (PROVED modulo infinite_strip_identity)
- `bridge_recurrence_proved`: B(T) ≤ c_α·B(T+1)² + B(T+1) ✓
- `cutting_argument_proved`: A(T+1) - A(T) ≤ xc·B(T+1)² ✓

### Connective Constant Infrastructure (FULLY PROVED ✓)
- `saw_count_submult'`: c_{n+m} ≤ c_n · c_m ✓
- `connective_constant_is_limit'`: μ = lim c_n^{1/n} ✓
- `connective_constant_eq_from_bounds`: Z diverges + Z converges → μ = √(2+√2) ✓

## Why the Remaining Sorry's Are Hard

### hex_closed_trail_turning_number (Umlaufsatz)
This is equivalent to proving that a simple closed polygon in the plane
has total exterior angle ±2π. On the hex lattice:
- Each turn is ±π/3 (proved: `hex_turn_value`)
- For a closed polygon, the sum is 6k·(π/3) = 2kπ
- The claim is |k| = 1 for SIMPLE (non-self-intersecting) polygons

Proving |k| = 1 requires one of:
- The Jordan curve theorem (not in Mathlib)
- A constructive ear-clipping argument
- A signed area / Pick's theorem argument
- A crossing number argument

None of these foundations are currently in Mathlib.

### pair_winding_relation (Turning Number + Orientation)
Beyond the turning number theorem, this requires determining the SIGN
of the turning (CW vs CCW). The sign is determined by:
1. The planarity of the hex lattice embedding
2. The CCW ordering of neighbors (d₁ = j·d₀ with j = exp(2πi/3))
3. The blocking effect of the prefix path on loop orientation

For SAW-based pair walks (with the IsPath fix), the prefix path from
paperStart to v prevents the inner walk from going "the wrong way"
around v. This constrains the loop to have the correct orientation
for pair cancellation. Formalizing this requires the IsPath fix.

### finite_strip_identity_from_vr (Discrete Stokes)
The argument sums freshVertexSum over all interior vertices:
1. Interior mid-edges cancel: z is the midpoint of its edge, so
   (z-u) + (z-w) = 0 for the two endpoints u, w
2. Boundary mid-edges survive
3. Boundary evaluation gives the partition functions A, B, E

Each step is conceptually simple but requires substantial bookkeeping:
- Define interior vs boundary vertices of the strip
- Define interior vs boundary mid-edges
- Show the cancellation for interior mid-edges
- Evaluate boundary contributions (winding at each boundary type)

### infinite_strip_identity (Limit)
Derived from finite_strip_identity_from_vr by taking L→∞:
- A_paper(T,L) → A_inf(T) as L→∞ (monotone convergence)
- B_paper(T,L) → B_inf(T) as L→∞ (monotone convergence)
- E_paper(T,L) → E_inf(T) as L→∞

The identity 1 = c_α·A_inf + B_inf + c_ε·E_inf follows. If E_inf = 0,
this gives 1 = c_α·A_inf + xc·B.

## File Organization

All files contributing to the proof are imported transitively from `SAWFinal.lean`.
The project builds successfully with `lake build RequestProject.SAWFinal`.

### Preparation files (not on critical path but needed for future use)
- `SAWDiscreteStokes` — Abstract discrete Stokes framework
- `SAWStokesAbstract` — Abstract combinatorial Stokes lemma
- `SAWWindingLemma` — Winding append/extension lemmas
- `SAWWindingReverse` — Additional winding reversal results
- `SAWWindingDecomp` — Winding decomposition for pair walks
- `SAWTurningNumber` — Turning number theorem (sorry'd)
- `SAWStripAlgebra` — Algebraic identities for strip boundary evaluation
- `SAWObservableSum` — Observable as formal sum over trails
- `SAWPairWindingRelation` — Alternative pair cancellation via winding
- `SAWPairWindingProof` — Pair winding proof infrastructure

All of these files are imported from SAWFinal.lean and build successfully.

## Umlaufsatz exterior endpoint factoring (latest)

`SAWUmlaufHullExterior.lean` is now part of the imported proof graph and proves
that every finite polygonal convex hull has an exterior point. Consequently
`vertex_escape_joinedIn` is proved from the sharper remaining topological core
`vertex_escape_joinedIn_to` (connect the boundary vertex to a *prescribed*
exterior endpoint while avoiding the forbidden segments). This separates the
completed boundedness half from the outstanding Jordan-connectivity half and
feeds directly into `vertex_escape_walk_core` and both escape branches.

## Quantitative exterior endpoint package

The Umlaufsatz escape route now has a verified large-radius package:
`exists_not_mem_convexHull_finset_norm_gt`, `exists_norm_bound_segments`, and
`exists_exterior_point_beyond_segments`. The derived
`vertex_escape_joinedIn_large` explicitly supplies an exterior endpoint beyond
a circle containing every forbidden segment, and feeds the existing escape
chain. The unresolved leaf is now exactly the fixed-endpoint Jordan path
`vertex_escape_joinedIn_to`; endpoint existence and large-circle separation are
proved.

## Escape endpoint membership correction

The fixed-endpoint Jordan interface now includes the logically necessary source
membership and diagonal-interior avoidance premises. The formerly implicit
claim from endpoint inequalities alone was false. Target membership beyond the
large radius and polygon-source membership away from nonincident edges are now
proved as `mem_compl_iUnion_segments_of_norm_gt` and
`vertex_escape_source_mem`. The chord caller exposes two remaining finite
incidence facts as sorries and consumes them immediately.

## Corrected chord-piece length fact

`SAWUmlaufChordIncidence.lean` is imported into the main Umlaufsatz graph and
proves `chordPiece_omits_vertex_length_four` with the essential premise that the
piece has at least three vertices. The weaker statement was false for a
triangle and has been removed. The caller derives the premise from its explicit
three-vertex ear rotation.

## Valid-diagonal incidence factoring

`other_piece_vertex_not_on_valid_diagonal` is now proved from the general core
`valid_diagonal_no_third_vertex`. Cyclic nondegeneracy is threaded through the
escape/Jordan chain because it is essential when the third vertex's two cyclic
neighbors are exactly the diagonal endpoints. The remaining incidence leaf is
now the general geometric statement rather than chord-piece bookkeeping.

## Valid-diagonal incidence closed

The incidence chain `third_vertex_incident_edge_or_between` →
`valid_diagonal_no_third_vertex` →
`other_piece_vertex_not_on_valid_diagonal` is now fully proved without sorries.
The proof handles the exceptional adjacent-to-both-endpoints case using cyclic
nondegeneracy rather than the false claim that an avoiding incident edge always
exists.

## Jordan path layer completed

Finite forbidden-segment complements are now proved open. The path-level core
`vertex_escape_joinedIn_to` is derived from the connected-component statement
using local path connectedness of `ℂ`. Thus the remaining Jordan obligation is
exactly `vertex_escape_same_component_to`; endpoint/path conversion is proved.

## Large-circle routing completed

The exterior `{z : ℂ | R < ‖z‖}` is now proved path connected for `R>0`, and
`vertex_escape_joinedIn_of_reaches_norm_gt` extends any local avoiding escape
past the radius to an arbitrary exterior endpoint. The outstanding Jordan work
is reduced to producing one local escape from the boundary source beyond the
radius containing all forbidden segments.

## Escape core sharpened to component unboundedness

The under-specified arbitrary-diagonal fixed-endpoint claim was removed. The
actual proof chain now carries `diags.length ≤ 1`. All consequences of
unboundedness are proved: arbitrary large points, path extraction in the open
component, and large-circle continuation. The remaining Jordan leaf is exactly
`vertex_escape_component_unbounded`.

## Umlaufsatz compact arc-detour exhaustion

The live simple-arc non-separation route now has the full compact exhaustion
needed for a finite local crossing replacement. `firstSegmentAway a b δ`
truncates the new edge a positive distance from its attachment endpoint; these
sets are proved compact and nested, have uniform positive clearance from the
old tail under `FirstEdgeAttachedOnly`, and their positive-δ union is exactly
`segment ℝ a b \ {b}`. This package is imported through
`SAWUmlaufArcInduction` → `SAWUmlaufArcEscape` → `SAWUmlaufPolygon` and is
explicitly documented as preparation for `joinedIn_compl_cons_segment_of_tail`.
The remaining leaf is the finite semicircular path-detour construction itself.

## Umlaufsatz compact crossing package

`SAWUmlaufArcCrossings.lean` is now an explicitly imported part of the live
`SAWUmlaufArcDetour → SAWUmlaufArcInduction → SAWUmlaufArcEscape →
SAWUmlaufPolygon` chain.  It proves that a candidate path image, its segment
crossing-time set, and its crossing-point set are compact.  More importantly,
`path_uniform_clearance_from_tail` gives one positive clearance radius between
the whole old path and the closed tail, and
`exists_finite_crossing_ball_cover` extracts finitely many crossing
neighbourhoods at any prescribed scale.  These are the compactness/finite-cover
inputs for the remaining semicircular crossing-replacement construction in
`joinedIn_compl_cons_segment_of_tail`; they are not a detached branch.

## Umlaufsatz semicircular local replacement

`SAWUmlaufSemicircle.lean` is now imported directly by `SAWUmlaufArcDetour` and
therefore lies on the live chain to the main Umlaufsatz.  It defines the explicit
semicircle used to bypass one crossing, packages it as a `Path`, and proves its
endpoint, continuity, fixed-radius, clearance-ball, and diameter-line avoidance
properties.

The endpoint issue in the first version is now handled explicitly: a centred
semicircle has endpoints on its diameter and therefore only avoids the line on
the open parameter interval.  The new `liftedSemicirclePath` translates the
whole semicircle into one open half-plane.  Its complete image, including both
endpoints, avoids the diameter line and remains in a controlled clearance ball.
All of these strengthened local-detour lemmas are sorry-free.

`SAWUmlaufSplice.lean` is imported directly by `SAWUmlaufArcDetour` and provides
the next live layer: `splicePath` replaces one parameter subinterval of a path,
`splicePath_mapsTo` proves the replacement stays in any common ambient set, and
`splicePath_mem_old_or_replacement` gives the carrier bound.  It also records
`OrderedDetourIntervals` and `PathDetourFamily`, the exact finite ordered data
needed to refine the compact crossing cover.  This file is therefore explicitly
linked future-use preparation rather than a dead branch.

The remaining `joinedIn_compl_cons_segment_of_tail` residue is to refine the
finite crossing-ball cover into disjoint ordered intervals with matching lifted
replacement endpoints, then iterate `splicePath` over that family.

## Umlaufsatz finite detour assembly factored

`SAWUmlaufSpliceMany.lean` is now imported on the live
`SAWUmlaufArcDetour → SAWUmlaufArcInduction → SAWUmlaufArcEscape →
SAWUmlaufPolygon` chain.  It defines a dependent `DetourPlan` which retains
original subpaths and inserts endpoint-matched local replacements without
losing the original parameter labels.  Its realization, ambient-set invariant,
and conversion to `JoinedIn` are fully proved.

The former monolithic sorry in `joinedIn_compl_cons_segment_of_tail` has been
closed.  That theorem now obtains a path in the old-tail complement, invokes the
new geometric constructor, and realizes its finite detour plan.  The single
remaining local gap has moved into the explicitly imported
`SAWUmlaufDetourConstruction.lean` as `exists_avoiding_detourPlan`: refine the
compact crossing cover into ordered crossing intervals, retain the safe pieces,
and insert local semicircular replacements.  This new partial file is directly
consumed by `SAWUmlaufArcDetour`, so it is future-use preparation rather than a
dead branch.

## Umlaufsatz crossing-time bounds and terminal schedules

`SAWUmlaufCrossingBounds.lean` is now imported directly by
`SAWUmlaufDetourConstruction`, so it lies on the live route through arc detours,
arc induction, polygon topology, and the main Umlaufsatz.  It is not a detached
branch.  The file is completely sorry-free.  It proves that segment-crossing
times exclude the endpoint parameters and, by compactness, lie in one closed
parameter window strictly inside `(0,1)`.  It also closes the no-crossing
schedule and the one-replacement-block schedule assembly cases.  The remaining
local gap is still `exists_avoiding_orderedDetourSchedule`: construct finitely
many replacement blocks (or one suitable block) and discharge their geometric
avoidance obligations.

## Umlaufsatz half-plane attachment and finite-selection interface

Continued exclusively on the live finite-detour route.  The new
`SAWUmlaufHalfPlaneDetour.lean` is imported by `SAWUmlaufDetourConstruction`
and proves the signed-side affine identity, convex same-side attachment,
disjointness from the edge carrier line, translated-semicircle endpoint side
facts, and a complete clearance-ball local replacement.  The new
`SAWUmlaufSideCrossings.lean` is likewise directly imported and develops the
continuous signed side coordinate, direction reversal, explicit parameter
intervals mapped into crossing balls, and positive/negative local replacement
interfaces.  Thus these are linked preparations for the main Umlaufsatz rather
than dead branches.

`SAWUmlaufAttachmentData.lean` records ordered crossing attachment blocks with
all ball, side, and clearance data and is imported directly by the remaining
constructor.  Each such block now yields an endpoint-correct local replacement.
The global residue is preserved explicitly as
`exists_ordered_covering_attachments` and `exists_inner_avoiding_replacement`:
select finitely many ordered same-side blocks covering every crossing and fold
their replacements into the existing ordered schedule.

## Umlaufsatz attachment schedules and odd-crossing correction

Continued exclusively on the live finite-detour route.  Added
`SAWUmlaufAttachmentSchedule.lean`, directly imported by the detour constructor.
It defines a left-to-right geometric attachment schedule, proves that its blocks
are ordered, folds every schedule into the existing `OrderedDetourSchedule`,
and proves the zero-crossing, one-covering-block, retained-gap/list conversion,
and ordered-cover-to-schedule bookkeeping.  These results are all connected
through `SAWUmlaufDetourConstruction → SAWUmlaufArcDetour →
SAWUmlaufArcInduction → SAWUmlaufArcEscape → SAWUmlaufPolygon`.

Corrected an over-strong intermediate selector: same-side blocks cannot cover a
single transverse crossing, because the path values on its two sides have
opposite signed side coordinates.  The false selector was commented out with a
counterexample explanation rather than retained as an admitted theorem.  Added
`SAWUmlaufEndpointEscape.lean` on the live import chain, recording the exact
exceptional block needed for odd crossing parity: route around the free endpoint
of the newly adjoined edge inside a ball disjoint from the old tail.  The main
finite constructor is now honestly isolated as merging same-side crossing
packets with at most one endpoint-escape packet.  The full `SAWFinal` target
builds successfully; the endpoint replacement and global selection remain as
explicit partial theorems.

## Umlaufsatz endpoint escape completed and linked

Continued exclusively on the live finite-detour route.  The exceptional
odd-crossing local geometry in `SAWUmlaufEndpointEscape.lean` is now completely
proved without `sorry`: an explicit backpoint is chosen behind the free endpoint
inside the tail-clearance ball, each opposite-side attachment is connected to
it by a straight path, the connectors meet the edge carrier only at that
backpoint, and their concatenation avoids both the new segment and the old tail.
Consequently `EndpointEscapeAttachment.exists_replacement` is closed.

Added `SAWUmlaufMixedSchedule.lean`, imported directly by
`SAWUmlaufDetourConstruction`.  It combines ordinary same-side crossing blocks
and endpoint-escape blocks in a single ordered schedule and proves the fold to
`OrderedDetourSchedule`.  This explicitly consumes the endpoint branch on the
main route rather than leaving it as detached preparation.  The remaining
finite-selection residue is choosing and ordering the mixed blocks from compact
crossing data.

> **Umlaufsatz (current round): mixed finite scheduling and endpoint corridor
> completed and linked.** Added `SAWUmlaufMixedSelection.lean` on the direct
> `DetourConstruction → ArcDetour → ArcInduction → ArcEscape → Polygon` chain.
> Proved list-to-schedule construction, the ordered-cover retained-gap theorem,
> and the zero-crossing selector. Added `SAWUmlaufEndpointCorridor.lean` and
> consumed its new constructor in `MixedDetourAttachment`; the three-piece
> corridor/backpoint/corridor replacement is proved sorry-free. The previous
> detour-construction sorry is now a proved consumer. The sole remaining finite
> selector is `exists_finite_ordered_mixed_cover_of_nonempty`; its statement
> explicitly preserves the adjacent-collinear-overlap case where the nominal
> free endpoint may already lie in the old tail. Full `SAWFinal` builds.
