# Finite radial observations, problem 326

All declarations in this note are in `ProofAtlas.FPP.Lattice`. The references
use the second manuscript. The direction vector is `diamondPoint s`, with
coordinates `((1+s)/2,(1-s)/2)`. Theorem 1.2 concerns the *gauge* at this
point. The radii along those rays are reciprocals of the entries.

## Section 6.1, path length in Lemma 6.1

The proof gives the needed estimate directly, without taking Kesten's
proposition as a hypothesis. The simple paths used below are the finite
search paths in `Paths.lean`. The search removes each visited vertex before
the next recursive search. Finite passage times can be minimized among
these paths.

* `Animal.lean`, `Animal.search_facts` and `Animal.walked_insert`.
  A path of length m visits m+1 vertices. After replacing each vertex by
  the index of its cell of side ℓ, the set T of visited cells is visited
  by a walk of length 2|T| starting at zero, using the step set for H=4.
  At first discovery of a new cell insert a two-step excursion from an
  adjacent old cell. This avoids any assumption that the original coarse
  walk visits each cell just once. Splitting the path at the nonzero edges
  leaves at most one more zero-connected piece than the number of these
  edges.
* `Animal.good_link_short`, `Animal.charge_cells`,
  `Animal.length_or_rare`. In a good cell a zero link cannot reach a point
  at distance 4ℓ. Thus each representative of a zero-connected piece
  accounts for at most 121 good cells. Unless half or more of T is bad,
  the path length is at most 242ℓ² times one plus the number of nonzero
  edges. In the exceptional event it is at most kℓ² for k=2|T|.
* `Kesten.lean`, `Animal.uniform_window`. Replace weights below a by zero
  and the others by one. For every law with mass below a at most ρ, the
  zero-crossing probability is controlled by subcritical exponential decay
  for Bernoulli ρ. A common ℓ makes that probability at most
  (4 · 121)⁻⁴⁸⁴. Applying the earlier independent-color walk bound gives
  probability at most 2⁻ᵏ for the exceptional event at index k.
* `Animal.envelope` and `kesten`. The sum over k of k times the indicator
  of a measurable hull of the exceptional event has finite mean uniformly
  in the law. Together with a times the number of edges of weight at
  least a being bounded by the path cost, this gives
  `length ≤ C * cost + R` almost surely, for all boxes, endpoints and
  search paths simultaneously. Here R is nonnegative and integrable with
  mean at most C. This bound suffices for the resampling comparison.
  The remaining proof of `labelled_lipschitz` is mapped in
  [detours.md](detours.md).

## Section 6.1, Theorem 1.2 upper bound

| Step | Module | Lean declaration |
| --- | --- | --- |
| Concentration on a finite set of cardinality at most k | Atoms | `FewAtoms` |
| Remove zero labels. Express the law as an exact positive finite sum of Dirac measures | Atoms | `Atoms.labels_of_few`, `Atoms.few_of_labels` |
| Countable cover by the subcritical patches of Lemma 6.1 | Atoms | `Atoms.small_mass`, `Atoms.exists_patch`, `Atoms.few_iff` |
| Homogeneous gauge agrees with the time constant on the entire plane | AtomData | `gauge_limitShape` |
| Remove the first probability and bound the distortion of reinserting it | AtomData | `Atoms.addProb_dropProb`, `Atoms.dist_addProb_le` |
| Exact chart cover of any d-coordinate image | AtomData | `Atoms.observations_eq` |
| Hausdorff dimension on a chart with j+1 labels is at most 2j+1 | Dimension | `Atoms.dimH_graph_le` |
| Countable stability and the ambient dimension bound | Dimension | `dimH_observations_le`, `dimH_radialData_le` |
| Zero d-dimensional volume when d is greater than 2k−1 | Dimension | `volume_radialData_eq_zero` |
| Dense complement, even after adjoining the zero profile | Dimension | `dense_compl_observations_zero` |

The countable cover uses one index n to make the location bound grow, the
probability floor and the small-weight threshold shrink, and the allowed
mass below the threshold increase to the bond threshold. Continuity from
above of each law gives membership for all sufficiently large n. Rational
values of the upper mass bound are unnecessary here. The domain of each
chart is a subset of a product of two real coordinate spaces of dimensions
j+1 and j. The Lipschitz bound on the restricted domain follows from
`labelled_lipschitz` and `Atoms.dist_addProb_le`. No assertion about the
regularity of the observation map outside this domain is used.

The upper bound applies to arbitrary sampling points, including repetitions.
The matching lower bound and box assertions use the constructions in §6.3 below.

## Section 8, compactness and exclusion

`CompactAtoms.lean` proves compactness by retaining both a list of k scaled
locations and a normalized law. The condition that the law be concentrated
on the list is closed. Indeed, if a point in the limiting support lies
outside the list, disjoint neighborhoods separate that point from the
finitely many locations. The Portmanteau inequality forces nearby laws to
give positive mass to the neighborhood missing all nearby locations. This
proves `Atoms.incidence_closed`. Compactness of the normalized law family and
the location cube gives `Atoms.incidence_compact`. The equivalence
`Atoms.incidence_iff` includes repeated or unused entries.

For any positive bound M, `boundedData_eq` identifies the observation
vectors of laws supported on at most k points in [0,M], with zero adjoined,
as the rescaled image of this compact set with zero adjoined. The proof
uses `planeTime_eq_zero_of_supercritical` at and above the bond threshold.
Joint continuity on normalized laws yields `boundedData_compact`.
Theorems `boundedData_dimH_lt`, `dense_compl_boundedData` and
`boundedData_avoid_box` show that every nonempty open target set in more
than 2k−1 coordinates contains a closed box of positive side lengths
avoiding all these laws. This applies in particular to M=k and d=2k.

`FewAtoms.eventually_bounded` shows that every finite competitor appears
in all sufficiently large stages. The theorem `no_finite_competitor`
therefore needs separation only along an unbounded subsequence of stages.
This proves the obstruction in §8. The existence, interpolation and
effectivity of a separating family are separate assertions.

## Section 6.2, oriented survival and the upper endpoint

In `Contour.lean`, `Contour.Reach` includes a vertex upon arrival, then
tests the appropriate outgoing bond before each forward step.
`GoodReach` is the version testing the same event for either step.
Failure to reach some level implies a finite set of reachable sites by
`Contour.reach_finite`. For this set the south side of the origin square
is always a boundary edge. This follows because no reachable site has
negative second coordinate. The argument therefore uses an anchored
contour without a separate choice of exterior component.

`Contour.local_turn` and `Contour.advance_facts` prove the transition
rule on directed boundary edges and its left inverse. At a corner where
four boundary edges meet the rule turns left. The map permutes a finite
set of oriented edges. The minimal positive period of the anchored edge
gives `Contour.circuit_exists` and `Contour.reach_circuit`. An edge never
occurs twice in this circuit. Repeated vertices cause no difficulty.

In `Peierls.lean`, summing the increments of y−x around the closed walk
gives `Contour.marks_twice`. Exactly half of its m edges cross forward
bonds leaving the reached set. They are distinct by
`Contour.orient_injective` and `Contour.faults_twice`. Each such bond has
failed by `Contour.faults_bad`. A union bound over at most 4ᵐ step words
and the geometric sum give `Contour.bond_peierls`, valid whenever all
simultaneous failures of k distinct bonds have probability at most
256⁻ᵏ. The site version `peierls` uses at most two forward bonds per site
and accepts any field with joint failure probability bounded by
`contourRate` raised to the number of sites, with
`contourRate = (1/32)^4`. No independence is assumed beyond this estimate.
The latter theorem is applied to the mesh in `Cone.lean`.

The coarse map in `Endpoint.lean` uses n=m−1 and sends (i,j) to
(mi+(m−1)j,j). At each site test the m eastward edges and the northward
edge at the tip after m−1 east steps. These m+1 bonds supply both
coarse steps. Distinct sites test disjoint bond sets by
`Oriented.Coarse.bonds_disjoint`. This removes the need for auxiliary
flags. The failure probability is at most (m+1)(1−p).
`Oriented.Coarse.embed` and `Oriented.Coarse.long` transport survival to
arbitrarily long open paths at speed at least 1−2/m. The results are
`Oriented.near_axis_contact`, `contactThreshold_lt_one` for all 0≤s<1,
and `Oriented.example_near_axis_contact` for the middle direction of §9.1.

## Section 6.3, Theorem 1.2 lower bound and box assertion

`SlotOrder.lean` completes a shorter list to the required cardinality
using the infinite set [0,1], sorts it and transports it to the jump
coordinates. This is `Layers.complete_slots`, using
`contactThreshold_strict` at both endpoints as well. Projecting any
prescribed vector by `Layers.BoxRealized.project` fills unused coordinates
with the lower endpoint of the target box before applying the realization
theorem. The two laws may be different and attain exactly the same data.

`SharpDimension.lean` proves `radial_box` from `Layers.open_box`. This
includes the closed box, hence its nonempty open interior, in the original
order of the samples. The theorem `RadialBox.dimH` applies the
finite-dimensional open-set formula. For arbitrary d the first
min(d,2k−1) samples give a lower bound on dimension by
`radialData_project_dimH_le`, since coordinate restriction is 1-Lipschitz.
Combining this with the upper bound gives the full equality
`dimH_radialData`.

## Rational evaluation

`RationalEval.lean` gives `ratSnap` and `rationalEval` using integer and
rational arithmetic. Rounding a rational unit direction agrees exactly
with the direction grid in the proof of Theorem 1.1.
`rationalEval_error` bounds the absolute error at the original direction
by the computed `errorRat` of the chosen positive level.
`rationalEval_error_bracket` gives the same bound for any normalized law
between the decoded profile and the decoded upper table in every direction.

## Section 6.4, terminating search for a rational box

The executable entry point is `Lattice.rationalBox k S ε` with proofs
that k is positive, S has distinct rational samples in [0,1], the sample
count d is at most 2k−1 and ε is a positive rational. It returns a function
from `Fin d` to pairs of rationals in the original sample order.
`rationalBox_spec` proves the nondegeneracy of all intervals and both
realization properties for every vector in the resulting closed box.

The search simultaneously refines the candidate inputs and the table
accuracy. It uses a common mesh of denominator n for all signed parameters
and evaluates the resulting laws at level 2n. Thus any positive integer n
can be used once the candidates are on that mesh.

| Module | Theorems and algorithm |
| --- | --- |
| BinCounts | `Bins.counts` and `Bins.atomic_map` assign exactly 2(2n)⁷ copies to each of n equiprobable entries. The proof splits (0,1] into consecutive half-open intervals and preserves the endpoint convention. |
| RationalLayers | `Layers.Mesh.codeCounts`, `atom_eq`, `atomic_eq`, `counts_mem` and `data_scaled` identify the decoded table law exactly as the input law at half the passage times. The atom cap follows from checking the total height at the highest corner. |
| FaceValues | `estimate_error` normalizes the direction using (1,(1−s)/(1+s)). The factor from the direction and time rescaling is 1+s, so the error is at most twice the computed error at level 2n. |
| FaceValues | `pass` uses the upper bound on each low face and the lower bound on its opposite high face. The two vertices are enough by monotonicity. `pass_sound` applies `Layers.realize_vertices` to the closed middle thirds of the strict gaps. No contact threshold comparisons occur in the test. |
| BoxStage | `BoxSearch.stage` searches all signed integer corners in [−n,n], rational completions in the finite coordinate list, and maps selecting the requested samples. `stage_sound` projects the two simultaneous realizations. `complete` constructs a rational sorted completion for the termination proof. |
| BoxSearch | `BoxSearch.ordered_stage` uses `Layers.Mesh.plan_sequence` and the vanishing tolerances to prove that **every sufficiently large** stage succeeds. `BoxSearch.terminates` supplies the proof for the natural-number search. `rationalBox` takes the first successful stage and selects the lexicographically least endpoint list. |

The search may examine enormous finite sets. The proof supplies termination
with exact rational arithmetic and makes no efficiency claim. The analytic
face estimates, joint smoothing argument and inward grid approximation are
mapped in [finite-layers.md](finite-layers.md).

## Radii themselves

`RayRadius.lean` defines `rayRadius` as the supremum of the nonnegative
multipliers of v(s) inside the limiting body. The direction has unit
taxicab norm, so this definition uses the parametrization of Theorem 1.2.
`rayRadius_isGreatest` and `rayRadius_eq` identify it as the attained
positive reciprocal of the gauge. Coordinatewise inversion is
differentiable on each image. Applying the Hausdorff-dimension inequality
both ways gives `dimH_radiiData_eq` and `dimH_radiiData`.

`RadiusBox.lean` proves `inverse_box`. The minimum endpoint vector of a
closed gauge box is realized by an admissible law, so every minimum is
positive and interval inversion exchanges the endpoints.
`radii_box` gives the positive closed box for the two families.
`rationalRadiiBox` and `rationalRadiiBox_spec` give the executable
rational version and its proof.

## High-density example

`Diagonal.lean`, `Oriented.survives_pos`, specializes the bond estimate to
the independent product field at p≥1−2⁻⁸. The two forward orientations
give distinct unordered bonds, so the finite intersection bound follows
by independence. For an endpoint reached at time n, averaging the endpoint
with its coordinate swap yields a lower bound by n times the diagonal
gauge. Uniform convergence of the passage times supplies the reverse
inequality at arbitrarily large times. This gives
`Oriented.diagonal_contact` and `Oriented.example_diagonal_contact` for
P=1−2⁻⁹ in §9.1.
