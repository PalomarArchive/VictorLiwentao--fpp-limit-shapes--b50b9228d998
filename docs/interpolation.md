# Countable radial interpolation for problem 326

[Theorem 1.3 in the second paper](../fpp-shapes.tex)
is proved by
[`ProofAtlas.FPP.Interpolation.infinite_interpolation`](../ProofAtlas/FPP/InfiniteInterpolation.lean).
The theorem takes a strictly decreasing sequence of sector coordinates
starting at most at 1, tending to a nonnegative real number, and any
positive real tolerance. Lean starts the indexing at 0. It constructs a
closed interval of positive length strictly inside the allowed window
for each coordinate. For **every** point of their product there is a
single admissible i.i.d. law realizing all its values. The support bound
is given as an almost-everywhere statement on the closed interval.
The law depends continuously on the entire sequence in the weak topology.

The data are values of the time constant at
`diamondPoint s = ((1+s)/2,(1-s)/2)`. Their reciprocals are the radial
factors. The contact equivalence is quantified over the paper's
fundamental sector `0 ≤ s ≤ 1`. The map to
`TopologicalSpace.NonemptyCompacts Plane` sends the law to its actual
unit ball and is a closed embedding for the Hausdorff metric. The final
conjunct records a homeomorphism from the product of unit intervals and
a closed embedding of that Hilbert cube. The [shape theorem](almostsure.md)
identifies the balls with almost-sure limit shapes.

## Proof map

| Paper | Lean declarations | Argument checked |
| --- | --- | --- |
| §6.2, minimum atom | [lawTime_weighted, lawTime_compare](../ProofAtlas/FPP/Comparison.lean), [contact_iff_twoPoint](../ProofAtlas/FPP/Contact.lean) | Couple all edges using one product field. Joint concavity follows from taking infima over common paths. Bounded laws with the same mass at one have identical contact sets, even if other edge values accumulate at one. |
| §6.2, contact intervals | [contactThreshold_spec, twoPoint_contact_iff](../ProofAtlas/FPP/Thresholds.lean), [diamond_contact](../ProofAtlas/FPP/ContactCriterion.lean) | Use the least probability giving contact at a fixed direction. This threshold is attained and strictly increasing, with Lipschitz constant 1. |
| §6.2, speed input | [rightScore_upper](../ProofAtlas/FPP/RightUpper.lean), [rightLimit_of_contact](../ProofAtlas/FPP/RightConvergence.lean), [contactThreshold_strict](../ProofAtlas/FPP/Cone.lean) | A finite grid of translated origins reduces the upper tail from a half-line to the uniform shape theorem. The [mean lower bound](../ProofAtlas/FPP/ContactLower.lean) then gives convergence in probability at the maximal contact direction. The block construction gives strict separation of thresholds. |
| §7.1 | [edgeLaw, Bounded.contact, Bounded.sample_weighted](../ProofAtlas/FPP/EdgeFunction.lean), [Initial, Samples, samplesOf, layer_contact, layer_noncontact](../ProofAtlas/FPP/Layers.lean) | Push forward uniform measure. An initial bounded law may be perturbed only on the part originally at one. The separated cuts are allowed to equal the next direction's threshold. |
| Lemma 7.1 | [uniform_response](../ProofAtlas/FPP/Response.lean), [Samples.regular](../ProofAtlas/FPP/LayerResponse.lean) | The supremum of the ratios over all positive prefixes gives a strictly positive common derivative. Comparison by a short concave chord gives uniform convergence for all prefixes above any positive lower corner. The hypotheses are proved for the time-constant response of every layer. |
| (7.2) | [Regular.scales](../ProofAtlas/FPP/Scales.lean), [Samples.sample_split](../ProofAtlas/FPP/LayerFit.lean) | Strong recursion chooses each scale small enough for the response error and the preceding reservations. Each successor is less than one two-thousand-forty-eighth of the preceding response scale. Summing the geometric estimate proves the simultaneous tail bounds. |
| (7.3) | [chord_bound, NearIdentity.contract, NearIdentity.inverse](../ProofAtlas/FPP/Inverse.lean) | On the inner cube the residual is 1/16-Lipschitz in the sup distance. The proof uses coordinatewise inequalities. Decreasing compact sets of approximate solutions give a solution, and the same contraction gives uniqueness. |
| §7.3, realizations | [Samples.near, continuous_fit, fit](../ProofAtlas/FPP/LayerFit.lean) | The full edge series gives an actual concave normalized response within 1/64 of the identity. Simultaneous inversion works for all target coordinates at once. |
| §7.3, topology | [full_law_continuous, full_sample_continuous](../ProofAtlas/FPP/LayerContinuity.lean), [compactShape, full_dist, full_shape_continuous](../ProofAtlas/FPP/LayerMetric.lean) | Product convergence suffices for weak continuity of the laws. Multiplicative comparison bounds Hausdorff distance by the summable weighted sum of coordinate differences. |
| Theorem 1.3 | [full_contact, Scales.intervals, Samples.realize, infinite_interpolation](../ProofAtlas/FPP/InfiniteInterpolation.lean) | Every direction below the limiting one retains enough mass at one for contact. Above the limit some smaller prescribed direction already has strict excess, which propagates by convexity and symmetry. Distinct targets yield distinct bodies. |

## Checks on the construction

The added jumps may disrupt monotonicity of the original quantile as a
function of the uniform draw. The proof uses a common measurable coupling
and identifies the atom by its level set. It does not require monotonicity
of the modified quantile. During the tail estimate the upper bound of
two is needed for the **sample of the finite prefix**. It follows from
the prefix's contact before its final jump and the bound on that jump.

The threshold at a direction is an inverse description of the cone.
For the unit initial law one may take the cut after index `j` to be
the threshold of direction `j+1`. Strict increase ensures a positive
response in direction `j`. Equality in the later contact condition is
permitted because the threshold is attained. This route also handles a
sequence starting on the axis or tending to the diagonal.

## Two corollaries

| Paper | Lean declarations | Argument checked |
| --- | --- | --- |
| §7, prescribed signs | [radialFactor_max, contact_line, prescribed_signs, infinite_reversals](../ProofAtlas/FPP/Oscillation.lean) | The reciprocal of the sample is the maximum radial factor. Given any sequence of three-way comparisons, choose interval endpoints independently for the two laws. Reflection and the one-norm bound give the common contact set on the entire line. The explicit sequence `1/(n+1)` has alternating strict comparisons tending to the diagonal. |
| §8.1, finite prefix | [short_near, short_fit](../ProofAtlas/FPP/TruncatedFit.lean), [short_few, short_diagonal, match_prefix](../ProofAtlas/FPP/PrefixMatch.lean) | Delete all later jumps, prove the same error bounds between the prefix and full responses, and solve the finite inverse problem afresh. A cutoff among the first `m` flags yields at most `m+1` values. The diagonal still has time constant one. |
| §8.1, infinite competitors | [boundedData_avoid_box, no_finite_competitor](../ProofAtlas/FPP/CompactAtoms.lean), [avoiding_cube](../ProofAtlas/FPP/AvoidingCube.lean) | Reserve disjoint blocks of lengths 2, 4, 6 and so on after the prefix. In each block a nondegenerate subbox misses every corresponding bounded finite observation. Its diagonal carries one free unit-interval coordinate. These simultaneous choices define a closed embedding of the Hilbert cube in the data product. |
| Corollary 8.1 | [sector_radius_eq](../ProofAtlas/FPP/Sector.lean), [extend_list, Samples.separate, finite_agreement](../ProofAtlas/FPP/PrefixSeparation.lean) | For any finite set of directions, one finite law and every member of a closed Hilbert cube of shapes have identical listed radii. No shape in that cube admits a finite-law realization. Every law is supported inside the prescribed small window. Each member separately admits a finite match on every longer prefix of the constructed sequence. |

The finite competitor count is one plus the number of distinct
nondiagonal directions up to lattice symmetry. This includes the empty
list and the case where only the diagonal is prescribed. Finite laws
with zero mass at or above the bond threshold have vanishing time
constant and cannot realize these compact bodies.

## All finite competitors and executable outputs

[finite_agreement_ae](../ProofAtlas/FPP/AbsoluteSeparation.lean)
gives the finite agreement result directly in terms of almost-sure
random wet-set inclusions. It also excludes every finitely supported
probability measure, including laws outside the admissible class. For
those with mass at zero at least the bond threshold,
`compact_exclusion` shows that every compact candidate fails the
outer inclusion along the first coordinate ray.

For [Theorem 1.4](../ProofAtlas/FPP/InfiniteSupport.lean) two extra
checks concern the actual output of the algorithms.

* [approximateBody_interior](../ProofAtlas/FPP/PolygonInterior.lean)
  proves that the rational polygons contain a neighborhood of the
  origin for every positive rational tolerance, even the largest
  tolerances. All four signed coordinate axes occur in every grid.
  The corresponding radial points are strictly away from zero.
  Convexity gives a small open square in their hull.
* [approximateMasses_spec](../ProofAtlas/FPP/MassTable.lean) gives
  an explicit finite table of rational atom locations and strictly
  positive rational probabilities summing to one. Repeated locations
  are consolidated. The table gives every measurable event probability
  to within half the requested tolerance. This is the probability
  convention for total variation. Mathlib's `tvDist` counts twice
  this supremum, and the [original theorem](../ProofAtlas/FPP/InfiniteSupport.lean)
  establishes its bound as well.
